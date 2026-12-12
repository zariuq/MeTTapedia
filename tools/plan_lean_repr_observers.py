#!/usr/bin/env python3
"""Propose a module header and source-local Repr derivations from an indexed Lean file."""

import argparse
import difflib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from lean_index import connect_db, stamp_path


TOOLS = Path(__file__).resolve().parent
HELPER = "MeTTailCore.Tools.ReprMatchers"
ENUM_HELPER = "MeTTailCore.Tools.EnumIndex"
CLASS = re.compile(r"(?:@\[expose\]\s+)?[\w'.!?]+")


def plan_formatters(source, decls, requested=()):
    """Use Lean's positions to identify the class and its enclosing type."""
    lines = source.splitlines(keepends=True)
    owners = [d for d in decls if d["decl_kind"] in ("induct", "structure") and d["start_line"]]
    selected = set(requested)
    rewrites = {}
    found = set()
    helpers = [HELPER]
    generated = {d["decl_name"]: d for d in decls if d["sel_start_line"] is None}
    matcher_owners = {name.rsplit(".", 1)[0] for name, row in generated.items()
                      if re.search(r"\.repr\.match_[0-9]+$", name) and row["is_exposed"]}
    for d in decls:
        if not d["decl_name"].endswith(".repr"):
            continue
        exposed = d["decl_kind"] == "def" and d["is_exposed"]
        partial = d["decl_kind"] == "opaque" and d["decl_name"] in matcher_owners
        if not (exposed or partial):
            continue
        line = d["sel_start_line"]
        if line is None or line != d["sel_end_line"]:
            continue
        text = lines[line - 1]
        if text[d["sel_start_col"]:d["sel_end_col"]] != "Repr":
            continue  # An authored formatter has a different selection range.
        types = [t for t in owners if t["start_line"] <= line <= t["end_line"]]
        if len(types) != 1:
            raise ValueError(f"line {line}: ambiguous enclosing declaration")
        owner = types[0]
        name = owner["decl_name"]
        if selected and name not in selected:
            continue
        clause = re.fullmatch(r"([ \t]*)deriving[ \t]+([^\r\n]+?)(\r?\n)?", text)
        if not clause:
            raise ValueError(f"line {line}: expected a single deriving clause")
        classes = [item.strip() for item in clause[2].split(",")]
        indices = [i for i, item in enumerate(classes) if item in ("Repr", "@[expose] Repr")]
        if len(indices) != 1 or not all(CLASS.fullmatch(item) for item in classes):
            raise ValueError(f"line {line}: compound class syntax requires a source edit")
        if line in rewrites:
            raise ValueError(f"line {line}: multiple formatters share the same clause")
        type_line = lines[owner["sel_start_line"] - 1]
        indent = type_line[:len(type_line) - len(type_line.lstrip(" \t"))]
        qualified = "_root_." + name
        i = indices[0]
        new = []
        if i:
            new.append(clause[1] + "deriving " + ", ".join(classes[:i]))
        command = "derive_repr_matchers" if partial else "derive_exposed_repr"
        new.append(indent + command + " " + qualified)
        following = classes[i + 1:]
        table = generated.get(name + ".ofNat")
        inverse = generated.get(name + ".ofNat_ctorIdx")
        if table and table["is_exposed"] and table["decl_kind"] == "def" and inverse and inverse["decl_kind"] == "theorem":
            # A detached deriving command hides the enumeration's lookup table,
            # including when the generated equality instance itself is exposed.
            eq = next((j for j, c in enumerate(following) if c in ("DecidableEq", "@[expose] DecidableEq")), None)
            if eq is not None:
                if eq:
                    new.append(indent + "deriving instance " + ", ".join(following[:eq]) + " for " + qualified)
                new.append(indent + "derive_enum_index " + qualified)
                if ENUM_HELPER not in helpers:
                    helpers.append(ENUM_HELPER)
                following = following[eq + 1:]
        if following:
            new.append(indent + "deriving instance " + ", ".join(following) + " for " + qualified)
        rewrites[line] = (clause[3] or "\n").join(new) + (clause[3] or "")
        found.add(name)
    if selected - found:
        raise ValueError("no source-local formatter with exposed declarations for "
                         + ", ".join(sorted(selected - found)))
    if not rewrites:
        raise ValueError("no source-local formatters with exposed declarations")
    for line, replacement in rewrites.items():
        lines[line - 1] = replacement
    return "".join(lines), helpers


def preserve_formatters(source, decls, requested=()):
    return plan_formatters(source, decls, requested)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("--db", type=Path, required=True)
    parser.add_argument("--package", type=Path, default=TOOLS.parent / "lean/mettapedia")
    parser.add_argument("--type", action="append", default=[], help="qualified type to preserve (repeatable)")
    parser.add_argument("--expose", action="store_true", help="expose the ordinary definitions in the module section")
    parser.add_argument("--patch", action="store_true")
    args = parser.parse_args()
    package = args.package.resolve()
    conn = connect_db(args.db.resolve(), readonly=True)
    try:
        mod = conn.execute("SELECT * FROM modules WHERE module_name=?", (args.module,)).fetchone()
        if mod is None or mod["coverage_state"] != "compiled" or mod["module_system"] or not mod["source_path"]:
            parser.error("expected an indexed legacy module with a compiled source")
        src = Path(mod["source_path"])
        expected = json.loads(mod["source_stamp_json"])
        if not src.is_relative_to(package) or stamp_path(src) != expected:
            parser.error("source path or identity differs from the indexed snapshot")
        decls = conn.execute("SELECT * FROM decls WHERE module_name=? AND in_public_olean AND NOT is_private",
                             (args.module,)).fetchall()
        original = src.read_bytes().decode()
        try:
            rewritten, helpers = plan_formatters(original, decls, args.type)
        except ValueError as err:
            parser.error(str(err))
        with TemporaryDirectory() as work:
            seed = Path(work) / "Source.lean"
            seed.write_bytes(rewritten.encode())
            flags = ["--expose"] if args.expose else []
            flags.extend("--add-meta-import=" + helper for helper in helpers)
            result = subprocess.check_output(["lean", "--run", TOOLS/"plan_lean_module.lean", *flags, seed],
                                             cwd=package).decode()
        if stamp_path(src) != expected:
            parser.error("source changed while preparing the proposal")
        if args.patch:
            repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=package, text=True).strip())
            name = src.relative_to(repo).as_posix()
            result = "".join(difflib.unified_diff(original.splitlines(True), result.splitlines(True),
                                                  "a/"+name, "b/"+name))
        print(result, end="")
    finally:
        conn.close()


if __name__ == "__main__":
    main()
