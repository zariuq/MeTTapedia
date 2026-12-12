#!/usr/bin/env python3
"""Report the modules that belong to no library target.

A module belongs to a library when the library builds it: it is a root or a glob
match of a `lean_lib` of the lakefile, or such a module imports it, directly or
indirectly. Building the library targets checks every module that belongs, so the
build is the truth about them. A module that belongs to none is checked only when
someone builds it by name.

With --scope, only modules under the given prefixes are judged. With --baseline,
the modules listed in that file are tolerated, so that the check fails only on
modules added since. --write-baseline records the current list in that file.

The baseline only shrinks. The check reports the tolerated modules of the scope that
now belong to a library target or no longer exist, and --prune-baseline removes them
from the file; it never adds a module.
"""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

from plan_lean_source_coverage import saved_headers


TOOLS = Path(__file__).resolve().parent
PACKAGE = TOOLS.parent / "lean/mettapedia"
NAMESPACE = "Mettapedia"
CACHE = PACKAGE / ".lake/tool-cache/headers"

LIBRARY = re.compile(
    r"\blean_lib\s+(\w+)(.*?)(?=\n\s*(?:@\[|lean_lib\b|lean_exe\b|meta if\b|/-|def |require |package |"
    r"target |input_|module_facet\b|library_facet\b|script\b)|\Z)", re.S)
NAME = re.compile(r"`([\w.']+)")


def libraries(lakefile):
    """Roots and globs of each library whose sources are in this package."""
    found = {}
    for match in LIBRARY.finditer(lakefile.read_text()):
        name, body = match[1], match[2]
        if re.search(r"\bsrcDir\s*:=", body):
            continue
        roots = [n for block in re.findall(r"\broots\s*:=\s*#\[(.*?)\]", body, re.S)
                 for n in NAME.findall(block)] or [name]
        ones = re.findall(r"Glob\.one\s+`([\w.']+)", body)
        below = re.findall(r"Glob\.submodules\s+`([\w.']+)", body)
        both = re.findall(r"Glob\.andSubmodules\s+`([\w.']+)", body)
        found[name] = dict(roots=roots, ones=ones + both, below=below + both)
    return found


def members(library, names):
    starts = set(library["roots"]) | set(library["ones"])
    for prefix in library["below"]:
        starts.update(n for n in names if n.startswith(prefix + "."))
    return starts


def closure(starts, imports):
    reached, pending = set(), [s for s in starts if s in imports]
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(i for i in imports[name] if i in imports and i not in reached)
    return reached


def area(name, depth):
    return ".".join(name.split(".")[:depth])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scope", action="append", default=[], help="judge only modules under this prefix")
    parser.add_argument("--baseline", type=Path, help="tolerate the modules listed in this file")
    parser.add_argument("--write-baseline", action="store_true", help="record the current list in --baseline")
    parser.add_argument("--prune-baseline", action="store_true",
                        help="remove from --baseline the modules of the scope that are built or gone")
    parser.add_argument("--depth", type=int, default=3, help="name components used to group the report")
    parser.add_argument("--list", action="store_true", help="print every reported module")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()

    prefix = subprocess.check_output([args.lean, "--print-prefix"], cwd=PACKAGE, text=True).strip()
    headers = saved_headers(PACKAGE, NAMESPACE, str(Path(prefix) / "bin/lean"), cache_directory=CACHE)
    unreadable = sorted(n for n, row in headers.items() if row["errors"])
    if unreadable:
        raise SystemExit("Lean could not read these headers\n" + "\n".join(unreadable))
    imports = {n: [e["module"] for e in row["result"]["imports"]] for n, row in headers.items()}

    built = set()
    for library in libraries(PACKAGE / "lakefile.lean").values():
        built |= closure(members(library, imports), imports)

    def in_scope(name):
        return not args.scope or any(name == s or name.startswith(s + ".") for s in args.scope)

    judged = [n for n in imports if in_scope(n)]
    unbuilt = sorted(n for n in judged if n not in built)
    if args.write_baseline:
        if args.baseline is None:
            raise SystemExit("--write-baseline needs --baseline")
        args.baseline.write_text("".join(n + "\n" for n in unbuilt))
        print(f"Recorded {len(unbuilt)} modules in no library target in {args.baseline}.")
        return
    listed = args.baseline.read_text().split() if args.baseline else []
    tolerated = set(listed)
    new = [n for n in unbuilt if n not in tolerated]
    unbuilt_set = set(unbuilt)
    now_built = [n for n in listed if in_scope(n) and n in imports and n not in unbuilt_set]
    gone = [n for n in listed if in_scope(n) and n not in imports]
    if args.prune_baseline:
        if args.baseline is None:
            raise SystemExit("--prune-baseline needs --baseline")
        resolved = set(now_built) | set(gone)
        args.baseline.write_text("".join(n + "\n" for n in listed if n not in resolved))
        print(f"Removed {len(now_built)} built and {len(gone)} gone modules from {args.baseline}; "
              f"{len(listed) - len(resolved)} remain.")

    print(f"{len(judged)} modules judged; {len(judged) - len(unbuilt)} in a library target; "
          f"{len(unbuilt)} in none ({len(unbuilt) - len(new)} tolerated by the baseline).")
    if (now_built or gone) and not args.prune_baseline:
        print(f"The baseline can shrink: {len(now_built)} of its modules are built and {len(gone)} are gone "
              f"(--prune-baseline removes them).")
    for group, count in Counter(area(n, args.depth) for n in new).most_common():
        print(f"{count:7}  {group}")
    if args.list:
        print("\n".join(new))
    if new:
        raise SystemExit(f"{len(new)} modules belong to no library target.")


if __name__ == "__main__":
    main()
