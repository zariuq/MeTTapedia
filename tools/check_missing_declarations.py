#!/usr/bin/env python3
"""Report the declarations that a source file writes and its compiled module does not have.

A build can succeed although a theorem is missing. If a `variable` line cannot be elaborated in the namespace
that the name of a theorem opens, Lean may leave the theorem out and continue, and a module that nobody imports
gives no other sign of it. The names written in the sources are therefore compared with the constants of the
compiled modules.

Modules are given by --scope, a module name that stands for itself and everything below it. A module that is
not compiled, or older than its source, is listed separately. Private declarations and instances without a
name are left out.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from lean_index import scan_source_only_file
from lean_module_paths import module_file, names_for_files


TOOLS = Path(__file__).resolve().parent
PACKAGE = TOOLS.parent / "lean/mettapedia"
READER = TOOLS / "list_module_constants.lean"


def sources(scope):
    """The files of a module and of the modules below it, relative to the package."""
    file = module_file(scope, ".lean")
    found = [file] if (PACKAGE / file).is_file() else []
    below = (PACKAGE / file.with_suffix("")).rglob("*.lean")
    return found + sorted(path.relative_to(PACKAGE) for path in below)


def written(module, file):
    """Names of the declarations in a source, without private ones and unnamed instances."""
    names = [d["userName"] for d in scan_source_only_file(module, PACKAGE / file)["decls"]
             if d["visibility"] != "private" and "<instance@" not in d["userName"]]
    # `_root_.name` starts again at the top.
    names = [re.sub(r".*\b_root_\.", "", name) for name in names]
    return [plain(name) for name in names]


def plain(name):
    return name.replace("«", "").replace("»", "")


def compiled(modules):
    """The constants of each compiled module; None where there is no object file."""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", encoding="utf-8") as listed:
        listed.write("\n".join(modules))
        listed.flush()
        output = subprocess.check_output(["lake", "env", "lean", "--run", READER, listed.name], cwd=PACKAGE, text=True)
    found, current = {}, None
    for line in output.splitlines():
        kind, _, name = line.partition(" ")
        if kind == "MODULE":
            current = name
            found[current] = set()
        elif kind == "ABSENT":
            found[current] = None
        else:
            found[current].add(plain(name))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scope", action="append", required=True, help="compare this module and those below it")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()

    files = []
    for scope in args.scope:
        found = sources(scope)
        if not found:
            raise SystemExit(f"There is no source for {scope}.")
        files += [file for file in found if file not in files]
    modules = dict(zip(names_for_files(files, args.lean, None), files, strict=True))
    constants = compiled(list(modules))

    count = missing = 0
    older = []
    for module, file in modules.items():
        artifact = PACKAGE / ".lake/build/lib/lean" / file.with_suffix(".olean")
        if constants[module] is None or artifact.stat().st_mtime < (PACKAGE / file).stat().st_mtime:
            older.append(module)
            continue
        names = written(module, file)
        count += len(names)
        for name in names:
            if name not in constants[module]:
                missing += 1
                print(f"{module}: {name}")
    print(f"{len(modules) - len(older)} modules, {count} declarations, {missing} missing in the compiled module.")
    if older:
        print(f"Not compared, because the source is newer or not compiled: {len(older)}")
        print("\n".join(f"  {module}" for module in older))
    if missing or older:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
