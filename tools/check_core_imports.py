#!/usr/bin/env python3
"""Check that the core of the transform calculus imports only Mathlib and proof tooling.

Every module reachable by imports from the core must be a core module, a module of
Lean or of Mathlib and the packages Mathlib is built on, or Lean proof tooling under
`Mettapedia.Tools` other than the format tools under `Mettapedia.Tools.Formats`.
Core modules that do not exist yet are reported and skipped.

--core replaces the list of core modules, for example to measure the modules that
hold the core before it moves to its home.

--require-all, the check from the moment the core has its home: every core module must
exist, and the directory of the core's home holds only the core modules, so that no other
module lands beside them.
"""

import argparse
from pathlib import Path
import subprocess

from lean_module_paths import module_file
from plan_lean_source_coverage import saved_reachable_headers


TOOLS = Path(__file__).resolve().parent
PACKAGE = TOOLS.parent / "lean/mettapedia"
NAMESPACE = "Mettapedia"

CORE = tuple(f"Mettapedia.TransformCalculus.{part}" for part in (
    "Terms", "Metavariables", "FrameAction", "Space", "TransitionSystem", "Step", "Freshness"))
EXTERNAL = ("Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
            "ImportGraph", "LeanSearchClient")
TOOLING = "Mettapedia.Tools"
FORMATS = "Mettapedia.Tools.Formats"


def within(name, root):
    return name == root or name.startswith(root + ".")


def allowed(name, core):
    if name in core:
        return True
    if within(name, NAMESPACE):
        return within(name, TOOLING) and not within(name, FORMATS)
    return name.split(".", 1)[0] in EXTERNAL


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--core", nargs="+", default=list(CORE), help="module names of the core")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--require-all", action="store_true",
                        help="fail when a core module is missing or another module sits beside the core")
    args = parser.parse_args()

    core = set(args.core)
    present = sorted(n for n in core if (PACKAGE / module_file(n, ".lean")).is_file())
    for name in sorted(core - set(present)):
        print(f"not present: {name}")
    if args.require_all:
        problems = [f"missing core module {n}" for n in sorted(core - set(present))]
        homes = {n.rsplit(".", 1)[0] for n in core}
        for home in sorted(homes):
            directory = PACKAGE / module_file(home, "")
            if directory.is_dir():
                for path in sorted(directory.glob("*.lean")):
                    name = f"{home}.{path.stem}"
                    if name not in core:
                        problems.append(f"{name} sits beside the core")
        if problems:
            raise SystemExit("The core is not complete in its home\n" + "\n".join(problems))
    if not present:
        print("No core module is present; nothing to check.")
        return

    prefix = subprocess.check_output([args.lean, "--print-prefix"], cwd=PACKAGE, text=True).strip()
    headers = saved_reachable_headers(PACKAGE, NAMESPACE, str(Path(prefix) / "bin/lean"), present)
    violations = []
    for name, row in sorted(headers.items()):
        if row["errors"]:
            violations.append(f"{name}: Lean could not read the header")
            continue
        if not allowed(name, core):
            continue
        for edge in row["result"]["imports"]:
            if not allowed(edge["module"], core):
                violations.append(f"{name} imports {edge['module']}")
    if violations:
        raise SystemExit("The core imports more than Mathlib and proof tooling\n" + "\n".join(violations))
    print(f"The core ({len(present)} modules) imports only Mathlib and proof tooling.")


if __name__ == "__main__":
    main()
