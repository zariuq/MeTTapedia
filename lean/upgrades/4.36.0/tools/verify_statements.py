#!/usr/bin/env python3
"""Compare kernel declaration statements between two Lean package checkouts.

Runs DAG-memoized dump_decls.lean in batches against both lean package roots,
comparing 128-bit binder-name-insensitive kernel Expr hashes both raw and
modulo recorded Lean/Mathlib 4.33.1 -> 4.36.0 constant renames.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys

DUMP_LEAN = pathlib.Path(__file__).resolve().parent / "dump_decls.lean"


def dump_modules(
    lean_dir: pathlib.Path, modules: list[str], batch_size: int = 60
) -> tuple[dict[tuple[str, str], tuple[str, str, str, str, str]], list[str]]:
    """Return ({(mod, decl_name): (kind, levels, raw_hash, norm_hash, preview)}, failed_mods)."""
    out: dict[tuple[str, str], tuple[str, str, str, str, str]] = {}
    failed: list[str] = []

    def run_batch(batch: list[str]) -> None:
        cmd = ["lake", "env", "lean", "--run", str(DUMP_LEAN), *batch]
        res = subprocess.run(cmd, cwd=lean_dir, capture_output=True, text=True)
        if res.returncode != 0:
            if len(batch) > 1:
                mid = len(batch) // 2
                run_batch(batch[:mid])
                run_batch(batch[mid:])
            else:
                failed.append(batch[0])
            return
        for line in res.stdout.splitlines():
            parts = line.split("\t")
            if len(parts) == 7:
                mod, kind, name, lvls, raw_h, norm_h, preview = parts
                out[(mod, name)] = (kind, lvls, raw_h, norm_h, preview)

    for i in range(0, len(modules), batch_size):
        run_batch(modules[i : i + batch_size])
    return out, failed


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify kernel statement preservation between two Lean builds."
    )
    ap.add_argument(
        "--old-lean-dir", type=pathlib.Path, required=True, help="Baseline Lean package root"
    )
    ap.add_argument(
        "--new-lean-dir", type=pathlib.Path, required=True, help="Upgraded Lean package root"
    )
    ap.add_argument("--batch-size", type=int, default=60)
    ap.add_argument("--json-out", type=pathlib.Path)
    ap.add_argument(
        "modules", nargs="+", help="Lean module names (e.g. Mettapedia.OSLF.Framework.GSLTTypeSynthesis)"
    )
    args = ap.parse_args()

    old_build = args.old_lean_dir / ".lake/build/lib/lean"
    new_build = args.new_lean_dir / ".lake/build/lib/lean"
    checkable = []
    skipped_old = []
    skipped_new = []
    for m in args.modules:
        rel = pathlib.Path(*m.split(".")).with_suffix(".olean")
        if not (old_build / rel).is_file():
            skipped_old.append(m)
        elif not (new_build / rel).is_file():
            skipped_new.append(m)
        else:
            checkable.append(m)

    old_decls, old_failed = dump_modules(args.old_lean_dir, checkable, args.batch_size)
    checkable_new = [m for m in checkable if m not in set(old_failed)]
    new_decls, new_failed = dump_modules(args.new_lean_dir, checkable_new, args.batch_size)
    if new_failed:
        raise RuntimeError(
            f"dump_decls failed in upgraded build for {len(new_failed)} modules: {new_failed[:10]}"
        )

    missing = []
    kind_changed = []
    type_changed = []
    exact_match = 0
    normalized_match = 0
    new_axioms = []

    for key, (okind, olvls, oraw, onorm, oprev) in sorted(old_decls.items()):
        if key not in new_decls:
            missing.append({"mod": key[0], "name": key[1], "kind": okind})
            continue
        nkind, nlvls, nraw, nnorm, nprev = new_decls[key]
        if okind != nkind:
            kind_changed.append(
                {"mod": key[0], "name": key[1], "old_kind": okind, "new_kind": nkind}
            )
        if oraw == nraw and olvls == nlvls:
            exact_match += 1
        elif onorm == nnorm and olvls == nlvls:
            normalized_match += 1
        else:
            type_changed.append(
                {
                    "mod": key[0],
                    "name": key[1],
                    "kind": okind,
                    "old_levels": olvls,
                    "new_levels": nlvls,
                    "old_preview": oprev[:220],
                    "new_preview": nprev[:220],
                }
            )

    for key, (nkind, _, _, _, _) in sorted(new_decls.items()):
        if nkind == "axiom" and (key not in old_decls or old_decls[key][0] != "axiom"):
            new_axioms.append({"mod": key[0], "name": key[1]})

    report = {
        "modules_requested": len(args.modules),
        "modules_checked": len(checkable_new),
        "skipped_no_old_olean": len(skipped_old),
        "skipped_no_new_olean": len(skipped_new),
        "skipped_old_incomplete_imports": len(old_failed),
        "old_decls": len(old_decls),
        "new_decls": len(new_decls),
        "exact_match": exact_match,
        "normalized_match": normalized_match,
        "missing_count": len(missing),
        "kind_changed_count": len(kind_changed),
        "type_changed_count": len(type_changed),
        "new_axioms_count": len(new_axioms),
        "missing": missing[:50],
        "kind_changed": kind_changed[:50],
        "type_changed": type_changed[:50],
        "new_axioms": new_axioms,
    }
    print(json.dumps(report, indent=2))
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return 0 if (len(missing) == 0 and len(new_axioms) == 0 and len(type_changed) == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
