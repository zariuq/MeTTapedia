"""Run Lean on generated proof batches. Resume only by naming IDs explicitly."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from stamp_ordered_kernel import render, need


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("project", type=Path)
    cli.add_argument("--ids", nargs="+")
    cli.add_argument("--lean-flags", default="")
    cli.add_argument("--batch", type=int, default=12)
    args = cli.parse_args()
    root = args.data
    ids = args.ids or [p.stem for p in (root / "models").glob("*.json")]
    need(args.batch > 0 and len(set(ids)) == len(ids), "invalid batch")
    if not args.ids:
        need(len(ids) == 304, "missing systems")
    sizes = {k: (root / "models" / (k + ".json")).stat().st_size for k in ids}
    ids.sort(key=lambda pid: (sizes[pid], pid))
    passed = 0
    for start in range(0, len(ids), args.batch):
        group = ids[start:start + args.batch]
        source = render(root, group)
        p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                            *args.lean_flags.split(), "--stdin"], input=source, text=True,
                           cwd=args.project, capture_output=True)
        found = re.findall(r"'Replay_([0-9_]+)\.infinite_model' depends on axioms: \[(.*?)\]",
                           p.stdout, flags=re.S)
        if p.returncode or sorted(k for k, _ in found) != sorted(group):
            raise SystemExit(f"batch failed {group}:\n{p.stdout[-3000:]}\n{p.stderr[-1000:]}")
        for k, axioms in found:
            need(set(a.strip() for a in axioms.split(",")) <=
                 {"propext", "Classical.choice", "Quot.sound"}, f"unexpected axioms: {k}")
        passed += len(group)
        print(json.dumps(dict(passed=passed, ids=group,
                              lean_sha256=sha256(source.encode()).hexdigest())), flush=True)


if __name__ == "__main__":
    main()
