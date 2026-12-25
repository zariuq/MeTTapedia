"""Run Vampire on the 16 systems of `GateProblems.lean` and record every attempt.

    python3 -O -I discover_vampire.py --vampire V [--lean-root LEAN] [--out-dir DIR]

Lean prints the problems, the predicted sizes and the partition witnesses. Vampire runs with the path order
and selection of the Lean theorems (`fixed`, and `fixed-trace` with more printing) and, for comparison, with
`default`, `kbo` and `fmb`. Every attempt goes to `attempts.ndjson`, timeouts included. Finished `fixed` runs
pass through the verified checks (`checks.ndjson`). DIR must be new; the default is `out`.
"""

import argparse
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WANTED = ["p", "l", "step", "run", "h0", "h1", "z", "s"]  # smallest first
OFF = ["-av", "off", "-updr", "off", "-fde", "none", "-bce", "off"]
SHOW = ["--show_active", "on", "--proof_extra", "full", "--show_ordering", "on"]

SUITE = [
    "gatev1-open",
    "gatev1-blocked",
    "gatev1-cycling",
    "gatev1-broken-blocked",
    "flip-hard",
    "flip-easy",
    "mod-2",
    "mod-3",
    "mod-5",
    "compare",
    "parity",
    "machine",
    "restart-machine-l",
    "gate-parity-open",
    "gate-parity-blocked",
    "fenced-zero",
]


def run_cmd(cmd, cwd, wall):
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=wall)
        return p.stdout + p.stderr, p.returncode, time.monotonic() - t0
    except subprocess.TimeoutExpired as e:
        out = e.stdout or b""
        err = e.stderr or b""
        txt = (out.decode("utf-8", "replace") if isinstance(out, bytes) else out) + (
            err.decode("utf-8", "replace") if isinstance(err, bytes) else err
        )
        return txt, "wall-timeout", time.monotonic() - t0


def parse_status(text: str):
    m = re.search(r"SZS status (\w+)", text)
    r = re.search(r"Termination reason: (.*)", text)
    c = re.findall(r"^cnf\(", text, flags=re.M)
    return (m.group(1) if m else None), (r.group(1).strip() if r else None), len(c)


def index_order(vampire: str, problem: Path, cwd: Path):
    out, _, _ = run_cmd(
        [
            vampire,
            "--mode",
            "vampire",
            "-t",
            "2",
            "-to",
            "lpo",
            "-sp",
            "occurrence",
            "--show_ordering",
            "on",
            str(problem),
        ],
        cwd,
        20,
    )
    if "begin of function precedences =====" not in out:
        raise RuntimeError(f"Could not extract function precedences for {problem.name}:\n{out[:500]}")
    block = out.split("begin of function precedences =====")[1].split("% ===== end of function")[0]
    return [line.split()[1] for line in block.splitlines() if line.startswith("% ")]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--vampire", required=True, help="Path or name of Vampire executable")
    ap.add_argument(
        "--lean-root",
        type=Path,
        default=HERE.parents[2] / "lean/mettapedia",
        help="Path to Mettapedia Lean project",
    )
    ap.add_argument("--out-dir", type=Path, default=HERE / "out", help="New directory for all outputs")
    ap.add_argument("--seconds", type=int, default=20, help="Per-run Vampire timeout in seconds")
    ap.add_argument("--memory-mb", type=int, default=3000, help="Vampire memory cap in MB")
    args = ap.parse_args()

    vampire_bin = shutil.which(args.vampire) or args.vampire
    vampire = str(Path(vampire_bin).resolve())
    lean_root = args.lean_root.resolve()
    cli = ["lake", "env", "lean", "--run", "Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean"]

    args.out_dir = args.out_dir.resolve()
    if args.out_dir.exists():
        ap.error("choose a new output directory; existing runs must not be overwritten")
    args.out_dir.mkdir(parents=True, exist_ok=False)
    prob_dir = args.out_dir / "problems"
    raw_dir = args.out_dir / "raw"
    prob_dir.mkdir(parents=True, exist_ok=True)
    raw_dir.mkdir(parents=True, exist_ok=True)

    # 1. Generate witness bundle and syntactic stats table
    witness_path = args.out_dir / "positive_witnesses.json"
    p_w = subprocess.run([*cli, "dump-witnesses", str(witness_path)], cwd=lean_root, capture_output=True, text=True)
    if p_w.returncode != 0:
        raise SystemExit(f"dump-witnesses failed:\n{p_w.stderr}\n{p_w.stdout}")
    print(p_w.stdout.strip())

    p_s = subprocess.run([*cli, "stats"], cwd=lean_root, capture_output=True, text=True)
    if p_s.returncode != 0:
        raise SystemExit(f"stats failed:\n{p_s.stderr}\n{p_s.stdout}")
    (args.out_dir / "syntactic_stats.tsv").write_text(p_s.stdout, encoding="utf-8")

    # 2. Print all .p problem files in one Lean invocation
    p_all = subprocess.run([*cli, "print-all", str(prob_dir.resolve()), "111"], cwd=lean_root, capture_output=True, text=True)
    if p_all.returncode != 0:
        raise SystemExit(f"print-all failed:\n{p_all.stderr}\n{p_all.stdout}")
    print(p_all.stdout.strip())

    # 3. Run Vampire across all problems and profiles
    T = ["-t", str(args.seconds), "-m", str(args.memory_mb)]
    base = [vampire, "--mode", "vampire", *T]
    attempts = []

    for name in SUITE:
        prob_file = prob_dir / f"{name}-111.p"
        order = index_order(vampire, prob_file, prob_dir)
        if sorted(order) != sorted(WANTED):
            raise SystemExit(f"Unexpected symbols in {name}: {order}")
        prec_file = raw_dir / f"{name}-111.precedence"
        prec_file.write_text(",".join(str(order.index(f)) for f in WANTED) + "\n", encoding="utf-8")
        fixed = ["-to", "lpo", "--function_precedence", str(prec_file.resolve())]
        confs = {
            "fixed": [*base, *fixed, "-s", "11", *OFF],
            "fixed-trace": [*base, *fixed, "-s", "11", *OFF, *SHOW],
            "default": base,
            "kbo": [*base, "-to", "kbo", "-s", "11", *OFF],
            "fmb": [vampire, "--mode", "vampire", *T, "-sa", "fmb"],
        }
        for conf, cmd in confs.items():
            text, code, wall = run_cmd([*cmd, str(prob_file.resolve())], prob_dir, args.seconds + 15)
            out_path = raw_dir / f"{name}-111.{conf}.txt"
            out_path.write_text(text, encoding="utf-8")
            szs, reason, cnf_count = parse_status(text)
            sanitized_flags = [
                ("PRECEDENCE_FILE" if x == str(prec_file.resolve()) else x)
                for x in cmd[1:]
            ]
            rec = {
                "problem": f"{name}-111",
                "conf": conf,
                "flags": sanitized_flags,
                "status": szs,
                "reason": reason,
                "cnf_clauses": cnf_count,
                "wall_s": round(wall, 3),
                "exit": code,
            }
            attempts.append(rec)
            print(f"{name:22s} {conf:11s} -> {str(szs):12s} ({cnf_count:3d} cnf, {wall:.2f}s)")

    att_path = args.out_dir / "attempts.ndjson"
    with att_path.open("w", encoding="utf-8") as f:
        for r in attempts:
            f.write(json.dumps(r) + "\n")

    # 4. Run verified Lean CLI checks on every `fixed` + `fixed-trace` pair in one Lean invocation
    proc = subprocess.run(
        [*cli, "check-all", str(args.out_dir.resolve()), "111", *SUITE],
        cwd=lean_root,
        capture_output=True,
        text=True,
    )
    if proc.returncode not in (0, 1):
        raise SystemExit(f"check-all errored (exit {proc.returncode}):\n{proc.stderr}\n{proc.stdout}")
    checks = []
    for ln in proc.stdout.splitlines():
        if not ln.strip():
            continue
        parts = ln.split("\t", 2)
        if len(parts) != 3:
            raise SystemExit(f"Unexpected check-all line: {ln}")
        prob_id, verdict, detail = parts
        ok = verdict == "PASS"
        checks.append({"problem": prob_id, "ok": ok, "checks": [x.strip() for x in detail.split(" | ")]})
        print(f"CHECK {prob_id:26s}: {verdict} | {detail}")

    chk_path = args.out_dir / "checks.ndjson"
    with chk_path.open("w", encoding="utf-8") as f:
        for c in checks:
            f.write(json.dumps(c) + "\n")

    n_ok = sum(1 for c in checks if c["ok"])
    print(f"{len(attempts)} attempts, {n_ok} of {len(checks)} fixed runs pass the checks")
    return 0


if __name__ == "__main__":
    sys.exit(main())
