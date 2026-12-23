"""Four problems that differ in one closed term: the machine with a time limit, restarted from a fixed tree.

  python3 -I -B run_restarts.py OUT_DIR --vampire V --checker CMD...

CMD runs ClockedProblems.lean. The problems are printed from the Lean definition, compared with the
stored ones, given to the prover, and the final sets are passed to the verified checks.
"""
import argparse, json, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_family import OFF, SHOW, WANTED, index_order, run, status

# What the machine does from the tree, by direct execution.
TREES = {"plpppllppllplplpllpll": "output 0 after 5 steps", "plppplpllpplpllpllpll": "output 1 after 4 steps",
         "plpppllppllpllpll": "stuck after 5 steps", "plppppllpllplpllpll": "still running after 60 steps"}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--seconds", type=int, default=10)
    ap.add_argument("--checker", nargs=argparse.REMAINDER, required=True)
    a = ap.parse_args()
    vampire = str(Path(shutil.which(a.vampire) or a.vampire).resolve())
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    failed = 0
    with open(out / "attempts.ndjson", "w") as log:
        for tree, fate in TREES.items():
            name = f"restart-machine-{tree}"
            text = subprocess.run([*a.checker, "print", name, "111"], capture_output=True, text=True, check=True).stdout
            problem = out / f"{name}.p"
            problem.write_text(text)
            stored = HERE / "restarts" / problem.name
            if stored.exists() and stored.read_text() != text:
                raise SystemExit(f"{stored.name} is not the printed problem")
            order = index_order(vampire, problem.name, out)
            fp = out / f"{name}.precedence"
            fp.write_text(",".join(str(order.index(f)) for f in WANTED) + "\n")
            base = [vampire, "--mode", "vampire", "-t", str(a.seconds), "-m", "3000"]
            fixed = [*base, "-to", "lpo", "--function_precedence", fp.name, "-s", "11", *OFF]
            confs = {"fixed": fixed, "fixed-trace": [*fixed, *SHOW], "default": base,
                     "kbo": [*base, "-to", "kbo", "-s", "11", *OFF], "fmb": [*base, "-sa", "fmb"]}
            for conf, cmd in confs.items():
                answer, code, wall = run([*cmd, problem.name], out, a.seconds + 20)
                (out / f"{name}.{conf}.txt").write_text(answer)
                szs, reason = status(answer)
                log.write(json.dumps({"tree": tree, "machine": fate, "conf": conf, "flags": cmd[1:], "status": szs,
                                      "reason": reason, "wall": round(wall, 3), "exit": code}) + "\n")
                print(f"{tree:22s} {conf:12s} {szs or reason} ({wall:.2f} s)")
            p = subprocess.run([*a.checker, "check", name, "111", *(str(x) for x in (
                problem, out / f"{name}.fixed.txt", out / f"{name}.fixed-trace.txt"))], capture_output=True, text=True)
            failed += p.returncode != 0
            print("  " + "; ".join(p.stdout.splitlines()) + p.stderr[-300:])
    print("all final sets pass" if not failed else f"{failed} final sets refused")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
