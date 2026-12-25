"""The clocked problems with another way of counting steps.

  python3 -I run_clocks.py OUT_DIR --vampire V [--problems DIR] [--seconds N]

Three changes to the clause for the next clock value, on the three systems with all clauses:

  double  run(s(T),C) = run(T,step(step(C)))
  tree    run(l,C) = C and run(p(l,T),C) = run(T,step(C)), without the symbols z and s
  outer   run(s(T),C) = step(run(T,C))

DIR has the problems that run_family.py prints. Same options as there. Every attempt gives one JSON line; problems and raw outputs are kept.
"""
import argparse
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_family import OFF, SYSTEMS, WANTED, index_order, run, status

ZERO = "cnf(run0,axiom, run(z,C) = C).\n"
NEXT = "cnf(runs,axiom, run(s(T),C) = run(T,step(C))).\n"
CLOCKS = {
    "double": (ZERO, "cnf(runs,axiom, run(s(T),C) = run(T,step(step(C)))).\n"),
    "tree": ("cnf(run0,axiom, run(l,C) = C).\n", "cnf(runs,axiom, run(p(l,T),C) = run(T,step(C))).\n"),
    "outer": (ZERO, "cnf(runs,axiom, run(s(T),C) = step(run(T,C))).\n"),
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--problems", type=Path, default=HERE / "out" / "family" / "problems")
    ap.add_argument("--seconds", type=int, default=10)
    a = ap.parse_args()
    vampire = str(Path(shutil.which(a.vampire) or a.vampire).resolve())
    (a.out / "raw").mkdir(parents=True, exist_ok=True)
    base = [vampire, "--mode", "vampire", "-t", str(a.seconds), "-m", "3000"]
    done = {}
    with open(a.out / "attempts.ndjson", "w") as f:
        for clock, (zero, succ) in CLOCKS.items():
            for system in SYSTEMS:
                name = f"{system}-{clock}"
                text = (a.problems / f"{system}-111.p").read_text()
                if text.count(ZERO) != 1 or text.count(NEXT) != 1:
                    raise SystemExit("clock clauses not found")
                (a.out / f"{name}.p").write_text(text.replace(ZERO, zero).replace(NEXT, succ))
                order = index_order(vampire, f"{name}.p", a.out)
                wanted = [x for x in WANTED if x in order]
                if sorted(order) != sorted(wanted):
                    raise SystemExit(f"unexpected symbols in {name}: {order}")
                fp = a.out / "raw" / f"{name}.precedence"
                fp.write_text(",".join(str(order.index(x)) for x in wanted) + "\n")
                fixed = ["-to", "lpo", "--function_precedence", str(fp.resolve())]
                confs = {"fixed": [*base, *fixed, "-s", "11", *OFF],
                         "recorded": [*base, "-to", "lpo", "-sp", "frequency", "-s", "11", *OFF],
                         "kbo": [*base, "-to", "kbo", "-s", "11", *OFF], "default": base}
                for s in ["1", "2", "3", "4", "10", "1011", "-11"]:
                    confs[f"fixed-s{s}"] = [*base, *fixed, "-s", s, *OFF]
                for conf, cmd in confs.items():
                    out, code, wall = run([*cmd, f"{name}.p"], a.out, a.seconds + 20)
                    (a.out / "raw" / f"{name}.{conf}.txt").write_text(out)
                    szs, reason = status(out)
                    flags = ["PRECEDENCE" if x == str(fp.resolve()) else x for x in cmd[1:]]
                    f.write(json.dumps({"problem": name, "conf": conf, "flags": flags, "status": szs,
                                        "reason": reason, "wall": round(wall, 3), "exit": code}) + "\n")
                    done.setdefault((clock, conf), []).append((system, szs or reason))
    for (clock, conf), rs in done.items():
        print(f"{clock:7s} {conf:12s}", ", ".join(f"{s}: {r}" for s, r in rs))


if __name__ == "__main__":
    main()
