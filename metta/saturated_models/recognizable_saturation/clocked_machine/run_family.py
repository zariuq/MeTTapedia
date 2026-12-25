"""Run provers on the clocked problems, record every attempt and check the final sets.

  python3 -I run_family.py OUT_DIR [--vampire V] [--eprover E] [--seconds N] --checker CMD...

CMD runs ClockedProblems.lean, which prints the problems from the Lean definitions. Each attempt gives
one JSON line: problem, configuration, exact flags, SZS status, termination reason, wall time, exit
code. Raw outputs are kept. The two problems of the tagged machine get only the `fixed` runs.

At the end the `fixed` run (the report) and the `fixed-trace` run (the same with active clauses and
precedences printed) of each problem with both `sep` clauses go to the verified checks. Without
--vampire only these checks are made, on the runs that are in OUT_DIR.
"""
import argparse, json, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SYSTEMS = ["machine", "compare", "parity"]
SWITCHES = ["111", "110", "101", "100", "011", "010", "001", "000"]
TAGGED = ["machine2-111", "machine2-011"]
CHECKED = [f"{s}-{k}" for s in SYSTEMS for k in ("111", "011")] + TAGGED
WANTED = ["p", "l", "step", "run", "h0", "h1", "z", "s"]          # smallest first
OFF = ["-av", "off", "-updr", "off", "-fde", "none", "-bce", "off"]
SHOW = ["--show_active", "on", "--proof_extra", "full", "--show_ordering", "on"]


def run(cmd, cwd, wall):
    t = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=wall)
        return p.stdout + p.stderr, p.returncode, time.monotonic() - t
    except subprocess.TimeoutExpired as e:
        out = e.stdout or b""
        return (out.decode() if isinstance(out, bytes) else out), "wall-timeout", time.monotonic() - t


def status(text):
    m = re.search(r"SZS status (\w+)", text)
    r = re.search(r"Termination reason: (.*)", text)
    return (m.group(1) if m else None), (r.group(1).strip() if r else None)


def index_order(vampire, problem, cwd):
    out, _, _ = run([vampire, "--mode", "vampire", "-t", "1", "-to", "lpo", "-sp", "occurrence",
                     "--show_ordering", "on", problem], cwd, 20)
    block = out.split("begin of function precedences =====")[1].split("% ===== end of function")[0]
    return [line.split()[1] for line in block.splitlines() if line.startswith("% ")]


def check(out, checker):
    failed = []
    with open(out / "checks.ndjson", "w") as f:
        for name in CHECKED:
            files = [out / "problems" / f"{name}.p", *(out / "raw" / f"{name}.{c}.txt" for c in ("fixed", "fixed-trace"))]
            p = subprocess.run([*checker, "check", *name.split("-"), *(str(x.resolve()) for x in files)],
                               capture_output=True, text=True)
            lines = p.stdout.split("\n")[:-1]
            ok = p.returncode == 0 and all(f"{x}: pass" in lines for x in ("problem", "report", "active", "order"))
            f.write(json.dumps({"problem": name, "checks": lines, "exit": p.returncode, "ok": ok}) + "\n")
            print(name, "; ".join(lines) or p.stderr[-300:])
            failed += [] if ok else [name]
    print(f"all {len(CHECKED)} runs pass" if not failed else f"not accepted: {failed}")
    sys.exit(1 if failed else 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire")
    ap.add_argument("--eprover")
    ap.add_argument("--seconds", type=int, default=10)
    ap.add_argument("--checker", nargs=argparse.REMAINDER, required=True)
    a = ap.parse_args()
    if not a.vampire:
        return check(a.out, a.checker)
    vampire = str(Path(shutil.which(a.vampire) or a.vampire).resolve())
    eprover = a.eprover and str(Path(shutil.which(a.eprover) or a.eprover).resolve())
    raw, problems = a.out / "raw", a.out / "problems"
    raw.mkdir(parents=True, exist_ok=True)
    problems.mkdir(exist_ok=True)
    names = [f"{s}-{k}" for s in SYSTEMS for k in SWITCHES]

    def show(name):
        p = subprocess.run([*a.checker, "print", *name.split("-")], capture_output=True, text=True, check=True)
        (problems / f"{name}.p").write_text(p.stdout)
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(show, names + TAGGED))
    T = ["-t", str(a.seconds), "-m", "3000"]
    base = [vampire, "--mode", "vampire", *T]
    records = []
    for name in names + TAGGED:
        problem = f"problems/{name}.p"
        order = index_order(vampire, problem, a.out)
        if sorted(order) != sorted(WANTED):
            raise SystemExit(f"unexpected symbols in {name}: {order}")
        fp = raw / f"{name}.precedence"
        fp.write_text(",".join(str(order.index(f)) for f in WANTED) + "\n")
        fixed = ["-to", "lpo", "--function_precedence", str(fp.resolve())]
        confs = {"fixed": [*base, *fixed, "-s", "11", *OFF], "fixed-trace": [*base, *fixed, "-s", "11", *OFF, *SHOW]}
        if name in names:
            confs |= {
                "recorded": [*base, "-to", "lpo", "-sp", "frequency", "-s", "11", *OFF],
                "default": base,
                "fmb": [vampire, "--mode", "vampire", *T, "-sa", "fmb"],
                "kbo": [*base, "-to", "kbo", "-s", "11", *OFF],
            }
            for s in ["1", "2", "3", "4", "10", "1011", "-11"]:
                confs[f"fixed-s{s}"] = [*base, *fixed, "-s", s, *OFF]
            if eprover:
                confs["eprover-auto"] = [eprover, "--auto", "--tptp3-format", "-s", f"--cpu-limit={a.seconds}"]
        for conf, cmd in confs.items():
            text, code, wall = run([*cmd, problem], a.out, a.seconds + 20)
            (raw / f"{name}.{conf}.txt").write_text(text)
            szs, reason = status(text)
            flags = [("PRECEDENCE" if x == str(fp.resolve()) else x) for x in cmd[1:]]
            records.append({"problem": name, "conf": conf, "flags": flags, "status": szs, "reason": reason,
                            "wall": round(wall, 3), "exit": code})
    with open(a.out / "attempts.ndjson", "w") as f:
        for r in records:
            f.write(json.dumps(r) + "\n")
    records = [r for r in records if r["problem"] in names]
    confs = sorted({r["conf"] for r in records})
    print("Satisfiable per configuration (of 24):")
    for c in confs:
        got = [r["problem"] for r in records if r["conf"] == c and r["status"] == "Satisfiable"]
        other = sorted({str(r["status"] or r["reason"]) for r in records if r["conf"] == c
                        and r["status"] != "Satisfiable"})
        print(f"  {c:12s} {len(got):2d}   otherwise: {other}")
    print(len(records), "attempts")
    check(a.out, a.checker)


if __name__ == "__main__":
    main()
