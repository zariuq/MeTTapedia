"""Altered copies of the recorded run must be refused, each for the stated reason.

    python3 -I test_checks.py CHECKER...

CHECKER runs ClockedProblems.lean. Harmless changes (renamed variables, reordered literals, turned
equations, comments in the report) must still pass. A crash is not a refusal.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROBLEM = (HERE / "universal.p").read_text()
REPORT = (HERE / "vampire_universal.tptp").read_text()
ACTIVE = (HERE / "vampire_universal_active.txt").read_text()


def swap(text, old, new, count=1):
    if text.count(old) != count:
        raise SystemExit(f"test is out of date: {text.count(old)} times {old!r}")
    return text.replace(old, new)


def clause(name):
    m = re.search(rf"cnf\({name},axiom,\n.*?\)\.\n\n?", REPORT, re.S)
    if not m:
        raise SystemExit(f"test is out of date: no clause {name}")
    return m[0]


def edit(name, old, new):
    c = clause(name)
    return REPORT.replace(c, swap(c, old, new))


def named(pattern):
    """The name of the report clause that matches."""
    m = [n for n, b in re.findall(r"cnf\((u\d+),axiom,\s*(.*?)\)\.\n", REPORT, re.S)
         if re.fullmatch(pattern, " ".join(b.split()))]
    if len(m) != 1:
        raise SystemExit(f"test is out of date: {len(m)} clauses match {pattern}")
    return m[0]


V = r"X\d"
RUN_Z = named(rf"run\(z,{V}\) = {V}|{V} = run\(z,{V}\)")
RUN_S = named(rf"run\(s\({V}\),{V}\) = run\({V},step\({V}\)\)")
DIST = named(r"h0 != h1|h1 != h0")
C1 = named(rf"(sep\({V}\) \| h0 != run\({V},{V}\)|h0 != run\({V},{V}\) \| sep\({V}\))")
R0 = named(rf"[^|]*!= run\({V},{V}\) \| [^|]*!= run\({V},{V}\)")
ACT = [l for l in ACTIVE.splitlines(True) if "[SA] active" in l]
ACT_C1 = next(l for l in ACT if re.search(r"\]: sep\(X1\) \| h0 != run\(X0,X1\)", l))
MARK0, MARK1 = "% SZS output start Definitions and Model Updates.\n", "% SZS output end Definitions and Model Updates.\n"

GOOD = {
    "as recorded": (PROBLEM, REPORT, ACTIVE),
    "variables renamed": (PROBLEM, edit(RUN_S, clause(RUN_S), re.sub(r"X(\d)", r"Y\1", clause(RUN_S))), ACTIVE),
    "variables exchanged": (PROBLEM, edit(RUN_S, clause(RUN_S), clause(RUN_S).replace("X0", "Q").replace("X1", "X0").replace("Q", "X1")), ACTIVE),
    "literals exchanged": (PROBLEM, edit(C1, "sep(X1) | h0 != run(X0,X1)", "h0 != run(X0,X1) | sep(X1)"), ACTIVE),
    "equation turned": (PROBLEM, edit(C1, "h0 != run(X0,X1)", "run(X0,X1) != h0"), ACTIVE),
    "remark added": (PROBLEM, "% a remark\n" + REPORT, ACTIVE),
}
BAD = {
    # the problem
    "one symbol of the problem": (swap(PROBLEM, "run(z,C) = C", "run(z,C) = z"), REPORT, ACTIVE, "problem: FAIL (clause run0 differs)"),
    "a clause removed": (swap(PROBLEM, "cnf(c2,axiom, run(T,C) != h1 | ~sep(C)).\n", ""), REPORT, ACTIVE, "problem: FAIL (clause c2 is missing)"),
    "a clause added": (PROBLEM + "cnf(more,axiom, h0 = h1).\n", REPORT, ACTIVE, "problem: FAIL (clause more is not in the problem)"),
    "a clause twice": (PROBLEM + "cnf(c2,axiom, run(T,C) != h1 | ~sep(C)).\n", REPORT, ACTIVE, "problem: FAIL (a clause occurs twice)"),
    "another target": (swap(PROBLEM, "~sep(C)", "~sep(T)"), REPORT, ACTIVE, "problem: FAIL (clause c2 differs)"),
    "unsupported syntax": (swap(PROBLEM, "cnf(run0,axiom,", "fof(run0,axiom,"), REPORT, ACTIVE, "problem: FAIL (not readable)"),
    # the report
    "final clause removed": (PROBLEM, REPORT.replace(clause(R0), ""), ACTIVE, "report: FAIL (missing"),
    "final clause twice": (PROBLEM, REPORT.replace(clause(R0), clause(R0) * 2), ACTIVE, "39 clauses, expected 38"),
    "one replaced by a copy": (PROBLEM, REPORT.replace(clause(R0), clause(RUN_Z)), ACTIVE, "report: FAIL (missing"),
    "sign changed": (PROBLEM, edit(DIST, "!=", "="), ACTIVE, f"clause {DIST} is not a final clause"),
    # an instance is implied, but it does not replace the clause
    "two variables made equal": (PROBLEM, edit(RUN_S, clause(RUN_S), clause(RUN_S).replace("X1", "X0")), ACTIVE, "report: FAIL (missing"),
    "weaker clause": (PROBLEM, edit(DIST, "!= h1", "!= h1 | sep(z)"), ACTIVE, f"clause {DIST} is not a final clause"),
    "stronger clause": (PROBLEM, edit(C1, " | h0 != run(X0,X1)", ""), ACTIVE, f"clause {C1} is not a final clause"),
    "another role": (PROBLEM, edit(DIST, "axiom", "hypothesis"), ACTIVE, f"clause {DIST} has another role"),
    "another status": (PROBLEM, swap(REPORT, "status Satisfiable", "status GaveUp"), ACTIVE, "report: FAIL (status GaveUp)"),
    "a model update": (PROBLEM, swap(REPORT, MARK0, MARK0 + "cnf(d,axiom, sep(X0)).\n"), ACTIVE, "1 lines of definitions or model updates"),
    "no update section": (PROBLEM, swap(REPORT, MARK0 + MARK1, ""), ACTIVE, "report: FAIL (not readable)"),
    "cut off": (PROBLEM, REPORT[:REPORT.index("% SZS output end Saturation.")], ACTIVE, "report: FAIL (not readable)"),
    "two status lines": (PROBLEM, "% SZS status Satisfiable for universal\n" + REPORT, ACTIVE, "report: FAIL (not readable)"),
    "clause after the end": (PROBLEM, REPORT + "cnf(x,axiom, h0 = h1).\n", ACTIVE, "report: FAIL (not readable)"),
    # the active clauses
    "two literals marked": (PROBLEM, REPORT, ACTIVE.replace(ACT_C1, swap(ACT_C1, "nSel:1", "nSel:2")), "active: FAIL (2 marked literals"),
    "other literal marked": (PROBLEM, REPORT, ACTIVE.replace(ACT_C1, swap(ACT_C1, "sep(X1) | h0 != run(X0,X1)", "h0 != run(X0,X1) | sep(X1)")), "another marked literal"),
    "active clause removed": (PROBLEM, REPORT, ACTIVE.replace(ACT_C1, ""), "active: FAIL (missing"),
    "active clause twice": (PROBLEM, REPORT, ACTIVE.replace(ACT_C1, ACT_C1 * 2), "39 active clauses, expected 38"),
    "trace of another problem": (PROBLEM, REPORT, (HERE / "family/runs/machine-011_active.txt").read_text(), "37 active clauses, expected 38"),
    "another precedence": (PROBLEM, REPORT, swap(ACTIVE, "% p 2\n% l 0\n", "% l 0\n% p 2\n"), "order: FAIL"),
}


def main():
    checker = sys.argv[1:]
    if not checker:
        raise SystemExit(__doc__)
    wrong = 0
    with tempfile.TemporaryDirectory() as t:
        def ask(texts):
            files = [Path(t) / n for n in ("problem.p", "report.txt", "active.txt")]
            for f, text in zip(files, texts):
                f.write_text(text)
            return subprocess.run([*checker, "check", "machine", "111", *map(str, files)], capture_output=True, text=True)
        for name, texts in GOOD.items():
            p = ask(texts)
            ok = p.returncode == 0 and "FAIL" not in p.stdout and p.stdout.count(": pass") == 4
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} accepted: {name}" + ("" if ok else f"\n{p.stdout}{p.stderr[-300:]}"), flush=True)
        for name, (*texts, reason) in BAD.items():
            if texts == [PROBLEM, REPORT, ACTIVE]:
                raise SystemExit(f"test is out of date: {name} changes nothing")
            p = ask(texts)
            ok = p.returncode == 1 and reason in p.stdout
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} refused: {name}: {reason}" + ("" if ok else f"\n{p.stdout}{p.stderr[-300:]}"), flush=True)
    print(f"{len(GOOD)} accepted, {len(BAD)} refused as expected" if not wrong else f"{wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
