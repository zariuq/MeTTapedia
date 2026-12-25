"""Altered copies of the printed history must be refused, each for the stated reason.

    python3 -I -B test_history.py

The unchanged history must pass, and the stored witnesses must be the ones check_history.py writes. Also run
with -O.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "horn_survey"))
from check_history import check
from survey import read_problem

HISTORY = (HERE / "vampire_universal_history.txt").read_text()
PROBLEM = read_problem(HERE / "universal.p", HERE)
REPORT = (HERE / "vampire_universal.tptp").read_text()
checks = wrong = 0


def swap(old, new):
    if HISTORY.count(old) < 1:
        raise SystemExit(f"test is out of date: {old!r} not found")
    return HISTORY.replace(old, new)


def expect(name, history, reason, report=REPORT):
    global checks, wrong
    checks += 1
    _, _, problems = check(history, PROBLEM, report)
    ok = any(reason in p for p in problems) if reason else not problems
    wrong += not ok
    print(f"{'ok   ' if ok else 'WRONG'} {name}" + ("" if ok else f": {problems[:3]}"))


expect("the printed history", HISTORY, None)
# the target changed, same kind of clause
expect("another conclusion for a superposition", swap("new: 43. h1 != X0 | ~sep(X0) [", "new: 43. h0 != X0 | ~sep(X0) ["),
       "43. h0 != X0 | ~sep(X0) [superposition 38,1]: not reproduced")
expect("another conclusion for a resolution",
       swap("new: 50. step(p(p(l,l),p(l,p(p(l,l),l)))) != X0 | h0 != run(X1,X0) [",
            "new: 50. step(p(p(l,l),p(l,p(p(l,l),l)))) != X0 | h1 != run(X1,X0) ["), "50. ")
# the same conclusion from another parent
expect("a superposition with another parent", swap("[superposition 38,1]", "[superposition 38,2]"),
       "43. h1 != X0 | ~sep(X0) [superposition 38,2]: not reproduced")
expect("a subsumption resolution with another parent", swap("[forward subsumption resolution 63,33]",
       "[forward subsumption resolution 63,31]"), "[forward subsumption resolution 63,31]: not reproduced")
# a step under another rule
expect("an equality resolution called superposition", swap("[equality resolution 51]", "[superposition 51,51]"),
       "[superposition 51,51]: not reproduced")
expect("an unknown rule", swap("[resolution 44,36]", "[induction 44,36]"), "[induction 44,36]: not reproduced")
# an obligation removed
expect("a step that later steps use, deleted", "\n".join(l for l in HISTORY.splitlines()
       if not l.startswith("[SA] new: 31. ")), "a parent is not printed before it")
expect("an input that is not in the problem", swap("new: 34. h0 != h1 [input(axiom)]", "new: 34. h0 != z [input(axiom)]"),
       "34. h0 != z [input(axiom)]: not reproduced")
expect("a final clause with no step", "\n".join(l for l in HISTORY.splitlines() if not l.startswith("[SA] new: 66. ")),
       "final clause not in the history")
expect("a final clause added to the report", HISTORY, "final clause not in the history",
       REPORT.replace("% SZS output end Saturation.", "cnf(u99,axiom,\n    sep(h0)).\n\n% SZS output end Saturation.", 1))

# the stored witnesses are the ones this program writes
checks += 1
written = []
check(HISTORY, PROBLEM, REPORT, written)
stored = [l for l in (HERE / "vampire_universal_witnesses.txt").read_text().splitlines() if not l.startswith("%")]
ok = stored == written and len(written) == 79
wrong += not ok
print(f"{'ok   ' if ok else 'WRONG'} the stored witnesses, written again")

print(f"{checks} checks, {wrong} wrong")
sys.exit(1 if wrong else 0)
