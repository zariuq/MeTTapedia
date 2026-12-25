"""Altered copies of the printed history, its witnesses and the Lean checker must be refused, each for the stated
reason.

    python3 -I -B mutate_history.py LEAN_ROOT

LEAN_ROOT is a built Mettapedia project (at least `lake build
Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PrintedSteps`). For an altered text, the kernel must prove that
the whole check fails, that the witnesses are still numbered as the steps, and which step is refused first, or that no
step is refused but a reported clause is not printed. For a checker that lost a side condition, the soundness proof
must fail inside `conclusion_sound`. Any other error, such as a missing build, fails the test. The expected verdicts
are stated here and must also be what check_history.py finds.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "horn_survey"))
from check_history import check
from survey import read_problem

FILES = {"problem": "universal.p", "history": "vampire_universal_history.txt",
         "witnesses": "vampire_universal_witnesses.txt", "report": "vampire_universal.tptp"}
CHECKER = "Mettapedia/Logic/SaturatedModels/RecognizableSaturation/PrintedSteps.lean"

LEAN = """import Mettapedia.Tools.Formats.SaturatedModels.FileChars
import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PrintedSteps

set_option maxRecDepth 100000
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

def problemText : List Char := file_chars% "problem"
def historyText : List Char := file_chars% "history"
def witnessText : List Char := file_chars% "witnesses"
def reportText : List Char := file_chars% "report"

/-- The number of the first step that is refused, if any. -/
def firstRefused (problem : List (List Literal)) : Known → List (Printed × Witness) → Option Nat
  | _, [] => none
  | k, (s, w) :: rest =>
      if ruleOK w s.rule s.parents && checkStep problem k w s.clause then
        firstRefused problem ((s.num, s.clause) :: k) rest
      else some s.num

/-- The whole check; are the witnesses numbered as the steps; the first refused step; are the reported
clauses printed. -/
def verdict : Option (Bool × Bool × Option Nat × Bool) :=
  match parse problemText, readHistory historyText, readWitnesses witnessText, readReport reportText with
  | some P, some H, some W, some R =>
      some (historyCheck problemText historyText witnessText reportText, H.map (·.num) == W.map (·.1),
        firstRefused (P.map (·.body)) [] (H.zip (W.map (·.2))),
        R.clauses.all fun e => H.any fun s => covers s.clause e.body)
  | _, _, _, _ => none

theorem refused : verdict = some (false, true, EXPECTED) := by decide +kernel
"""


def drop_line(text, start):
    lines = text.splitlines(keepends=True)
    kept = [l for l in lines if not l.startswith(start)]
    if len(kept) != len(lines) - 1:
        raise SystemExit(f"test is out of date: no single line {start!r}")
    return "".join(kept)


def swap(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"test is out of date: {old!r} does not occur once")
    return text.replace(old, new)


# name, changes to the texts, expected first refused step and whether every reported clause is printed
TEXTS = [
    ("another conclusion for a superposition",
     {"history": lambda t: swap(t, "new: 43. h1 != X0 | ~sep(X0) [", "new: 43. h0 != X0 | ~sep(X0) [")},
     43, True),
    ("the same step from another parent",
     {"history": lambda t: swap(t, "new: 43. h1 != X0 | ~sep(X0) [superposition 38,1]",
                                "new: 43. h1 != X0 | ~sep(X0) [superposition 38,2]"),
      "witnesses": lambda t: swap(t, "step(n43,sup(n38,n1,", "step(n43,sup(n38,n2,")},
     43, True),
    ("another position in a witness",
     {"witnesses": lambda t: swap(t, "step(n43,sup(n38,n1,subst(bind(X0,z),bind(X1,Y0)),subst(bind(X0,Y0)),n0,path(n1)",
                                  "step(n43,sup(n38,n1,subst(bind(X0,z),bind(X1,Y0)),subst(bind(X0,Y0)),n0,path(n0)")},
     43, True),
    # step 24 is the only step that alone gives a reported clause and that no later step uses
    ("the step of a reported clause deleted",
     {"history": lambda t: drop_line(t, "[SA] new: 24. "), "witnesses": lambda t: drop_line(t, "step(n24,")},
     None, False),
]

# name, old, new: each replaces a side condition of one rule by one that admits unsound steps
CHECKS = [
    ("equality resolution with a condition that always holds", "if same a b then some rest else none",
     "if same a a then some rest else none"),
    ("resolution of literals with the same sign", "if alike N (complement L) then some (restC ++ restD) else none",
     "if alike N L then some (restC ++ restD) else none"),
    ("subsumption resolution in which the removed literal covers itself",
     "if alike L (complement m) && restD.all (fun x => rest.any (alike x)) then some rest else none",
     "if alike L (complement m) && restD.all (fun x => C.any (alike x)) then some rest else none"),
]

TOOL_ERRORS = ("unknown identifier", "unknown constant", "unknown namespace", "unexpected token", "failed to read",
               "incompatible header", "object file", "no such file")


def lean(root, path):
    proc = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True, cwd=root)
    return proc.returncode, proc.stdout + proc.stderr


def errors(out):
    return [(int(m[1]), m[2]) for m in re.finditer(r":(\d+):\d+: error(?:\([^)]*\))?: (.*)", out)]


def main():
    root = Path(sys.argv[1]).resolve()
    texts = {k: (HERE / v).read_text() for k, v in FILES.items()}
    checks = wrong = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        problem = read_problem(HERE / FILES["problem"], HERE)
        for name, changes, first, printed in TEXTS:
            checks += 1
            new = {k: changes[k](v) if k in changes else v for k, v in texts.items()}
            if set(changes) != {"witnesses"}:
                # the program finds its own witnesses, so a change to the stored ones alone is invisible to it
                _, _, problems = check(new["history"], problem, new["report"])
                steps = [int(p.split(".")[0]) for p in problems if not p.startswith("final clause")]
                if (min(steps, default=None), not any(p.startswith("final clause") for p in problems)) != (first, printed):
                    raise SystemExit(f"test is out of date: check_history.py finds {problems[:2]} for {name}")
            for k, v in new.items():
                (tmp / k).write_text(v)
            expected = f"{'none' if first is None else f'some {first}'}, {str(printed).lower()}"
            (tmp / "Refused.lean").write_text(LEAN.replace("EXPECTED", expected))
            status, out = lean(root, tmp / "Refused.lean")
            ok = status == 0 and not errors(out)
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} {name}: the kernel proves the check false, first refused step and "
                  f"reported clauses {expected}" + ("" if ok else f"\n{out[-1500:]}"))
        source = (root / CHECKER).read_text()
        lines = source.splitlines()
        start = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem conclusion_sound"))
        end = next(i for i, l in enumerate(lines, 1) if l.startswith("/-! ## Steps and histories"))
        for name, old, new in CHECKS:
            checks += 1
            (tmp / "PrintedSteps.lean").write_text(swap(source, old, new))
            status, out = lean(root, tmp / "PrintedSteps.lean")
            errs = errors(out)
            ok = status != 0 and errs and all(start <= n < end for n, _ in errs) and \
                not any(t in msg.lower() for _, msg in errs for t in TOOL_ERRORS)
            wrong += not ok
            print(f"{'ok   ' if ok else 'WRONG'} {name}: the soundness proof fails at line "
                  f"{', '.join(str(n) for n, _ in errs[:3])}, inside conclusion_sound"
                  + ("" if ok else f"\n{out[-1500:]}"))
    print(f"{checks} mutations, {wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
