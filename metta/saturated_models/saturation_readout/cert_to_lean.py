"""Translate the branch certificates of a checked cover report into Lean, where the kernel checks them again.

  python3 -I -B cert_to_lean.py PROBLEM.p REPORT.json --name NAME > FILE.lean

The problem must use the signature of the parity template (constant z, unary s, predicates even, odd, fire,
pair, variables X and Y) plus nullary split atoms. For every branch of the report the program it leaves
(branches.reduce) is written as Lean data without the clauses of the upper predicates, which the
certificate reads by descent; the certificate becomes a `DTA` over `Fin n` with representatives. The
kernel then decides closure (`ClosedUnder`) and the finite justification check (`JustCheck`), and the least
model of each lower program follows from `exact` and `justified_of_check`. Nothing of the Python checker is
trusted: the translation writes data, and the Lean file is accepted only if the kernel accepts it.
"""
import argparse, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from branches import reduce
from regular import is_var, parse_atom, parse_term
from tptp import read_problem

PREDS = {"even": 1, "odd": 1, "fire": 0, "pair": 2}
VARS = {"X": "xt", "Y": "yt"}


def term(t):
    if is_var(t):
        if t not in VARS:
            raise SystemExit(f"variable {t} is outside the template signature")
        return VARS[t]
    if t == ("z",):
        return "zt"
    if t[0] == "s" and len(t) == 2:
        return f"(st {term(t[1])})"
    raise SystemExit(f"term {t} is outside the template signature")


def ground(t):
    if t == ("z",):
        return "gz"
    if not is_var(t) and t[0] == "s" and len(t) == 2:
        return f"(gs {ground(t[1])})"
    raise SystemExit(f"representative {t} is outside the template signature")


def atom(a):
    p, args = a[0], a[1:]
    if PREDS.get(p) != len(args):
        raise SystemExit(f"atom {a} is outside the template signature")
    if p == "fire":
        return "fireA"
    return f"({p}A {' '.join(term(x) for x in args)})"


def ground_atom(a):
    p, args = a[0], a[1:]
    if PREDS.get(p) != len(args):
        raise SystemExit(f"atom {a} is outside the template signature")
    if p == "fire":
        return "fireG"
    return f"({p}G {' '.join(ground(x) for x in args)})"


def accepts(cert, a):
    """The certificate's verdict on a closed atom, computed here only to choose which theorem to state."""
    ix = {s: i for i, s in enumerate(cert["states"])}
    zstate = next(d[2] for d in cert["delta"] if d[0] == "z")
    succ = {d[1][0]: d[2] for d in cert["delta"] if d[0] == "s"}

    def state(t):
        return zstate if t == ("z",) else succ[state(t[1])]
    return [state(x) for x in a[1:]] in cert["accept"].get(a[0], [])


def slug(a):
    def t(x):
        n = 0
        while not is_var(x) and x[0] == "s":
            x, n = x[1], n + 1
        return str(n) if x == ("z",) and n else ("z" if x == ("z",) else "t")
    return a[0] + "".join(t(x) for x in a[1:])


def clause(lits):
    heads = [a for pos, a in lits if pos]
    if len(heads) != 1:
        raise SystemExit(f"the branch leaves a clause that is not definite: {lits}")
    body = [atom(a) for pos, a in lits if not pos]
    return f"⟨{atom(heads[0])}, [{', '.join(body)}]⟩", heads[0][0]


def automaton(cert, tag):
    states = cert["states"]
    n = len(states)
    ix = {s: i for i, s in enumerate(states)}
    consts = [d for d in cert["delta"] if d[0] == "z"]
    succ = {ix[d[1][0]]: ix[d[2]] for d in cert["delta"] if d[0] == "s"}
    if len(consts) != 1 or set(succ) != set(range(n)):
        raise SystemExit("the certificate must give one state for z and a successor for every state")
    table = " else ".join(f"if q = {i} then {succ[i]}" for i in range(n - 1)) + f" else {succ[n - 1]}"
    rel = []
    for p, k in PREDS.items():
        tuples = cert["accept"].get(p, [])
        if k == 0:
            rel.append(f"    | .{p}, _ => {'true' if tuples else 'false'}")
        elif not tuples:
            rel.append(f"    | .{p}, _ => false")
        else:
            alts = " ∨ ".join("(" + " ∧ ".join(f"qs {j} = {ix[s]}" for j, s in enumerate(tp)) + ")" for tp in tuples)
            rel.append(f"    | .{p}, qs => decide ({alts})")
    reps = " else ".join(f"if q = {ix[s]} then some {ground(parse_term(t))}" for s, t in cert["reps"].items())
    if len(cert["reps"]) != n:
        raise SystemExit("every state needs a representative")
    return n, f"""def succ_{tag} : Fin {n} → Fin {n} := fun q => {table}

def aut_{tag} : DTA sig (Fin {n}) where
  constState _ := {ix[consts[0][2]]}
  funState _ qs := succ_{tag} (qs 0)
  relState
{chr(10).join(rel)}

def rep_{tag} : Fin {n} → Option G := fun q => {reps} else none

theorem rep_{tag}_some : ∀ q, (rep_{tag} q).isSome := by decide

def reps_{tag} : Reps aut_{tag} where
  rep := rep_{tag}
  rep_state q t h := by
    fin_cases q <;> simp [rep_{tag}] at h <;> subst h <;> rfl
  const_closed _ := rep_{tag}_some _
  fun_closed _ _ _ := rep_{tag}_some _

def fin_{tag} : Finite sig (Fin {n}) where
  states := List.finRange {n}
  states_complete q := List.mem_finRange q
  consts := [()]
  consts_complete _ := by simp
  funs := [()]
  funs_complete _ := by simp
  rels := [.even, .odd, .fire, .pair]
  rels_complete r := by cases r <;> simp
  ground := gz"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("report", type=Path)
    ap.add_argument("--name", default="routes")
    ap.add_argument("--atom", action="append", default=[], help="a closed atom to state in every branch")
    a = ap.parse_args()
    report = json.loads(a.report.read_text())
    clauses = read_problem(a.problem)
    split = [parse_atom(s) for s in report["split"]]
    out = [f"import Mettapedia.Logic.SaturatedModels.SaturationReadout.TemplateUnfolding", "",
           f"/-! Generated by cert_to_lean.py from {a.report.name} and {a.problem.name}. For every branch of the",
           "report: the program it leaves without the clauses of the upper predicates, the certificate as an",
           "automaton, and the kernel's check of closure and of the finite justification condition. -/", "",
           "open Mettapedia.Logic.LP Mettapedia.Logic.SaturatedModels.Regular",
           "open Mettapedia.Logic.SaturatedModels.SaturationReadout Mettapedia.Logic.SaturatedModels.SaturationReadout.Template",
           "", f"namespace Mettapedia.Validation.SaturatedModels.SaturationReadout.{a.name.capitalize()}Branches", ""]
    for b in report["branches"]:
        value = dict(zip(split, b["assignment"]))
        tag = "_".join(str(s[0]) for s, v in zip(split, b["assignment"]) if v) or "none"
        upper = set(b["certificate"].get("upper", []))
        lower = []
        for name, role, lits, origin in reduce(clauses, split, value):
            text, head = clause(lits)
            if head not in upper:
                lower.append((name, text))
        n, aut = automaton(b["certificate"], tag)
        depth = b["certificate"].get("depth", 1)
        out += [f"/-- Branch {tag}: the program it leaves, without {', '.join(sorted(upper)) or 'nothing'}. -/",
                f"def prog_{tag} : Program sig :=",
                "  [ " + ",\n    ".join(f"{t}  -- {nm}" if False else t for nm, t in lower) + " ]", "",
                aut, "",
                f"theorem closed_{tag} : ClosedUnder aut_{tag} reps_{tag} prog_{tag} := by",
                "  unfold ClosedUnder", "  decide", "",
                f"theorem check_{tag} : JustCheck aut_{tag} reps_{tag} fin_{tag} prog_{tag} rank {depth} := by",
                "  unfold JustCheck", "  decide", "",
                f"theorem exact_{tag} : leastHerbrandModel (kbOf prog_{tag}) = aut_{tag}.interp :=",
                f"  exact closed_{tag} (justified_of_check check_{tag})", "",
                f"#print axioms exact_{tag}", ""]
        for text in a.atom:
            at = parse_atom(text)
            lean_atom = ground_atom(at)
            hyp = f"(decideLeast_iff closed_{tag} (justified_of_check check_{tag}) _)"
            if accepts(b["certificate"], at):
                out += [f"theorem {slug(at)}_{tag} : {lean_atom} ∈ leastHerbrandModel (kbOf prog_{tag}) :=",
                        f"  {hyp}.mp (by decide)", ""]
            else:
                out += [f"theorem not_{slug(at)}_{tag} : {lean_atom} ∉ leastHerbrandModel (kbOf prog_{tag}) :=",
                        f"  fun h => absurd ({hyp}.mpr h) (by decide)", ""]
    out += [f"end Mettapedia.Validation.SaturatedModels.SaturationReadout.{a.name.capitalize()}Branches", ""]
    print("\n".join(out))


if __name__ == "__main__":
    main()
