"""Generate individual Lean kernel witnesses for decoded STAMP systems.

Usage: python3 -B stamp_ordered_kernel.py DATA [ID ...] > Replay.lean
Run the result in a built MeTTapedia Lean project. The parser is external;
the kernel independently reduces both typed checks and derives modelhood.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from stamp_factor import need, sexpr
from tptp_interp_verifier import _parse_cnf_independent

HEADER = """import Mettapedia.Logic.SaturatedModels.OrderedDirectVerifier

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open Mettapedia.Logic.SaturatedModels.OrderedDirect

private theorem splitChecks {α β : Type} (k : ℕ) {xs : List α}
    {make : α → List β} {test : β → Bool}
    (first : ((xs.take k).flatMap make).all test = true)
    (rest : ((xs.drop k).flatMap make).all test = true) :
    (xs.flatMap make).all test = true := by
  have both : (((xs.take k) ++ (xs.drop k)).flatMap make).all test = true := by
    rw [List.flatMap_append, List.all_append, first, rest]
    rfl
  rwa [List.take_append_drop] at both
"""


def direct_proof(count):
    if count < 18:
        return "by decide +kernel"
    # Split on outer orientations. Each one still sees every inner
    # orientation. The final unsliced remainder is checked, never assumed.
    split = "    refine splitChecks 3 ?_ ?_\n    · as_aux_lemma => decide +kernel\n"
    return """by
  simp only [verifyOrderedModelDirect, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold activeExtendedCriticalPairs
""" + split * (count // 3) + """    as_aux_lemma => decide +kernel
  · decide +kernel
  · decide +kernel"""


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


def fin(i):
    return f"⟨{i}, by decide⟩"


def output(row, packet):
    pid = row["id"]
    need(re.fullmatch(r"[0-9]+_[0-9]+", pid), "invalid problem name")
    cnf = row["cnf_raw"]
    digest = sha256(cnf.encode()).hexdigest()
    need(packet["cnf_sha256"] == digest == row["cnf_sha256"], "mismatched CNF")
    ((ax,), (goal,)) = _parse_cnf_independent(cnf)
    need(ax[:2] == ("eq", True) and goal[:2] == ("eq", False), "unexpected input")
    tag, sig, order, laws, _, _, fuel = sexpr(packet["certificate"])
    kind, cs, fs = sig
    need(tag == "OrderedCompletionCert" and kind == "Sig", "bad header")
    funcs = tuple(f for f, n in fs)
    arity = dict((f, int(n)) for f, n in fs)
    names = cs + funcs
    prec = order[-1]
    need(len(set(names)) == len(names) and sorted(prec) == sorted(names), "bad symbols")
    need(arity["m"] == 2 and int(fuel) >= 0 and laws, "bad signature or fuel")
    src = []
    vm = {}

    def term(t, source=False, ground=False):
        k, x = t[:2]
        typ = "GroundTerm" if ground else "Term"
        if k.lower() == "var" and len(t) == 2 and not ground:
            return f"Term.var {vm.setdefault(x, len(vm))}"
        if k.lower() == "const" and len(t) == 2:
            if source and x not in src:
                src.append(x)
            idx = (src if source else cs).index(x)
            return f"{typ}.const {fin(idx)}"
        need(k.lower() == "app" and len(t) == 3 and len(t[2]) == arity[x], "bad term")
        need(not source or x == "m", "non-magma source")
        idx = 0 if source else funcs.index(x)
        args = vec(term(a, source, ground) for a in t[2])
        return f"{typ}.app {fin(idx)} {args}"

    premise = ", ".join(term(t, True) for t in ax[2])
    goal_text = ", ".join(term(t, True, True) for t in goal[2])
    equations = []
    for k, s, t in laws:
        need(k == "Eq", "expected equation")
        vm.clear()
        equations.append(f"⟨{term(s)}, {term(t)}⟩")
    eqs = ",\n  ".join(equations)
    syms = [f".inl ⟨{i}, _⟩" for i in range(len(cs))] + [
        f".inr ⟨{i}, _⟩" for i in range(len(fs))]

    def by_symbol(values):
        return "\n".join(f"  | {s} => {values[x]}" for s, x in zip(syms, names))

    ranking = by_symbol(dict(zip(reversed(prec), range(len(prec)))))
    if order[0] == "KBOSpec":
        _, w0, weights, _ = order
        ws = {x: int(w) for x, w in weights}
        need(len(ws) == len(weights) == len(names) and min(ws.values()) >= 0, "bad weights")
        spec = f"""def wt : SymId Ext → ℕ
{by_symbol(ws)}
def ord : KBOSpec Ext := (mkKBOSpec? {int(w0)} wt rank).get (by decide)"""
        alg, explicit = "kbo", ""
    else:
        need(order[0] == "LPOSpec" and len(order) == 2, "unknown order")
        spec = "def ord : LPOSpec Ext := (mkLPOSpec? rank).get (by decide)"
        alg, explicit = "lpo", " s"
    leaves, fn, base, step = packet["ray"]
    hole = len(leaves)
    need(hole > 0 and step.count(hole) == 1 and
         len(step) == len(base) == arity[fn] and
         all(type(i) is int and 0 <= i < hole for i in base) and
         all(type(i) is int and 0 <= i <= hole for i in step), "bad ray")
    leaf = [f"GroundTerm.const {fin(cs.index(c))}" for c in leaves]
    root = leaf[0] if hole == 1 else f".app pf {vec(leaf[i] for i in base)}"
    siblings = vec("seed" if i == hole else leaf[i] for i in step)
    ar = " ".join(f"| ⟨{i}, _⟩ => {arity[f]}" for i, f in enumerate(funcs))
    return f"""namespace Replay_{pid}
-- CNF: {digest}
-- Presentation and ray: {sha256(json.dumps(packet, sort_keys=True).encode()).hexdigest()}
abbrev Src : LPSignature.{{0,0,0,0}} := DynSig {len(src)} 1 (fun _ => 2)
abbrev Ext : LPSignature.{{0,0,0,0}} := DynSig {len(cs)} {len(fs)} (fun {ar})
def inc : SigInclusion Src Ext where
  mapConst := {vec(fin(cs.index(c)) for c in src)}
  mapFunc := fun _ => {fin(funcs.index('m'))}
  mapFunc_arity := fun _ => rfl
  mapVar := id
def rank : SymId Ext → ℕ
{ranking}
{spec}
def low : Fin {len(cs)} := {fin(cs.index(next(c for c in reversed(prec) if c in cs)))}
def ax : List (Equation Src) := [⟨{premise}⟩]
def goal : List (GroundTerm Src × GroundTerm Src) := [({goal_text})]
def E : List (Equation Ext) := [
  {eqs}]
def pf : Ext.functionSymbols := {fin(funcs.index(fn))}
def seed : GroundTerm Ext := {root}
def sibs : Fin (Ext.functionArity pf) → GroundTerm Ext := {siblings}
def pos : Fin (Ext.functionArity pf) := {fin(step.index(hole))}
theorem low_ok : checkMinConst{alg.upper()} ord low = true := by decide
theorem accepted : verifyOrderedModelDirect inc natDisjointVarSplit E
    ({alg}GroundGtBool ord) ({alg}GtBool ord) low ax goal {int(fuel)} = true := {direct_proof(len(laws))}
theorem ray : checkPumpingRayMin E ({alg}GroundGtBool ord) ({alg}GtBool ord)
    low seed pf sibs pos = true := by decide +kernel

theorem infinite_model :
    let _ := termModelEqStructure {{e | e ∈ E}}
    let _ := inc.reductStructure (TermModel {{e | e ∈ E}})
    Models (ax.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            goal.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {{e | e ∈ E}}) ∧ Infinite (TermModel {{e | e ∈ E}}) := by
  have h := verifyOrderedModelDirect_sound inc Function.injective_id natDisjointVarSplit E
    ord.toReductionOrder (fun u v => {alg}GroundGtBool_iff ord u v)
    (fun s t h γ => {alg}Gt_ground_subst ord ({alg}GtBool_sound ord{explicit} h) γ)
    (checkMinConst{alg.upper()}_sound ord low low_ok) ax goal {int(fuel)} accepted
  exact ⟨h.2.2, checkPumpingRayMin_infinite (O := ord.toReductionOrder)
    (fun u v => {alg}GroundGtBool_iff ord u v)
    (fun s t h γ => {alg}Gt_ground_subst ord ({alg}GtBool_sound ord{explicit} h) γ)
    (checkMinConst{alg.upper()}_sound ord low low_ok) h.1 ray⟩
#print axioms infinite_model
end Replay_{pid}
"""


def render(root, ids):
    rows = json.loads((root / "inputs/manifest_817.json").read_text())["rows"]
    index = {x["id"]: x for x in rows}
    keys = ids or sorted(p.stem for p in (root / "models").glob("*.json"))
    need(len(index) == len(rows) and len(set(keys)) == len(keys) > 0, "missing or repeated row")
    out = [HEADER]
    for k in keys:
        need(k in index and re.fullmatch(r"[0-9]+_[0-9]+", k), "unknown ID")
        out.append(output(index[k], json.loads((root / "models" / (k + ".json")).read_text())))
    return "\n".join(out)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("ids", nargs="*")
    args = cli.parse_args()
    print(render(args.data, args.ids))
