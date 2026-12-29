module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.NegativeCalls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.SortInference

/-!
# Sorts of external relations in a parametric presentation

A ground use can supply the signature of an external relation. An
unresolved occurrence supplies no information. Repeated ground uses must
agree, and at least one must determine the whole signature. The caller
then checks all rules against the resulting declarations. No answer is
installed by inferring a signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations

open Parametric
open Parametric.Unification
open ParametricDecode (Declarations Hypothesis)
open ParametricDeclarations (Providers)
open SortInference (Context lookup element?)
open LbnfDecode (Decode)

variable {H : Sorts} {V : Type}

/-- Permit any sort constructor, including binder and collection sorts,
but neither a rigid variable of the caller nor a fresh unknown. -/
def closed : SortExpr V → Option (SortExpr (Parameter []))
  | .param _ => none
  | .con c as => return .con c (← as.mapM closed)
  | .arrow a b => return .arrow (← closed a) (← closed b)
  | .multiBinder a => return .multiBinder (← closed a)
  | .collection k a => return .collection k (← closed a)

def into (V : Type) (x : Parameter []) : SortExpr V :=
  False.elim (List.not_mem_nil x.property)

theorem closed_iff (s : SortExpr V) (t : SortExpr (Parameter [])) :
    closed s = some t ↔ s = t.subst (into V) := by
  induction s using SortExpr.structuralCases generalizing t with
  | variableCase x =>
    cases t with
    | param y => exact False.elim (List.not_mem_nil y.property)
    | _ => simp [closed,SortExpr.subst]
  | constructorCase c as ih =>
    have hs (bs : List (SortExpr (Parameter []))) :
        as.mapM closed = some bs ↔ as = bs.map (SortExpr.subst (into V)) := by
      induction as generalizing bs with
      | nil => cases bs <;> simp
      | cons a as i =>
        have head := ih a (by simp)
        have tail := i (fun x hx => ih x (by simp [hx]))
        cases bs <;> simp [List.mapM_cons, Option.bind_eq_some_iff, head, tail]
    cases t with
    | param y => exact False.elim (List.not_mem_nil y.property)
    | _ => simp [closed,SortExpr.subst,Option.bind_eq_some_iff,hs,and_comm]
  | _ =>
    cases t with
    | param y => exact False.elim (List.not_mem_nil y.property)
    | _ => simp_all [closed,SortExpr.subst,Option.bind_eq_some_iff,and_comm]

structure Evidence where
  demands : List String := []
  signatures : Providers := []

abbrev Read := StateT Evidence (Except String)

def collect [DecidableEq V] (Γ : Context H V) (j : Judgments.Call) : Read Unit := do
  if Γ.declarations.judgments.any (·.body.form.label == j.head) then return
  modify fun s => {s with demands := j.head :: s.demands}
  let (args,p) ← (j.args.mapM (SortInference.term Γ)).run {}
  let some σ := solve p.constraints | throw s!"inconsistent arguments to {j.head}"
  let some ts := args.mapM (fun t => closed (apply σ t).expr) | return
  if let some known := (← get).signatures.lookup j.head then
    unless ts = known do throw s!"incompatible signatures for {j.head}"
  else
    modify fun s => {s with signatures := (j.head,ts) :: s.signatures}

def premise [DecidableEq V] (Γ : Context H V) : Hypothesis (Ty H V) → Read Unit
  | .call c => collect Γ c
  | .fresh x a body => do
    let Γ' := { Γ with free := (x,rigid a) :: Γ.free, bound := rigid a :: Γ.bound }
    let _ ← body.mapM (premise Γ')
  | .assuming c body => do
    collect Γ c
    let _ ← body.mapM (premise Γ)
  | .each xs x p => do
    let some a := (lookup Γ xs).bind element? | throw s!"expected a collection named {xs}"
    premise {Γ with free := (x,a) :: Γ.free} p
  | .absent .. | .proving .. => pure ()

def infer (d : Declarations H) : Decode Providers := do
  let action : Read Unit := do
    for s in d.rules do
      let Γ : Context H (Parameter s.names) :=
        { declarations := d, free := s.body.context.map (Prod.map id rigid) }
      for p in s.body.hypotheses do premise Γ p
  let (_,ev) ← action.run {}
  for name in ev.demands do
    unless (ev.signatures.lookup name).isSome do throw s!"no ground signature for {name}"
  return ev.signatures.reverse

def supply (c : ParametricDecode.Context) : Decode ParametricDecode.Context := do
  let names := c.signature.rules.flatMap fun r => r.body.hypotheses.flatMap NegativeCalls.asked
  let js ← NegativeCalls.additions (·.body.form.label) NegativeCalls.inputs c.signature.judgments names
  let d := {c.signature with judgments := c.signature.judgments ++ js}
  ParametricDeclarations.withProviders ⟨c.families,d⟩ (← infer d)

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations
