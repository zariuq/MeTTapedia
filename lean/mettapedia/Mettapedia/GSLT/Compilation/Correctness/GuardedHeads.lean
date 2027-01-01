module

public import Mettapedia.GSLT.Compilation.Correctness.ParameterBindings
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementUnderGuards

/-!
# Complete local reading at a guarded head

The pattern lists each parameter once. The result can use bindings
under arbitrary binders, including collection remainders. There is
no dependency on how the surrounding execution treats equation
search: this fragment uses freshness and nested quantified checks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open ParameterBindings (collect)

structure Shape (q : RewriteRule) where
  operator : String
  parameters : List String
  left : q.left = .apply operator (parameters.map .fvar)
  distinct : parameters.Nodup
  bindings : q.bindings = none
  premises : q.premises.all condition

def find (q : RewriteRule) : Option (Shape q) := do
  let .apply c fields := q.left | none
  let ps ← fields.mapM (fun x => match x with | .fvar y => some y | _ => none)
  if ok : q.left = .apply c (ps.map .fvar) ∧ ps.Nodup ∧ q.bindings = none ∧
      q.premises.all condition then
    return ⟨c,ps,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  else none

abbrev Output := Bindings × List Witness × Pattern

def run (q : RewriteRule) (x : Pattern) : Option Output := do
  let [bs] := Inputs.schematic.matchLeft q x | none
  let children ← sequence (Inputs.schematic.start q) bs q.premises
  let y ← ruleReduct? q bs .schematic
  return (bs,children,y)

private theorem constantSites (ps : List Premise) (ok : ps.all condition) (xs : List Pattern) :
    ps.foldl (fun seen p => seen ++ Inputs.inputSites p ++ premiseSites seen p) xs = xs := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons] at ok
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons]
    cases p <;> try contradiction
    all_goals simpa only [Inputs.inputSites,stepEndpoints,premiseSites,List.append_nil] using ih more

def site (op : String) (ps : List String) : Pattern := .apply "" [.apply op (ps.map .fvar)]

theorem captures (op : String) (ps : List String) (x : String) :
    captureDepth x 0 (site op ps) = if x ∈ ps then some 0 else none := by
  have inside : captureDepthList x 0 (ps.map .fvar) = if x ∈ ps then some 0 else none := by
    induction ps with
    | nil => simp [captureDepthList]
    | cons a ps ih =>
      by_cases h : a = x
      · simp [captureDepthList,captureDepth,h]
      · simp [captureDepthList,captureDepth,h,Ne.symm h,ih]
  simp only [site,captureDepth,captureDepthList,inside]
  by_cases hx : x ∈ ps <;> simp [hx]

namespace Shape

variable {q : RewriteRule} (a : Shape q)

theorem initial :
    Inputs.schematic.start q = implicitFrame (site a.operator a.parameters) 0 := by
  have no : dependencySites q = [] := by simp [dependencySites,a.bindings]
  simp only [Inputs.start,Inputs.sites,Inputs.sitesOf,no,a.left,Address.start,a.bindings,
    constantSites _ a.premises,implicitFrame,site]

theorem matching (x : Pattern) :
    Inputs.schematic.matchLeft q x =
      EquationClosure.ordinary .schematic (.apply a.operator (a.parameters.map .fvar)) x := by
  simp only [Inputs.matchLeft,Inputs.equality,Inputs.leftValue,a.bindings,EquationClosure.ordinary,a.left]

theorem matched (xs : List Pattern) (len : xs.length = a.parameters.length) :
    Inputs.schematic.matchLeft q (.apply a.operator xs) = [collect a.parameters xs] := by
  rw [a.matching,ParameterBindings.head _ _ xs a.distinct len]

theorem inputs {x : Pattern} {bs : Bindings} (yes : bs ∈ Inputs.schematic.matchLeft q x) :
    ∃ xs, x = .apply a.operator xs ∧ xs.length = a.parameters.length ∧ bs = collect a.parameters xs := by
  obtain ⟨xs,rfl,len⟩ : ∃ xs, x = .apply a.operator xs ∧ xs.length = a.parameters.length := by
    rw [a.matching] at yes
    cases x <;> simp only [EquationClosure.ordinary,matchPatternReading] at yes <;> try contradiction
    split at yes
    · rename_i op args eq
      obtain ⟨c,n⟩ := Bool.and_eq_true_iff.mp eq
      rw [List.length_map] at n
      exact ⟨args,by rw [beq_iff_eq.mp c],(beq_iff_eq.mp n).symm⟩
    · contradiction
  rw [a.matched _ len] at yes
  exact ⟨xs,rfl,len,List.mem_singleton.mp yes⟩

theorem reduct (bs : Bindings) :
    ruleReduct? q bs .schematic = applyBindingsMoved? (site a.operator a.parameters) bs 0 q.right := by
  have h := congrArg Frame.sites a.initial
  simp only [Inputs.start] at h
  simp only [ruleReduct?,a.bindings,h]

variable {env : Engine.RelationEnv} {l : LanguageDef.Source} {i : Nat} {x y : Pattern}
  {bs : Bindings} {ds : List Witness} {policy : InternalBoundaryPolicy}

include a in
theorem run_iff (decl : l.rewrites[i]? = some q) :
    run q x = some (bs,ds,y) ↔
      Inputs.StepValid .schematic env l x (.rule i bs ds) y policy := by
  constructor
  · intro result
    unfold run at result
    split at result
    · rename_i b hit
      obtain ⟨ps,guards,out⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨t,reduces,eq⟩ := Option.bind_eq_some_iff.mp out
      cases eq
      have accept := (sequence_iff (env := env) (l := l) (policy := policy) a.premises).mpr ⟨guards,rfl⟩
      have matched : bs ∈ Inputs.schematic.matchLeft q x := by rw [hit]; exact List.mem_cons_self
      cases policy with
      | presentation => exact .rule decl matched accept reduces
      | equational => exact .equationalRule decl matched accept reduces
      | presented => exact .presentedRule decl matched accept reduces
    · contradiction
  · intro yes
    cases yes with
    | rule atRule captured guards out
    | equationalRule atRule captured guards out
    | presentedRule atRule captured guards out =>
      cases Option.some.inj (decl.symm.trans atRule)
      obtain ⟨xs,rfl,len,rfl⟩ := a.inputs captured
      obtain ⟨sub,eq⟩ := (sequence_iff a.premises).mp guards
      subst_vars
      simp only [run,a.matched xs len,sub,out,Option.bind_eq_bind,Option.bind_some]
      rfl

#print axioms run_iff

end Shape
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded
