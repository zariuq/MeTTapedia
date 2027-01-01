module

public import Mettapedia.GSLT.Control.TypedOperatorTemplates

/-!
# Interpreting a whole constructor signature

Check the image of each declared operation at the sorts of its
arguments. An unmentioned operation receives the identical expression,
checked in the receiver like every other image. Bare collections are
formed by their carrier rules. The result transports every derivation
of the original open sorting judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Typing

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (substitute substituteList_eq_map)
open LanguageDef.WellSorted

def expression (f : Action) (r : GrammarRule) : Pattern :=
  match lookup f r.label r.params.length with
  | none => .apply r.label ((List.range r.params.length).map Pattern.bvar)
  | some a => a.image

theorem application (f : Action) (r : GrammarRule) (xs : List Pattern)
    (len : xs.length = r.params.length) :
    build f r.label xs = substitute (slots xs) (expression f r) := by
  unfold build expression
  rw [len]
  cases lookup f r.label r.params.length
  · simp only [substitute,substituteList_eq_map,List.map_map]
    apply congrArg (Pattern.apply r.label)
    apply List.ext_getElem (by simp [len])
    intro j lt _
    simp [Function.comp_def,substitute,slots,List.getElem?_eq_getElem lt]
  · rfl

def verify (k : Syntax.LanguageDef.Source) (f : Action) (r : GrammarRule) : Bool :=
  if usesBareCollection? r then
    k.terms.any fun s => decide (s.bareParams = r.bareParams ∧ s.category = r.category)
  else
    (r.params.mapM parameterType?).any fun Δ =>
      check k r.params Δ (expression f r) (.base r.category)

def signature (l k : Syntax.LanguageDef.Source) (f : Action) :=
  l.terms.all (verify k f)

variable {l k : Syntax.LanguageDef.Source} {f : Action}
  {F : FreeTypeContext} {Γ : List TypeExpr} {xs : List Pattern} {r : GrammarRule}

theorem received (ok : signature l k f) (declared : r ∈ l.terms) (tagged : ¬ UsesBareCollection r)
    (inputs : ArgumentsHaveTypes k F Γ xs r.params) :
    HasType k F Γ (build f r.label xs) (.base r.category) := by
  have yes := List.all_eq_true.mp ok _ declared
  have ordinary : ¬ usesBareCollection? r := fun eq =>
    tagged ((usesBareCollection?_eq_true_iff _).mp eq)
  rw [verify,ite_eq_right ordinary] at yes
  cases reads : r.params.mapM parameterType? with
  | none => rw [reads] at yes; contradiction
  | some Δ =>
    rw [reads,Option.any_some] at yes
    rw [application _ _ _ inputs.length_eq]
    exact sound inputs reads yes

theorem bare (ok : signature l k f) (declared : r ∈ l.terms) (view : UsesBareCollection r) :
    ∃ s ∈ k.terms, s.bareParams = r.bareParams ∧ s.category = r.category := by
  have yes := List.all_eq_true.mp ok _ declared
  rw [verify,ite_eq_left ((usesBareCollection?_eq_true_iff _).mpr view)] at yes
  simpa only [List.any_eq_true,decide_eq_true_eq] using yes

private theorem shape (f : Action) {p : TermParam} {x : Pattern}
    (ok : MatchesParameterRepresentation p x) : MatchesParameterRepresentation p (term f x) := by
  cases p with
  | simple => trivial
  | abstractionNamed =>
    obtain ⟨nm,b,rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff ..).mp ok
    trivial
  | multiAbstractionNamed =>
    obtain ⟨m,ns,b,rfl⟩ := (matchesParameterRepresentation_multiAbstractionNamed_iff ..).mp ok
    trivial

mutual
theorem typed (ok : signature l k f) {Γ x t} (h : HasType l F Γ x t) :
    HasType k F Γ (term f x) t := by
  cases h with
  | bvar atVar => exact .bvar atVar
  | fvar atVar => exact .fvar atVar
  | constructor present regular inputs =>
    rw [term,args]
    exact received ok present regular (typedArgs ok inputs)
  | lambda body => exact .lambda (typed ok body)
  | multiLambda body => exact .multiLambda (typed ok body)
  | subst body argument => exact .subst (typed ok body) (typed ok argument)
  | collection elems =>
    rw [term,args]
    exact .collection (typedElems ok elems)
  | collectionConstructor present kind elems =>
    obtain ⟨s,inK,shape,cat⟩ := bare ok present ⟨_,_,_,kind⟩
    rw [term,args,← cat]
    exact .collectionConstructor inK (shape.trans kind) (typedElems ok elems)

theorem typedArgs (ok : signature l k f) {Γ xs ps} (h : ArgumentsHaveTypes l F Γ xs ps) :
    ArgumentsHaveTypes k F Γ (xs.map (term f)) ps := by
  cases h with
  | nil => exact .nil
  | cons display t x rest => exact .cons (shape f display) t (typed ok x) (typedArgs ok rest)

theorem typedElems (ok : signature l k f) {Γ xs t} (h : ElementsHaveType l F Γ xs t) :
    ElementsHaveType k F Γ (xs.map (term f)) t := by
  cases h with
  | nil => exact .nil _ _
  | cons x rest => exact .cons (typed ok x) (typedElems ok rest)
end

#print axioms received
#print axioms typed

end Mettapedia.GSLT.Control.OperatorTemplates.Typing
