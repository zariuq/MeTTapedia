module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationAddresses
public import Mettapedia.OSLF.MeTTaIL.CanonicalRenaming
public import Mettapedia.GSLT.Compilation.Correctness.EquationFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.AppliedDeclarations

/-! # The supplying endpoint of a conditional law

Sorting starts at the same endpoint in the source signature and in the
local formation. An application can consume a value received earlier.
In that case read its written application back at the supplying side
and check it with the module reader. The executable equation remains
in the order written, including its original direction labels.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ScopedEquationExecution (Orientation orientedRule)
open ContextualApplications (asEquation read_orientation readback)
open LbnfDecode (Decode)
open CollectionViews (Choice sortSide)
open ResolvedCollections (body Placement)

variable {l : LanguageDef}

private theorem checked_names {c d : ParametricDecode.Context}
    (h : ParametricImports.checkNames c = .ok d) : c = d := by
  unfold ParametricImports.checkNames at h
  dsimp only at h
  split at h
  · split at h
    · exact Except.ok.inj h
    · contradiction
  · contradiction

/-- The sort declaration at this ordinal in the signature was read
from precisely the endpoint used for the selected local formation. -/
theorem signature_at (R : TypedOccurrenceReader.Reading l) (i : Fin l.equations.length) :
    ∃ s, R.source.signature.rules[i.val]? = some s ∧
      ParametricImports.ordinaryRule (ParametricDecode.heads R.source.families)
        (orientedRule (l.equations.get i) (sortSide (l.equations.get i))) true = .ok s := by
  obtain ⟨sigs,c,h⟩ := R
  dsimp only
  unfold TypedOccurrenceReader.signature at h
  cases core : CollectionViews.vocabulary l with
  | error msg => rw [core] at h; contradiction
  | ok raw =>
    simp only [core,bind,Except.bind] at h
    split at h
    · contradiction
    · cases checked_names h
      unfold CollectionViews.vocabulary at core
      dsimp only at core
      split at core
      · simp only [bind,Except.bind] at core
        split at core
        · contradiction
        · split at core
          · contradiction
          · rename_i es read
            split at core
            · contradiction
            · cases checked_names core
              have paired := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ read
              have bound := i.isLt.trans_eq paired.length_eq
              exact ⟨_,(List.getElem?_append_left bound).trans (List.getElem?_eq_getElem bound),
                (List.forall₂_iff_get.mp paired).2 _ i.isLt bound⟩
      · contradiction

/-- Implicit dependencies use the named equation reader. A written
application uses the ordinary check on the recovered syntax, including
the supplied operands and their names in the enclosing binders. -/
def present (l : LanguageDef) (first : Orientation) (q : Equation) : Decode Equation := do
  let r := orientedRule q first
  if ResolvedCollections.addressed l r then
    let _ ← ResolvedCollections.supplied .equation l r
    return q
  let named ← (presentEquation l q).mapError reprStr
  let candidate := compareEquation named
  unless coreEquation l candidate do throw s!"ill-scoped collection reading of equation {q.name}"
  return candidate

inductive Presentation (l : LanguageDef) (first : Orientation) (q : Equation) : Equation → Prop where
  | applied (needed : ResolvedCollections.addressed l (orientedRule q first))
      (spelling : RewriteRule) (recovered : readback (orientedRule q first) = .ok spelling)
      (scopeOk : bindNamesRule spelling = spelling)
      (checked : AppliedDeclarations.Written .equation l spelling (orientedRule q first)) :
      Presentation l first q q
  | static (ordinary : ¬ ResolvedCollections.addressed l (orientedRule q first))
      (named : Equation) (read : presentEquation l q = .ok named)
      (checked : coreEquation l (compareEquation named)) :
      Presentation l first q (compareEquation named)

theorem present_iff {q t : Equation} {first : Orientation} :
    present l first q = .ok t ↔ Presentation l first q t := by
  constructor
  · intro ok
    unfold present at ok
    dsimp only at ok
    split at ok
    · rename_i needed
      cases h : ResolvedCollections.supplied .equation l (orientedRule q first) with
      | error msg => rw [h] at ok; contradiction
      | ok src =>
        obtain ⟨back,scope,verified⟩ := ResolvedCollections.supplied_iff.mp h
        rw [h] at ok; cases ok
        exact .applied needed src back scope verified
    · rename_i ordinary
      cases h : presentEquation l q with
      | error msg => simp only [h,Except.mapError,bind,Except.bind] at ok; contradiction
      | ok e =>
        simp only [h,Except.mapError,bind,Except.bind] at ok
        split at ok
        · cases ok
          exact .static ordinary e h (by assumption)
        · contradiction
  · rintro (⟨needed,src,h,scopeOk,ok⟩ | ⟨ordinary,e,h,ok⟩)
    · have good : ResolvedCollections.supplied .equation l (orientedRule q first) = .ok src :=
        ResolvedCollections.supplied_iff.mpr ⟨h,scopeOk,ok⟩
      simp [present,needed,good,bind,Except.bind,pure,Except.pure]
    · simp [present,ordinary,h,ok,Except.mapError,bind,Except.bind,pure,Except.pure]

private theorem named_parts {q t : Equation} (named : presentEquation l q = .ok t) :
    t.name = q.name ∧ ∀ b, q.bindings = some b → t.bindings = some b := by
  unfold presentEquation at named
  split at named
  · cases named; exact ⟨rfl,fun _ e => e⟩
  · cases read : readEquation l q with
    | error msg => rw [read] at named; contradiction
    | ok inferred =>
      simp only [read,bind,Except.bind] at named
      split at named
      · rename_i fixed
        split at named
        · cases named
          constructor
          · unfold readEquation at read
            simp only [bind,Except.bind] at read
            split at read
            · contradiction
            · cases read; rfl
          · intro b specified
            simpa [specified] using fixed
        · contradiction
      · contradiction

theorem Presentation.keeps {q t : Equation} {first} (ok : Presentation l first q t) :
    t.name = q.name ∧ ∀ b, q.bindings = some b → t.bindings = some b := by
  cases ok with
  | applied => exact ⟨rfl,fun _ e => e⟩
  | static _ e h => exact named_parts (t := e) h

/-- A computed operand is accepted by the existing declaration
installer at the supplying endpoint, with its exact input syntax. -/
theorem Presentation.installs {q t : Equation} {first} (ok : Presentation l first q t)
    (needed : EquationClosure.needsAssignment .schematic (orientedRule q first)) :
    t = q ∧ ∃ spelling, readback (orientedRule q first) = .ok spelling ∧
      ∀ sigs, AppliedDeclarations.declaration .equation sigs l spelling (orientedRule q first) =
        .ok (orientedRule q first).bindings := by
  cases ok with
  | static no => exact (no (ResolvedCollections.computed_is_addressed needed)).elim
  | applied _ src recovered _ checked =>
    refine ⟨rfl,src,recovered,fun sigs => AppliedDeclarations.declaration_iff.mpr (.written ?_ ?_)⟩
    · obtain ⟨_,_,_,bound,_⟩ := checked.supplied
      unfold readback at recovered
      simp only [bind,Except.bind] at recovered
      split at recovered
      · contradiction
      · cases recovered
        simp [AppliedDeclarations.explicit,bound]
    · exact Bool.or_eq_true_iff.mpr (.inl (AppliedDeclarations.matchesAt_iff.mpr checked))

open RuleBinding ScopedEquationExecution in
/-- Static substitutions stay admissible after exchanging endpoint
sites, including their distinctness as addressed occurrences. -/
theorem exchange_admission {q : Equation} {b : RuleBindingSpec}
    (ok : admittedFor (orientedRule q .forward) b) :
    admittedFor (orientedRule q .reverse) (exchangeBindings b) := by
  let swap : String × RulePatternSite × List Nat → String × RulePatternSite × List Nat :=
    fun k => (k.1,exchangeSite k.2.1,k.2.2)
  have twice : Function.LeftInverse swap swap := by intro k; simp [swap]
  simp only [admittedFor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨names,tels⟩,distinct⟩,size⟩,uses⟩,fields⟩ := ok
  refine ⟨⟨⟨⟨⟨names,tels⟩,?_⟩,size⟩,uses⟩,?_⟩
  · have transferred := distinct.map twice.injective
    simp only [exchangeBindings,List.map_map]
    rw [List.map_map] at transferred
    exact transferred
  · intro o mem
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp mem
    rw [occurrenceDeclared_exchanged,show (exchangeOccurrence a).site = exchangeSite a.site from rfl,
      occurrenceDepthAtSite?_exchanged]
    exact fields a prior

open ScopedEquationExecution in
private theorem core_needs_no_assignment {l : LanguageDef} {q : Equation}
    (core : coreEquation l q) (side : Orientation) :
    EquationClosure.needsAssignment .schematic (orientedRule q side) = false := by
  change coreRule l (orientedRule q .forward) = true at core
  unfold coreRule at core
  split at core
  · rename_i b bound
    simp only [Bool.and_eq_true] at core
    have allowed := core.1.1.2
    cases side
    · exact EquationClosure.needsAssignment_static bound allowed
    · exact EquationClosure.needsAssignment_static
        (congrArg (Option.map exchangeBindings) bound) (exchange_admission allowed)
  · contradiction

/-- If either matcher reads a supplied argument, the executed law
is exactly the equation produced by placement. -/
theorem Presentation.computed_eq {first side} {q t : Equation} (ok : Presentation l first q t)
    (used : EquationClosure.needsAssignment .schematic (orientedRule t side)) : t = q := by
  cases ok with
  | applied => rfl
  | static _ _ _ core =>
    rw [core_needs_no_assignment core side] at used
    contradiction

open RuleBinding

/-- Only endpoints can bind an implicit argument of the equation.
An explicitly supplied operand may also come from a guard. -/
def endpoints (q : Equation) :=
  ((q.bindings.map RuleBindingSpec.occurrences).getD []).filter fun o =>
    match o.site with
    | .left | .right => true
    | .premise .. => false

def inverseAt (q : Equation) (o : MetavariableOccurrence) := do
  let depth ← occurrenceDepthAtSite? (orientedRule q .forward) o.site o.path
  let js ← variableSpine? depth o.arguments
  return (depth,js)

/-- At least one occurrence of an inferred parameter must determine
its body. Other occurrences can apply it to repeated arguments. -/
def recoverable (source q : Equation) :=
  let written := (source.bindings.map RuleBindingSpec.dependencies).getD []
  let sites := endpoints q
  sites.all fun o => written.any (·.1 == o.name) ||
    sites.any fun use => use.name == o.name && (inverseAt q use).isSome

theorem recoverable_iff {source q : Equation} :
    recoverable source q ↔ ∀ o ∈ endpoints q,
      (∀ a ∈ (source.bindings.map RuleBindingSpec.dependencies).getD [], a.1 ≠ o.name) →
      ∃ use ∈ endpoints q, use.name = o.name ∧ ∃ depth js,
        inverseAt q use = some (depth,js) := by
  simp only [recoverable,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,Option.isSome_iff_exists,Prod.exists]
  simp only [← not_exists,← or_iff_not_imp_left,Prod.exists,exists_prop]

theorem recovery {source q : Equation} (good : recoverable source q)
    {o : MetavariableOccurrence} (member : o ∈ endpoints q)
    (implicitArg : ∀ a ∈ (source.bindings.map RuleBindingSpec.dependencies).getD [], a.1 ≠ o.name) :
    ∃ use ∈ endpoints q, use.name = o.name ∧ ∃ d,
      occurrenceDepthAtSite? (orientedRule q .forward) use.site use.path = some d ∧
      ∀ {v : ContextualValue} {ambient : Nat} {t : Pattern},
        instantiateValue? v ambient d use.arguments = some t →
        recoverValue? v.dependencies ambient d use.arguments t = some v := by
  obtain ⟨use,atSite,same,d,js,ok⟩ := recoverable_iff.mp good o member implicitArg
  obtain ⟨d',address,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,spine,e⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj e
  exact ⟨_,atSite,same,_,address,fun h => CanonicalBags.recoverValue?_instantiateValue? spine h⟩

variable (notationLanguage : LanguageDef)

/-- Choose collection heads once in the written order. Both matchers
of the resulting equation use those same choices. -/
def resolve (l : LanguageDef) (q : Equation) (cs : List (Choice notationLanguage)) : Decode Equation := do
  let row ← ResolvedCollections.select notationLanguage l (orientedRule q .forward) cs
  let t ← present l (sortSide q) (asEquation row .forward)
  unless recoverable q t do throw s!"no binding site determines an implicit argument of {q.name}"
  return t

theorem supported {q t : Equation} {cs} (ok : resolve notationLanguage l q cs = .ok t) :
    recoverable q t := by
  simp only [resolve,bind,Except.bind] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · cases ok; assumption
      · contradiction

theorem resolved {q t : Equation} {cs} (ok : resolve notationLanguage l q cs = .ok t) :
    ∃ chosen, Placement notationLanguage l (orientedRule q .forward) (orientedRule chosen .forward) cs ∧
      Presentation l (sortSide q) chosen t ∧
      ∀ side, List.Forall₂ (Linked (bareLabels notationLanguage) (orientedRule q side)
        (orientedRule chosen side)) (body (orientedRule q side)).2 (body (orientedRule chosen side)).2 := by
  unfold resolve at ok
  cases selected : ResolvedCollections.select notationLanguage l (orientedRule q .forward) cs with
  | error msg => rw [selected] at ok; contradiction
  | ok row =>
    have placed : Placement notationLanguage l (orientedRule q .forward)
        (orientedRule (asEquation row .forward) .forward) cs := by
      rw [read_orientation]
      exact ResolvedCollections.placement selected
    simp only [selected,bind,Except.bind] at ok
    split at ok
    · contradiction
    · rename_i result issued
      split at ok
      · cases ok
        exact ⟨_,placed,present_iff.mp issued,oriented_addresses placed⟩
      · contradiction

#print axioms supported
#print axioms recovery
#print axioms signature_at
#print axioms present_iff
#print axioms Presentation.installs
#print axioms Presentation.computed_eq
#print axioms resolved

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
