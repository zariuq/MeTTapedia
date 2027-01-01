module

public import Mettapedia.OSLF.MeTTaIL.FixedInputAgreement
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepTabled

/-!
# Tabling with supplied requests and stationary answers

Presentations of a request can change its shape. Require the enumerator to
retain canonical binder metadata on canonical inputs. Then the local
conditions on an aligned witness suffice for the whole derivation,
including choices of representatives, repeated calls and quantified bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed

open Syntax Match Substitution

def CanonicalPresentations (present : Pattern → List Pattern) : Prop :=
  ∀ s, s.hasCanonicalBinderMetadata → ∀ t ∈ present s, t.hasCanonicalBinderMetadata

namespace Presented

private def frame : Inputs → Pattern → Pattern → Frame
  | .literal, s, _ => ⟨s, none, 0⟩
  | .schematic, _, a => ⟨a, none, 0⟩

private theorem next (i : Inputs) (s a : Pattern) :
    i.next (frame i s a) = frame i s a := by cases i <;> rfl

private theorem initial {r : RewriteRule} (ordinary : Address.start r = none) (i : Inputs) :
    i.start r = frame i (captureSites r) (Inputs.schematic.sites r) := by
  cases i with
  | literal => rfl
  | schematic => simp only [Inputs.start, ordinary, frame]

private theorem subject {t r} (simple : Simple r) (clean : Pattern.hasCanonicalBinderMetadata t)
    (i : Inputs) : i.matchLeft r t = matchRule r t := by
  cases i with
  | literal => rfl
  | schematic => exact left simple clean

private theorem finish {r : RewriteRule} {bs : Bindings}
    (same : SameDepths (captureSites r) (Inputs.schematic.sites r)) (full : CompleteRight r bs)
    (i : Inputs) : ruleReduct? r bs i = ruleReduct? r bs .literal := by
  cases i with
  | literal => rfl
  | schematic => exact (reduct same full).symm

private theorem request {s a bs src} (same : SameDepths s a) (filled : Inputs.missing bs src = [])
    (i : Inputs) (p : Premise) (result : Bindings) :
    i.request? (frame i s a) bs (i.level (frame i s a) p) src result =
      applyBindingsMoved? a bs (stepDepth a p) src := by
  cases i with
  | literal =>
    change applyBindingsMoved? s bs (stepDepth s p) src = _
    rw [same.call, same.instantiate]
  | schematic =>
    simp only [frame, Inputs.request?, Inputs.level, Option.any_none, Bool.false_eq_true,
      ite_false, ite_true, supplied filled, Option.bind_eq_bind, Option.bind_some, Inputs.send]

private theorem response {s a p dst v} (safe : Stable a (stepDepth a p) dst v)
    (clean : v.hasCanonicalBinderMetadata) (i : Inputs) (entered : Option Bindings) :
    i.outputs (frame i s a) (i.level (frame i s a) p) dst v entered = matchPattern dst v := by
  cases i with
  | literal => rfl
  | schematic =>
    simp only [frame, Inputs.level, Option.any_none, Bool.false_eq_true, ite_false, ite_true,
      outputs _ safe clean]

private theorem resolve {bs src m} (filled : Inputs.missing bs src = [])
    (canon : Canonical.Values bs) (got : Canonical.Values m) (i : Inputs) (result : Bindings) :
    i.resolve? bs src m result = mergeBindings bs m := by
  cases i with
  | literal => rfl
  | schematic =>
    simp only [Inputs.resolve?, supplied filled, Option.bind_eq_bind, Option.bind_some]
    exact (Canonical.merge canon got).1

private theorem members {s a c} (root : (captureDepth c 0 a).getD 0 = 0)
    (i : Inputs) (x : String) (p : Premise) :
    i.localSites (frame i s a) c x p =
      frame i (bodySites s c x) (Inputs.schematic.localSites ⟨a,none,0⟩ c x p).sites := by
  cases i with
  | literal => rfl
  | schematic => simp only [frame, Inputs.localSites, root, max_self, ite_true, Option.map_none]

variable {env : Engine.RelationEnv} {l : LanguageDef.Source} {present : Pattern → List Pattern}
  {i : Inputs} (j : Inputs)

private theorem guard {s a bs p result} (ok : Stationary a bs p)
    (valid : Inputs.PremiseValid i env l (frame i s a) bs p (.base result) result (.presented present)) :
    Inputs.PremiseValid j env l (frame j s a) bs p (.base result) result (.presented present) := by
  cases valid with
  | presentedFreshness h =>
    apply Inputs.PremiseValid.presentedFreshness
    cases i <;> cases j <;> simpa only [frame, Inputs.scope, ok.guard] using h
  | presentedQuery h =>
    apply Inputs.PremiseValid.presentedQuery
    cases i <;> cases j <;> simpa only [frame, Inputs.scope, ok.query_presented] using h

set_option maxRecDepth 3500 in
mutual
private theorem step (canonical : CanonicalPresentations present) {w t u} (ok : Aligned l w) (clean : Pattern.hasCanonicalBinderMetadata t)
    (valid : Inputs.StepValid i env l t w u (.presented present)) :
    Inputs.StepValid j env l t w u (.presented present) := by
  cases ok with
  | @rule k r first ws final chosen ordinary simple same conditions full =>
    cases valid with
    | presentedRule index hit children out =>
      cases Option.some.inj (index.symm.trans chosen)
      rw [initial ordinary] at children
      obtain ⟨rfl, mapped⟩ := premises canonical conditions children
      apply Inputs.StepValid.presentedRule chosen
      · rwa [subject simple clean, ← subject simple clean i]
      · rwa [initial ordinary]
      · rwa [finish same full, ← finish same full i]
termination_by sizeOf w

private theorem premise (canonical : CanonicalPresentations present) {s a bs p w final result} (ok : AlignedPremise l s a bs p w final)
    (valid : Inputs.PremiseValid i env l (frame i s a) bs p w result (.presented present)) :
    result = final ∧
      Inputs.PremiseValid j env l (frame j s a) bs p w result (.presented present) := by
  cases ok with
  | base safe =>
    have unique : result = final := by cases valid <;> rfl
    subst result
    exact ⟨rfl, guard j safe valid⟩
  | @step s a bs p src dst w v m result same ends filled safe clean canon got asked inner =>
    cases valid with
    | presentedStep endpoints moved redexMember stepped candidateMember output combined =>
      cases Prod.mk.inj (Option.some.inj (endpoints.symm.trans ends)) with
      | intro hsrc hdst =>
        cases hsrc
        cases hdst
        rw [request same filled] at moved
        refine ⟨rfl, .presentedStep ends ?_ redexMember (step canonical inner
          (canonical _ (asked _ moved) _ redexMember) stepped) candidateMember ?_ ?_⟩
        · rwa [request same filled]
        · simpa only [response safe clean] using output
        · simpa only [resolve filled canon got] using combined
  | @each s a bs c x p ws kind vs found root bodies =>
    cases valid with
    | presentedForAll value rest =>
      cases Option.some.inj (value.symm.trans found)
      rw [members root] at rest
      refine ⟨rfl, .presentedForAll found ?_⟩
      rw [members root]
      exact each canonical bodies rest
termination_by sizeOf w

private theorem premises (canonical : CanonicalPresentations present) {s a bs ps ws final result} (ok : AlignedList l s a bs ps ws final)
    (valid : Inputs.PremisesValid i env l (frame i s a) bs ps ws result (.presented present)) :
    result = final ∧
      Inputs.PremisesValid j env l (frame j s a) bs ps ws result (.presented present) := by
  cases ok with
  | nil => cases valid; exact ⟨rfl, .presentedNil _⟩
  | cons first later =>
    cases valid with
    | presentedCons head tail =>
      obtain ⟨rfl, mapped⟩ := premise canonical first head
      rw [next] at tail
      obtain ⟨eq, rest⟩ := premises canonical later tail
      exact ⟨eq, .presentedCons mapped (by rwa [next])⟩
termination_by sizeOf ws

private theorem each (canonical : CanonicalPresentations present) {s a bs x p vs ws} (ok : AlignedEach l s a bs x p vs ws)
    (valid : Inputs.ForAllValid i env l (frame i s a) bs x p vs ws (.presented present)) :
    Inputs.ForAllValid j env l (frame j s a) bs x p vs ws (.presented present) := by
  cases ok with
  | nil => cases valid; exact .presentedNil
  | cons first later =>
    cases valid with
    | presentedCons head tail =>
      exact .presentedCons (premise canonical first head).2 (each canonical later tail)
termination_by sizeOf ws
end

/-- Equality of verdicts for the very same derivation, with the same
source, result, substitutions and selected representatives. -/
theorem valid_iff {w t u} (ok : Aligned l w) (clean : Pattern.hasCanonicalBinderMetadata t)
    (canonical : CanonicalPresentations present) :
    Fixed.StepValid env l t w u (.presented present) ↔
      ReferenceStep.StepValid env l t w u (.presented present) :=
  ⟨step .schematic canonical ok clean, step .literal canonical ok clean⟩

/-- A stable table can combine several proofs with the same rule and
target. Check alignment on the representatives actually stored
in the finite table. A stable miss then rules out every aligned derivation
of the given rule and target, regardless of which proof the table kept. -/
theorem table_iff {t u : Pattern} {fuel k : Nat} (clean : t.hasCanonicalBinderMetadata)
    (canonical : CanonicalPresentations present)
    (aligned : ∀ w, (w,u) ∈ tabledSteps env l present fuel t → w.ruleIndex = k → Aligned l w)
    (enough : tabledEnough env l present fuel t = true) :
    (∃ w, (w,u) ∈ tabledSteps env l present fuel t ∧ w.ruleIndex = k) ↔
      ∃ w, Aligned l w ∧ ReferenceStep.StepValid env l t w u (.presented present) ∧ w.ruleIndex = k := by
  constructor
  · rintro ⟨w, listed, rule⟩
    exact ⟨w, aligned w listed rule, (valid_iff (aligned w listed rule) clean canonical).mp (tabledSteps_sound listed), rule⟩
  · rintro ⟨w, ok, valid, rule⟩
    obtain ⟨v, listed, index⟩ := tabledSteps_complete enough
      ((valid_iff ok clean canonical).mpr valid)
    exact ⟨v, listed, index.trans rule⟩

end Presented

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed
