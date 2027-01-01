module

public import Mettapedia.OSLF.MeTTaIL.LinearReading
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
public import Mettapedia.OSLF.MeTTaIL.NonrecursiveReduction
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProfile

/-!
# Reading algebraic rules in the scoped step

For variables and constructor applications the keys of a match are
exactly the free names. The same observation certifies the support
test for a declaration, whether or not its result duplicates variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL

open Syntax GeneralFirstOrderProjection Substitution
open ReferenceStep CaptureBindingSpec

namespace GeneralFirstOrderProjection.FirstOrder

/-- The order of ordinary variables agrees with that of the occurrence
list at every starting address. None of them binds a collection rest. -/
theorem occurrence_keys {p : Pattern} (ordinary : FirstOrder p) (cap : String → Nat)
    (site : RulePatternSite) (path : List Nat) (d : Nat) :
    (spineOccurrences cap site path d p).map (fun o => (o.occurrence.name,o.restKind)) =
      p.freeFvarNames.map (·,none) := by
  induction ordinary generalizing path with
  | metavariable => rfl
  | constructor label args _ ih =>
    simp only [spineOccurrences, Pattern.freeFvarNames]
    suffices ∀ (ps : List Pattern) (i : Nat), (∀ x ∈ ps, x ∈ args) →
        (spineOccurrencesList cap site path d i ps).map (fun o => (o.occurrence.name,o.restKind)) =
          (Pattern.freeFvarNamesList ps).map (·,none) from this args 0 fun _ m => m
    intro ps
    induction ps with
    | nil => intro _ _; rfl
    | cons t ts tail =>
      intro i subset
      simp only [spineOccurrencesList, Pattern.freeFvarNamesList, List.map_append,
        ih t (subset _ List.mem_cons_self), tail (i+1) (fun x m => subset x (List.mem_cons_of_mem _ m))]

theorem free_names {p : Pattern} (ordinary : FirstOrder p) : freeVars p = p.freeFvarNames := by
  induction ordinary with
  | metavariable => rw [freeVars, Pattern.freeFvarNames]
  | constructor op args _ children =>
    simp only [freeVars, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    exact List.flatMap_congr children

theorem canonical {p : Pattern} (ordinary : FirstOrder p) : p.hasCanonicalBinderMetadata := by
  induction ordinary with
  | metavariable => rfl
  | constructor op args _ children =>
    exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff args).mpr children

theorem supports {l r : Pattern} (left : FirstOrder l) (right : FirstOrder r)
    (supplied : ∀ x ∈ r.freeFvarNames, x ∈ l.freeFvarNames) : MatchedOccurrences.supports l r := by
  unfold MatchedOccurrences.supports
  dsimp only
  apply List.all_eq_true.mpr
  intro o member
  apply List.contains_iff_mem.mpr
  rw [left.occurrence_keys]
  have key := List.mem_map_of_mem (f := fun a : SpineOccurrence => (a.occurrence.name,a.restKind)) member
  rw [right.occurrence_keys] at key
  obtain ⟨x,seen,eq⟩ := List.mem_map.mp key
  exact List.mem_map.mpr ⟨x,supplied x seen,eq⟩

end GeneralFirstOrderProjection.FirstOrder

namespace ReferenceStep

def Algebraic (l : LanguageDef.Source) : Prop :=
  ∀ r ∈ l.rewrites, FirstOrder r.left ∧ FirstOrder r.right ∧
    ∀ x ∈ r.right.freeFvarNames, x ∈ r.left.freeFvarNames

theorem Algebraic.direct {l : LanguageDef.Source} (syntaxOk : Algebraic l) (aligned : ReferenceProfile l)
    (unconditional : NonrecursiveReduction.isUnconditionalAligned l) : MatchedOccurrences.Direct l := by
  intro r member
  obtain ⟨left,right,bound⟩ := syntaxOk r member
  have read := (ruleAligned_parts (aligned _ member)).1
  have no := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp unconditional _ member)).1
  exact ⟨List.isEmpty_iff.mp no,.inr ⟨ruleAligned_leftByCapture (aligned _ member),left.supports right bound,
    fun _ _ => by simp [computedResult,read]⟩⟩

#print axioms Algebraic.direct

end ReferenceStep

end Mettapedia.OSLF.MeTTaIL
