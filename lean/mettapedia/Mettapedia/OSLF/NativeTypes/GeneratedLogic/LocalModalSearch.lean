module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ContextLabels
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Substitution

/-!
# Modal queries from locally complete successor lists

A presentation may be complete at a given source even when the rules
do not preserve its typed domain globally. The transfer law below only
asks for equivalence of results when the presented result is admitted.
The executable checks **every** listed result before concluding that a
step is impossible. A failed check leaves the question open.

Unfolding the requested fixed points avoids having to bound the number
of reachable states. Running out of unfoldings is inconclusive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.LocalModalSearch

open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness

variable {env : RelationEnv} {language : LanguageDef.Source} {reading : LanguageReading}
    {canon : Pattern → Pattern} {domain : Pattern → Bool} {present : Pattern → List Pattern}
    {labels : StepLabel → Bool}

/-- The proof obligation for one layer of scoped steps. The domain
test in the conclusion is discharged by the executor at the successor. -/
def Transfers (env : RelationEnv) (language : LanguageDef.Source) (reading : LanguageReading)
    (canon : Pattern → Pattern) (domain : Pattern → Bool) (present : Pattern → List Pattern)
    (labels : StepLabel → Bool) : Prop :=
  ∀ {s w t}, domain s = true → StepValid env language s w t →
    ∃ p ∈ present (canon s), ∃ w' t', StepValid env language p w' t' ∧
      (∀ l, labels l = true → l.admits w = l.admits w') ∧
      (domain t' = true → ObjectEquivalent env language reading t' t)

theorem covered (canonical : Canonical env language canon domain reading)
    (reference : reading.rules = .reference)
    (transfer : Transfers env language reading canon domain present labels)
    {fuel : ℕ} {l : StepLabel} (eligible : l.admittedBy labels = true)
    {term : Pattern} {next : List Pattern}
    (listed : canonicalList.listedOwn env language reading fuel canon domain present l term = some next) :
    ∀ target, (referenceStructure env language reading).step term l target →
      ∃ item ∈ next, ObjectEquivalent env language reading item target := by
  rintro target ⟨state,_,s,t,w,before,_,valid,_,after,admits⟩
  have own := StepLabel.isContext_of_admittedBy eligible
  rw [placed_iff own] at before
  unfold canonicalList.listedOwn at listed
  rw [ite_eq_left (isStateBool_of_isState state)] at listed
  split at listed
  · rename_i checks
    obtain ⟨⟨good,enough⟩,_⟩ := by simpa only [Bool.and_eq_true] using checks
    split at listed
    · rename_i checked
      cases listed
      rw [reference] at valid enough
      obtain ⟨p,member,w',t',step,same,agree⟩ :=
        transfer (canonical.invariant good before) valid
      rw [← canonical.same good before] at member
      have chosen : (w',t') ∈ (listedAt env language fuel present (canon term) reading.rules).filter
          (fun entry => l.admits entry.1) := by
        apply List.mem_filter.mpr
        refine ⟨?_,(same l (StepLabel.admissible_of_admittedBy eligible)).symm.trans
          (StepLabel.admits_of_base own admits)⟩
        rw [reference]
        exact mem_listedAt.mpr ⟨p,member,ScopedSearch.steps_complete env language
          (enoughAt_iff.mp enough p member) step⟩
      have typed := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ chosen)).2
      exact ⟨_,List.mem_map_of_mem chosen,ObjectEquivalent.equivalence.trans (agree typed) after⟩
    · contradiction
  · contradiction

def successors (fuel : ℕ) (canonical : Canonical env language canon domain reading)
    (reference : reading.rules = .reference)
    (transfer : Transfers env language reading canon domain present labels) :
    Successors env language reading where
  list l t := if l.admittedBy labels then
      canonicalList.listedOwn env language reading fuel canon domain present l t
    else none
  sound := by
    intro l t next listed
    split at listed
    · exact listedOwn_sound canonical listed
    · contradiction
  complete := by
    intro l t next listed
    split at listed
    · exact covered canonical reference transfer ‹_› listed
    · contradiction

def representative (canon : Pattern → Pattern) (domain : Pattern → Bool) (p : Pattern) :
    Pattern := if domain p then canon p else p

private theorem related (canonical : Canonical env language canon domain reading) (p : Pattern) :
    Indistinct env language reading p (representative canon domain p) := by
  unfold representative
  split
  · exact canonical.indistinct ‹_›
  · exact Or.inl rfl

/-- Different match witnesses, including different presentations of the
same bag, can lead to the same observation. Remove this duplication only
after selecting a label. Multiplicity inside a target is preserved. -/
def compact (canonical : Canonical env language canon domain reading)
    (steps : Successors env language reading) : Successors env language reading where
  list l t := (steps.list l t).map fun ts => (ts.map (representative canon domain)).dedup
  sound := by
    intro l t next listed
    obtain ⟨ts,found,rfl⟩ := Option.map_eq_some_iff.mp listed
    intro p member
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp member)
    exact (referenceStructure_saturated env language reading).stepTarget
      (related canonical x) (steps.sound found _ seen)
  complete := by
    intro l t next listed target step
    obtain ⟨ts,found,rfl⟩ := Option.map_eq_some_iff.mp listed
    obtain ⟨x,seen,same⟩ := steps.complete found target step
    exact ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem seen),ObjectEquivalent.equivalence.trans
      (ObjectEquivalent.equivalence.symm (related canonical x).objectEquivalent) same⟩

/-- Dispatch only fixed points to the next unfolding budget. -/
def unfoldOne (base recursive : Decider env language reading) : Decider env language reading where
  decide f t :=
    match f with
    | .mu b => recursive.decide (b.subst (NativeStructure.unfolding (.mu b))) t
    | .nu b => recursive.decide (b.subst (NativeStructure.unfolding (.nu b))) t
    | other => base.decide other t
  exact := by
    intro f t b settled
    split at settled
    · exact (NativeStructure.sat_mu_unfold ..).trans (recursive.exact settled)
    · exact (NativeStructure.sat_nu_unfold ..).trans (recursive.exact settled)
    · exact base.exact settled

/-- Plain Boolean connectives and modalities use their structural depth.
Each fixed-point unfolding, including the first, consumes one round. -/
def bounded (steps : Successors env language reading) (base : Decider env language reading) :
    ℕ → Decider env language reading
  | 0 => modalDecider steps base
  | n+1 => modalDecider steps (unfoldOne base (bounded steps base n))

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.LocalModalSearch
