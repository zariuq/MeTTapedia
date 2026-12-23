module

public import Mettapedia.Logic.ModalMuCalculusDiagnosis
public import Mettapedia.SetTheory.Hyperuniverse.PairedObservations

/-!
# Observation depth versus diagnosis delay

A monitor may print an entire element of the compact hyperuniverse at each
tick. On finitely branching systems, distinguishing all infinite runs does
not require unboundedly detailed logging. Some fixed depth and some fixed
number of records suffice together. No assumption of effective presentation
of the monitor or computability of this bound is made.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.CompactTraceDiagnosis

open Mettapedia.Logic.ModalMuCalculus.Diagnosis
open Mettapedia.SetTheory.Hyperuniverse

variable {S T : Type}

/-- Refine only the view, not the available moves. -/
def view (d : ℕ) (M : Monitor S N) : Monitor S (Stage d) :=
  ⟨M.step, proj d ∘ M.report⟩

variable (L : Monitor S N) (R : Monitor T N)

/-- Compatibility at a tick is the diagonal test on the two coordinates
of the stored pair, using exactly two more membership levels. -/
theorem stored_compatibility (p : S × T) (d : ℕ) :
    (view d L).report p.1 = (view d R).report p.2 ↔
      proj (d+2) (PairedObservations.pack (L.report p.1, R.report p.2)) =
        proj (d+2) (PairedObservations.pack (L.report p.1, L.report p.1)) := by
  rw [PairedObservations.proj_pack]
  simp [view,eq_comm]

theorem forget_word {A B : Type} (l : Monitor S A) (r : Monitor T A)
    (f : A → B) (p : S × T) (n : ℕ) (h : CommonWord l r p n) :
    CommonWord ⟨l.step, f ∘ l.report⟩ ⟨r.step, f ∘ r.report⟩ p n := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    match n with
    | 0 => exact word_zero _ _ _
    | 1 => exact (word_one _ _ p).mpr (congrArg f ((word_one l r p).mp h))
    | k+2 =>
      obtain ⟨e,q,m,w⟩ := (word_step l r p k).mp h
      exact (word_step _ _ _ _).mpr ⟨congrArg f e,q,m,ih _ (by omega) q w⟩

/-- A more detailed log that was ambiguous gives an ambiguous log
at every coarser depth, for the same pair of starting states. -/
theorem coarsen (p : S × T) {d e : ℕ} (le : d ≤ e) (n : ℕ)
    (w : CommonWord (view e L) (view e R) p n) :
    CommonWord (view d L) (view d R) p n := by
  induction le with
  | refl => exact w
  | @step i _ ih =>
    have prev {X : Type} (M : Monitor X N) :
        bond i ∘ (view (i+1) M).report = (view i M).report :=
      funext fun x => (M.report x).compat i
    apply ih
    have h := forget_word _ _ (bond i) p n w
    rw [prev L, prev R] at h
    exact h

/-- All depths agree on this pair. No common choice of future runs
is assumed in the premise. -/
theorem all_depths (branch : ∀ p, {q | Move L R p q}.Finite)
    (p : S × T) (n : ℕ) :
    (∀ d, CommonWord (view d L) (view d R) p n) ↔ CommonWord L R p n := by
  classical
  refine ⟨?_, fun w d => forget_word L R (proj d) p n w⟩
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro h
    match n with
    | 0 => exact word_zero _ _ _
    | 1 => exact (word_one L R p).mpr (N.ext (funext fun d =>
        (word_one (view d L) (view d R) p).mp (h d)))
    | k+2 =>
      have level (d : ℕ) := (word_step _ _ _ k).mp (h d)
      apply (word_step L R p k).mpr
      refine ⟨N.ext (funext fun d => (level d).1), ?_⟩
      by_contra no
      have fail (q : {q | Move L R p q}) :
          ∃ d, ¬ CommonWord (view d L) (view d R) q.val (k+1) := by
        by_contra! hq
        exact no ⟨_,q.property,ih _ (by omega) _ hq⟩
      let := (branch p).fintype
      let depth := Finset.univ.sup (fun q => (fail q).choose)
      obtain ⟨q,m,w⟩ := (level depth).2
      let child : {q | Move L R p q} := ⟨q,m⟩
      have le : (fail child).choose ≤ depth :=
        Finset.le_sup (f := fun q => (fail q).choose) (Finset.mem_univ child)
      exact (fail child).choose_spec (coarsen L R q le _ w)

/-- A fixed finite experiment separates every pair of runs precisely
when there is no identical infinite log. Time and resolution can be
chosen independently. -/
theorem finite_experiment (branch : ∀ p, {q | Move L R p q}.Finite) (p : S × T) :
    ¬ CommonRun L R p (fun _ _ => true) ↔
      ∃ d n, ¬ CommonWord (view d L) (view d R) p n := by
  rw [← arbitrary_prefixes L R p branch]
  constructor
  · intro no
    by_contra! h
    exact no fun n => (all_depths L R branch p n).mp (fun d => h d n)
  · rintro ⟨d,n,h⟩ all
    exact h ((all_depths L R branch p n).mpr (all n) d)

/-- Increasing both budgets together is complete for finding a finite
experiment. A failed search up to a bound does not certify ambiguity. -/
theorem diagonal (branch : ∀ p, {q | Move L R p q}.Finite) (p : S × T) :
    ¬ CommonRun L R p (fun _ _ => true) ↔
      ∃ k, ¬ CommonWord (view k L) (view k R) p k := by
  rw [finite_experiment L R branch p]
  constructor
  · rintro ⟨d,n,h⟩
    refine ⟨max d n, fun w => ?_⟩
    exact h (coarsen L R p (le_max_left _ _) _ (take_word _ _ p (le_max_right _ _) w))
  · rintro ⟨k,h⟩
    exact ⟨k,k,h⟩

/-- A fixed empty report versus a fixed self-loop report; the control
state can change at every tick without affecting either reading. -/
def toggle (x : N) : Monitor Bool N :=
  ⟨fun p q => decide (q = !p), fun _ => x⟩

theorem toggle_separated :
    ∃ d n, ¬ CommonWord (view d (toggle emptySet)) (view d (toggle quine))
      (false,true) n := by
  apply (finite_experiment _ _ (fun _ => Set.toFinite _) _).mp
  rintro ⟨_,_,_,_,_,_,same,_⟩
  exact emptySet_ne_quine (same 0)

theorem toggle_ambiguous (x : N) (d n : ℕ) :
    CommonWord (view d (toggle x)) (view d (toggle x)) (false,true) n := by
  let path : ℕ → Bool := Nat.rec false fun _ p => !p
  apply run_has_words _ _ _ (visit := fun _ _ => true) _ n
  exact ⟨path,fun k => !(path k),rfl,rfl,fun _ => by simp [view,toggle,path],
    fun _ => by simp [view,toggle,path],fun _ => rfl,fun k => ⟨k,le_rfl,rfl⟩⟩

end Mettapedia.Logic.CompactTraceDiagnosis
