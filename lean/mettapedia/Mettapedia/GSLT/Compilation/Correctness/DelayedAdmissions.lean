module

public import Mettapedia.CategoryTheory.EffectiveComparison
public import Mettapedia.GSLT.Compilation.Correctness.ObservationControls
public import Mettapedia.GSLT.Core.PrefixTopology

/-!
# Negative observations of an unbounded rule listing

A single new declaration can enable a conditional step, even if it is
introduced after an arbitrarily large finite set of inspected stages.
The admission stream controls *when* the declarations become available.
It does not act as an oracle for the answer. The queried edge must be
derived by the scoped compiler in the filtered realization.

The result concerns observers of the listing alone. A proof about
every future interpretation can still certify a negative answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DelayedAdmissions

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits
open ScopedMaps.Forward (atStage system program data)
open ScopedObservations (outgoing_iff)
open ObservationControls.Change (X ask doneTerm)
open FilteredExecution.Examples (early_no_step late_step)
open PrefixTopology (answer)
open PrefixTopology.Controls (EventuallyTrue)

open Mettapedia.CategoryTheory.DelayedDiagram (level level_eq pulse schedule signal signal_iff)

abbrev diagram (x : ℕ → Bool) := schedule X.F x

def observed : Set (ℕ → Bool) :=
  {x | Reduction (system (diagram x))
    (atStage (diagram x) 0 ask) (atStage (diagram x) 0 doneTerm)}

theorem positive_iff (x : ℕ → Bool) : x ∈ observed ↔ ∃ k, x k = true := by
  let D := system (diagram x)
  change Reduction D (inject D 0 ask) (inject D 0 doneTerm) ↔ _
  refine (reduction_from_stage_iff D (site := 0) ask (inject D 0 doneTerm)).trans ?_
  constructor
  · rintro ⟨i,f,y,h,_⟩
    by_cases yes : ∃ k ∈ Finset.range i, x k = true
    · obtain ⟨k,_,positive⟩ := yes
      exact ⟨k,positive⟩
    · have impossible (j : ℕ) (zero : j = 0) (z : Mettapedia.OSLF.MeTTaIL.Syntax.Pattern) :
          ¬ (data (X.F.obj j)).stage.source.Step ask z := by
        subst j
        exact early_no_step
      exact (impossible (level x i) ((level_eq x i).trans (ite_eq_right yes)) y
        ((outgoing_iff (data (X.F.obj (level x i))) ask y).mp h)).elim
  · rintro ⟨k,positive⟩
    let route : (0 : ℕ) ⟶ k+1 := homOfLE (Nat.zero_le _)
    refine ⟨k+1,route,doneTerm,?_,(inject_along D route doneTerm).symm⟩
    apply (outgoing_iff (data (X.F.obj (level x (k+1)))) ask doneTerm).mpr
    rw [level_eq,ite_eq_left (show ∃ i ∈ Finset.range (k+1), x i = true from
      ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _),positive⟩)]
    exact late_step

theorem event : observed = EventuallyTrue := Set.ext positive_iff

theorem asymmetric : IsOpen observed ∧ ¬ IsOpen observedᶜ := by
  rw [event]
  exact ⟨PrefixTopology.Controls.eventual_open,PrefixTopology.Controls.always_false_closed_only.2⟩

theorem undecided (n : ℕ) :
    answer observed (fun _ => false) n = some .pending := by
  rw [event]
  exact PrefixTopology.Controls.all_false_pending n

/-- Two effective diagrams agree on every selected vertex and arrow
but differ on the same reduction between the initial endpoints. -/
theorem finite_comparison (S : Finset ℕ) :
    ∃ x y : ℕ → Bool,
      (∀ i ∈ S, (diagram x).F.obj i = (diagram y).F.obj i) ∧
      (∀ i ∈ S, ∀ j ∈ S, ∀ f : i ⟶ j, HEq ((diagram x).F.map f) ((diagram y).F.map f)) ∧
      x ∉ observed ∧ y ∈ observed := by
  have same := Mettapedia.CategoryTheory.DelayedDiagram.finite_comparison X.F S
  refine ⟨fun _ => false,pulse (S.sup id),same.1,same.2,?_,?_⟩
  · simp [positive_iff]
  · exact (positive_iff _).mpr ⟨S.sup id,by simp [pulse]⟩

/-- Each inspected stage is selected by a primitive recursive bit.
A single fixed question about the compiled union already has the full
difficulty of deciding whether a partial recursive program returns. -/
theorem effective_observation :
    REPred (fun c => signal c ∈ observed) ∧
    ¬ REPred (fun c => signal c ∉ observed) ∧
    ¬ ComputablePred (fun c => signal c ∈ observed) := by
  have law (c : Nat.Partrec.Code) : signal c ∈ observed ↔ (c.eval 0).Dom :=
    (positive_iff _).trans (signal_iff c)
  exact ⟨(ComputablePred.halting_problem_re 0).of_eq (fun c => (law c).symm),
    fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (fun c => not_congr (law c))),
    fun h => ComputablePred.halting_problem 0 (h.of_eq law)⟩

#print axioms effective_observation

#print axioms positive_iff
#print axioms asymmetric
#print axioms finite_comparison

end Mettapedia.GSLT.Compilation.Correctness.DelayedAdmissions
