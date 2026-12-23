module

public import Mettapedia.Data.PositiveTest
public import Mettapedia.GSLT.Dynamics.CoherentRecords

/-!
# Reading a factored positive question after withdrawals

Witness lists record every branch and every use, in order. With
the natural numbers as coefficients their evaluation counts the
surviving branches, not the number of different supports. The
positive test uses the same syntax for the weaker existence question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PositiveWitnesses

open Mettapedia.Data
open ConjunctiveRegionProvenance CoherentRecords SupportProfiles

variable {P A K : Type} [CommSemiring K]

def combinations (l r : List (List P)) : List (List P) :=
  l.flatMap fun a => r.map (a ++ ·)

def paths (v : A → P) : PositiveTest A → List (List P)
  | .none => []
  | .all => [[]]
  | .atom a => [[v a]]
  | .both p q => combinations (paths v p) (paths v q)
  | .either p q => paths v p ++ paths v q

def weigh (tag : A → K) : PositiveTest A → K
  | .none => 0
  | .all => 1
  | .atom a => tag a
  | .both p q => weigh tag p * weigh tag q
  | .either p q => weigh tag p + weigh tag q

theorem product (tag : P → K) (l r : List (List P)) :
    interpretation tag (combinations l r) = interpretation tag l * interpretation tag r := by
  induction l with
  | nil => simp [combinations,interpretation]
  | cons a l ih =>
    change interpretation tag ((r.map (a ++ ·)) ++ combinations l r) = _
    simp only [interpretation,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,List.prod_append,List.sum_map_mul_left,add_mul] at ih ⊢
    rw [ih]

theorem factored (v : A → P) (tag : P → K) (t : PositiveTest A) :
    weigh (tag ∘ v) t = interpretation tag (paths v t) := by
  induction t with
  | none | all | atom => simp [paths,interpretation,weigh]
  | both _ _ a b => rw [weigh,paths,product,a,b]
  | either _ _ a b =>
    rw [weigh,paths,a,b]
    simp [interpretation,List.sum_append]

theorem counts (v : A → P) [DecidableEq P] (r : Finset P) (t : PositiveTest A) :
    weigh (present r ∘ v) t = (retain List.toFinset r (paths v t)).length := by
  rw [factored,filtered_count]

theorem live (v : A → P) [DecidableEq P] (r : Finset P) (t : PositiveTest A) :
    0 < weigh (present r ∘ v) t ↔ t.Holds (fun a => v a ∉ r) := by
  induction t with
  | none | all => simp [weigh,PositiveTest.Holds]
  | atom a => by_cases m : v a ∈ r <;> simp [weigh,PositiveTest.Holds,present,m]
  | both _ _ a b => rw [weigh,PositiveTest.Holds,← a,← b]; simp [Nat.pos_iff_ne_zero,mul_eq_zero]
  | either _ _ a b => rw [weigh,PositiveTest.Holds,← a,← b]; omega

theorem all_counts [DecidableEq P] (v : A → P) (p q : PositiveTest A) :
    (∀ r, weigh (present r ∘ v) p = weigh (present r ∘ v) q) ↔
      multiplicity List.toFinset (paths v p) = multiplicity List.toFinset (paths v q) := by
  simp only [counts,counts_exact]

theorem all_live [DecidableEq P] (v : A → P) (p q : PositiveTest A) :
    (∀ r : Finset P, p.Holds (fun a => v a ∉ r) ↔ q.Holds (fun a => v a ∉ r)) ↔
      basis List.toFinset (paths v p) = basis List.toFinset (paths v q) := by
  simp only [← live,counts,boolean_exact]

/-- Finite deletion from a full stock suffices to realize every
truth table these two expressions can distinguish. -/
theorem finite_edits [DecidableEq P] (v : A → P) (p q : PositiveTest A) :
    (∀ r : Finset P, p.Holds (fun a => v a ∉ r) → q.Holds (fun a => v a ∉ r)) ↔
      PositiveTest.Entails v p q := by
  classical
  constructor
  · intro test w hit
    let bad := ((p.atoms ++ q.atoms).map v).toFinset.filter fun x => ¬ w x
    have read (a : A) (ha : a ∈ p.atoms ++ q.atoms) :
        v a ∉ bad ↔ (w ∘ v) a := by
      have seen := List.mem_map_of_mem (f := v) ha
      simp only [bad,Finset.mem_filter,List.mem_toFinset,seen,true_and,not_not,Function.comp_apply]
    have active := (p.congr (z := w ∘ v) fun a ha =>
      read a (List.mem_append_left _ ha)).mpr hit
    exact (q.congr (w := fun a => v a ∉ bad) fun a ha =>
      read a (List.mem_append_right _ ha)).mp (test bad active)
  · exact fun h r => h (fun x => x ∉ r)

theorem trials [DecidableEq P] (v : A → P) (p q : PositiveTest A) :
    PositiveTest.distinguish (fun a b => decide (v a = v b)) p q = none ↔
      ∀ r : Finset P, 0 < weigh (present r ∘ v) p → 0 < weigh (present r ∘ v) q := by
  simp only [live,finite_edits]
  exact PositiveTest.no_difference_iff (fun a b => by simp) p q

end Mettapedia.GSLT.Dynamics.PositiveWitnesses
