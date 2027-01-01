module

public import Mettapedia.Machines.MatchReadMinimum

/-!
# Sharp thresholds for existence and multiplicity

The counts here are occurrences. Two equal answers in a single bucket
can settle that a singleton procedure must hand back control. A single
hit anywhere settles presence. Without enough occurrences every key
must have been read, even when the algorithm may choose keys adaptively.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

variable {K A : Type} [DecidableEq K] {s : K → List A} {keys seen : List K}

def revealed (s : K → List A) (seen keys : List K) : List A :=
  (keys.filter (· ∈ seen)).flatMap s

omit [DecidableEq K] in
theorem known_hits (xs : List A) (ps : List (Fit A)) :
    known (xs.map Fit.hit ++ ps) = xs ++ known ps ∧
    settled (xs.map Fit.hit ++ ps) = settled ps := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp only [List.map_cons, List.cons_append, known, settled, ih, and_self]

theorem recorded (s : K → List A) (seen keys : List K) :
    known (evidence s seen keys) = revealed s seen keys ∧
    (settled (evidence s seen keys) = true ↔ keys ⊆ seen) := by
  induction keys with
  | nil => simp [known, settled, evidence, revealed]
  | cons k ks ih =>
    unfold revealed at *
    by_cases ok : k ∈ seen
    · simp [evidence, ok, (known_hits _ _).1, (known_hits _ _).2, ih.1, ih.2, List.cons_subset]
    · simp [evidence, ok, known, settled, ih.1, List.cons_subset]

theorem known_count (distinct : keys.Nodup) (s : K → List A) (seen : List K) :
    (revealed s seen keys).length ≤ (keys.flatMap s).length := by
  rw [← (recorded _ _ _).1]
  exact ((realizable distinct).mpr ⟨s, fun _ _ => rfl, rfl⟩).length

theorem presence_reads [Nonempty A] (distinct : keys.Nodup) :
    Attainable s keys someHit seen ↔
      0 < (revealed s seen keys).length ∨ keys ⊆ seen := by
  rw [existence_iff distinct]
  obtain ⟨what, all⟩ := recorded s seen keys
  constructor
  · intro test
    rw [presence] at test
    split at test
    · next yes => rwa [Bool.or_eq_true_iff, hit_iff, what, all] at yes
    · contradiction
  · intro haveEnough
    have test : presence (evidence s seen keys) = some (someHit (known (evidence s seen keys))) := by
      rw [presence]
      apply ite_eq_left
      rwa [Bool.or_eq_true_iff, hit_iff, what, all]
    have filled := (realizable (s := s) (seen := seen) distinct).mpr ⟨s, fun _ _ => rfl, rfl⟩
    rw [presence_iff.mp test _ filled, test]

theorem multiplicity_reads [Nonempty A] (distinct : keys.Nodup) :
    Attainable s keys (summarize false) seen ↔
      2 ≤ (revealed s seen keys).length ∨ keys ⊆ seen := by
  rw [cardinality_iff distinct]
  obtain ⟨what, all⟩ := recorded s seen keys
  constructor
  · intro test
    rw [multiplicity] at test
    split at test
    · next yes => rwa [what, all] at yes
    · contradiction
  · intro haveEnough
    have test : multiplicity (evidence s seen keys) =
        some (summarize false (known (evidence s seen keys))) := by
      rw [multiplicity]
      apply ite_eq_left
      rwa [what, all]
    have filled := (realizable (s := s) (seen := seen) distinct).mpr ⟨s, fun _ _ => rfl, rfl⟩
    rw [multiplicity_iff.mp test _ filled, test]

theorem absence_requires_all [Nonempty A] (distinct : keys.Nodup)
    (miss : keys.flatMap s = []) : Attainable s keys someHit seen ↔ keys ⊆ seen := by
  have bound := known_count distinct s seen
  rw [miss, List.length_nil] at bound
  rw [presence_reads distinct, or_iff_right (by omega)]

theorem singleton_requires_all [Nonempty A] (distinct : keys.Nodup)
    (few : (keys.flatMap s).length ≤ 1) :
    Attainable s keys (summarize false) seen ↔ keys ⊆ seen := by
  have bound := (known_count distinct s seen).trans few
  rw [multiplicity_reads distinct, or_iff_right (by omega)]

end Mettapedia.Machines.PreparedQuery
