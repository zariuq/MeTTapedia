module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FilterMap
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FirstWitness

/-!
# Guessing and proving a replacement filter

Probe the predicate on the natural numbers in order. A first hit after
at least one miss fixes the only possible strict bound after an additive
map. The same prefix can come from predicates that have no such bound.
A partial model that determines the prefix can still leave the rewrite
undecided. A callback can have several alternatives and an ordered trace.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Retune

open Mettapedia.Languages.MeTTa.Relay
open GroundedCases FilterMap FirstWitness

variable {E : Type} {p : ℕ → Bool} {k depth : ℕ}

/-- An initial segment of the unbounded search. -/
theorem scan_iff (p : ℕ → Bool) (start depth i : ℕ) :
    answer p start (List.range' start depth) = some i ↔
      start ≤ i ∧ i < start + depth ∧ p i = true ∧
        ∀ x, start ≤ x → x < i → p x = false := by
  induction depth generalizing start with
  | zero => simp [List.range', answer]; omega
  | succ depth ih =>
    cases seen : p start with
    | true =>
      simp only [List.range', answer, seen, ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, seen, fun x a b => by omega⟩
      · rintro ⟨lo, _, _, no⟩
        by_contra diff
        have bad := no start le_rfl (by omega)
        simp [seen] at bad
    | false =>
      simp only [List.range', answer, seen, Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨lo, hi, yes, no⟩
        refine ⟨by omega, by omega, yes, ?_⟩
        intro x a b
        by_cases e : x = start
        · exact e.symm ▸ seen
        · exact no _ (by omega) b
      · rintro ⟨lo, hi, yes, no⟩
        have diff : start ≠ i := by rintro rfl; simp [seen] at yes
        exact ⟨by omega, by omega, yes, fun x a b => no x (by omega) b⟩

/-- Two adjacent probes pin the bound. The remaining, possibly
infinite, condition is that the predicate really is this cut. -/
theorem criterion (hit : answer p 0 (List.range' 0 depth) = some (k+1))
    (g : Callback ℕ ℕ E) (amount target : ℕ)
    (total : ∀ x, ∃ b, b ∈ g x)
    (add : ∀ x b, b ∈ g x → b.1 = x + amount) :
    (∀ xs, after g (cut false target) xs = before g p xs) ↔
      p = cut false k ∧ target = k + amount ∧ ∀ x, x ≤ k → g x = [(x + amount, [])] := by
  obtain ⟨_, _, accepts, misses⟩ := (scan_iff p 0 depth _).mp hit
  constructor
  · intro every
    have same := ((ordered g p _).mp every).1
    have point (x : ℕ) : cut false target (x + amount) = p x := by
      obtain ⟨b, hb⟩ := total x
      rw [← add x b hb]
      exact same x b hb
    have prev := (point k).trans (misses k (Nat.zero_le k) (by omega))
    have next := (point (k+1)).trans accepts
    simp [cut_spec] at prev next
    have fixed : target = k + amount := by omega
    have form : p = cut false k := by
      funext x
      rw [← point, fixed, cut_spec, cut_spec]
      simp
    rw [form] at every
    exact ⟨form, (move_cut g k amount target total add).mp every⟩
  · rintro ⟨rfl, fixed, silent⟩
    exact (move_cut g k amount target total add).mpr ⟨fixed, silent⟩

open Handler AllResults RetainedAnswers in
/-- The measured prefix can be forced by correlations in a set of
worlds. A license to change the program requires the full threshold law
in every remaining world. Decided also excludes an empty model class. -/
theorem under_revision (law : Set (World ℕ)) (known : Reading ℕ)
    (hit : answer p 0 (List.range' 0 depth) = some (k+1))
    (fixed : Decided law known (scan 0 (List.range' 0 depth)) (some (k+1)))
    (g : Callback ℕ ℕ E) (amount target : ℕ)
    (total : ∀ x, ∃ b, b ∈ g x)
    (add : ∀ x b, b ∈ g x → b.1 = x + amount) :
    (∀ w ∈ law, Extends known w → ∀ xs, after g (cut false target) xs = before g w xs) ↔
      (∀ w ∈ law, Extends known w → w = cut false k) ∧
        target = k + amount ∧ ∀ x, x ≤ k → g x = [(x + amount, [])] := by
  rw [← hit, forced_iff] at fixed
  obtain ⟨⟨w, hw, agrees⟩, seen⟩ := fixed
  have found (v : World ℕ) (hv : v ∈ law) (ok : Extends known v) :
      answer v 0 (List.range' 0 depth) = some (k+1) :=
    ((exact_reads p v _ 0).mpr (seen v hv ok)).trans hit
  constructor
  · intro every
    refine ⟨fun v hv ok => ((criterion (found v hv ok) g _ _ total add).mp (every v hv ok)).1, ?_⟩
    exact ((criterion (found w hw agrees) g _ _ total add).mp (every w hw agrees)).2
  · rintro ⟨form, rest⟩ v hv ok
    exact (criterion (found v hv ok) g _ _ total add).mpr ⟨form v hv ok, rest⟩

/-- For every probe length, one predicate stops accepting just beyond
that prefix. The two searches log precisely the same first success. -/
theorem finite_trap (k limit : ℕ) :
    ∃ other, (∀ x ≤ limit, other x = cut false k x) ∧
      answer other 0 (List.range' 0 (k+2)) = some (k+1) ∧
      ¬ ∃ m, ∀ xs : List ℕ,
          (xs.map Nat.succ).filter (cut false m) = (xs.filter other).map Nat.succ := by
  let last := limit + k + 1
  let other := fun x => decide (k < x ∧ x ≤ last)
  refine ⟨other, ?_, ?_, ?_⟩
  · intro x le
    have hi : x ≤ last := by unfold last; omega
    simp [other, hi, cut_spec]
  · rw [scan_iff]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp [other, last]
    · intro x _ lt
      simp [other, show ¬k < x by omega]
  · rintro ⟨m, all⟩
    have wrong := (pure_map other (cut false m) Nat.succ).mp all (last + m + 1)
    simp [other, cut_spec, show ¬last + m + 1 ≤ last by omega,
      show m < (last + m + 1).succ by omega] at wrong

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Retune
