module

public import Mathlib.Data.List.Basic

/-!
# Reading a maximal prefix with private output

On a closed list and with a fixed test, a greedy rule with a cut consumes
precisely the initial run of accepted elements. The rule has a fresh
destination. A fixed destination can itself stop generation.

The bounded scanner accumulates in reverse order. A refusal exposes no
partial result, so the caller can use the general relation on the original
arguments. The first rejected element remains part of the unconsumed input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MaximalPrefix

variable {α : Type*}

inductive Reads (accept : α → Bool) : List α → List α → List α → Prop
  | endOfInput : Reads accept [] [] []
  | stop {x xs} : accept x = false → Reads accept (x :: xs) [] (x :: xs)
  | step {x xs ys zs} : accept x = true → Reads accept xs ys zs →
      Reads accept (x :: xs) (x :: ys) zs

theorem read_exists (accept : α → Bool) (xs : List α) :
    Reads accept xs (xs.takeWhile accept) (xs.dropWhile accept) := by
  induction xs with
  | nil => exact .endOfInput
  | cons x xs ih =>
    cases h : accept x with
    | false => simpa [List.takeWhile, List.dropWhile, h] using Reads.stop (xs := xs) h
    | true => simpa [List.takeWhile, List.dropWhile, h] using Reads.step h ih

theorem read_exact {accept : α → Bool} {xs ys zs : List α} (evidence : Reads accept xs ys zs) :
    ys = xs.takeWhile accept ∧ zs = xs.dropWhile accept := by
  induction evidence with
  | endOfInput => simp
  | stop h => simp [List.takeWhile, List.dropWhile, h]
  | step h _ ih => simp [List.takeWhile, List.dropWhile, h, ih]

theorem recombine {accept : α → Bool} {xs ys zs : List α} (evidence : Reads accept xs ys zs) :
    ys ++ zs = xs := by
  induction evidence with
  | endOfInput => rfl
  | stop _ => rfl
  | step _ _ ih => simp [ih]

/-- At the capacity boundary a separator can still terminate the scan. -/
def scan (accept : α → Bool) (left : Nat) (rev : List α) :
    List α → Option (List α × List α)
  | [] => some (rev.reverse, [])
  | x :: xs =>
    if accept x then
      match left with
      | 0 => none
      | n + 1 => scan accept n (x :: rev) xs
    else some (rev.reverse, x :: xs)

theorem scan_exact (accept : α → Bool) (left : Nat) (rev xs : List α) :
    scan accept left rev xs =
      if (xs.takeWhile accept).length ≤ left then
        some (rev.reverse ++ xs.takeWhile accept, xs.dropWhile accept)
      else none := by
  induction xs generalizing left rev with
  | nil => simp [scan]
  | cons x xs ih =>
    cases h : accept x with
    | false => cases left <;> simp [scan, List.takeWhile, List.dropWhile, h]
    | true =>
      cases left with
      | zero => simp [scan, List.takeWhile, h]
      | succ n =>
        simp [scan, List.takeWhile, List.dropWhile, h, ih, List.append_assoc]

theorem handoff_iff (accept : α → Bool) (bound : Nat) (xs ys zs : List α) :
    scan accept bound [] xs = some (ys, zs) ↔
      Reads accept xs ys zs ∧ ys.length ≤ bound := by
  rw [scan_exact]
  constructor
  · intro delivered
    split at delivered
    · rename_i fits
      simp only [List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq] at delivered
      rw [← delivered.1, ← delivered.2]
      exact ⟨read_exists accept xs, fits⟩
    · contradiction
  · rintro ⟨evidence, fits⟩
    obtain ⟨first, last⟩ := read_exact evidence
    subst ys zs
    simp [fits]

theorem refusal_iff (accept : α → Bool) (bound : Nat) (xs : List α) :
    scan accept bound [] xs = none ↔ bound < (xs.takeWhile accept).length := by
  rw [scan_exact]
  split <;> simp_all

theorem beyond_boundary {accept : α → Bool} {bound : Nat} {xs ys zs : List α}
    (found : scan accept bound [] xs = some (ys, zs)) (larger : Nat) (enough : bound ≤ larger) :
    scan accept larger [] xs = some (ys, zs) := by
  obtain ⟨read, fits⟩ := (handoff_iff _ _ _ _ _).mp found
  exact (handoff_iff _ _ _ _ _).mpr ⟨read, Nat.le_trans fits enough⟩

/-- An extensional character set can replace a membership search. -/
theorem by_membership [DecidableEq α] (stops : List α) (contains : α → Bool)
    (correct : ∀ x, contains x = true ↔ x ∈ stops) (bound : Nat) (xs : List α) :
    scan (fun x => !contains x) bound [] xs =
      scan (fun x => !stops.contains x) bound [] xs := by
  have eq : contains = fun x => stops.contains x := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [correct])
  rw [eq]

theorem separator_at_limit :
    scan (fun n : Nat => n != 0) 2 [] [1, 2, 0, 3] = some ([1, 2], [0, 3]) ∧
    scan (fun n : Nat => n != 0) 1 [] [1, 2, 0, 3] = none := by decide

/-- A fixed output can end before the first separator. -/
def Filled (accept : α → Bool) (xs ys zs : List α) : Prop :=
  ys ++ zs = xs ∧ ∀ x ∈ ys, accept x = true

theorem fixed_output_changes_boundary :
    let digit := fun n : Nat => decide (n < 10)
    Filled digit [1, 2, 10] [1] [2, 10] ∧ ¬Reads digit [1, 2, 10] [1] [2, 10] := by
  refine ⟨by simp [Filled], ?_⟩
  intro h
  have impossible := (read_exact h).1
  simp [List.takeWhile] at impossible

end Mettapedia.Machines.MaximalPrefix
