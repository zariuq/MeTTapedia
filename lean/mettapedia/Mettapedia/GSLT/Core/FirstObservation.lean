module

public import Mathlib.Data.Nat.Find

/-! # First certified reply within a window

Time zero is observable. The fuel counts additional transitions. A reply is
retained with the first time at which it was issued. The semantic contract
associated with a reply is supplied by the observer.
-/

@[expose] public section

namespace Mettapedia.GSLT.FirstObservation

variable {X Y : Type*}

def scan (next : Nat → X → X) (reply : X → Option Y) : Nat → Nat → X → Option (Nat × Y)
  | 0, start, x => (reply x).map (start,·)
  | fuel+1, start, x => match reply x with
    | some answer => some (start,answer)
    | none => scan next reply fuel (start+1) (next start x)

theorem scan_some_iff (next : Nat → X → X) (reply : X → Option Y) (orbit : Nat → X)
    (follows : ∀ n, next n (orbit n) = orbit (n+1)) (fuel start hit : Nat) (answer : Y) :
    scan next reply fuel start (orbit start) = some (hit,answer) ↔
      start ≤ hit ∧ hit ≤ start+fuel ∧ reply (orbit hit) = some answer ∧
        ∀ k, start ≤ k → k < hit → reply (orbit k) = none := by
  induction fuel generalizing start with
  | zero =>
    constructor
    · intro event
      cases initial : reply (orbit start) with
      | none => simp [scan,initial] at event
      | some a =>
        simp only [scan,initial, Option.map_some, Option.some.injEq, Prod.mk.injEq] at event
        obtain ⟨rfl,rfl⟩ := event
        exact ⟨le_rfl, by omega, initial, by omega⟩
    · rintro ⟨lo, hi, val, _⟩
      have eq : start = hit := by omega
      simp [scan, eq, val]
  | succ n ih =>
    cases initial : reply (orbit start) with
    | some a =>
      simp only [scan, initial, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨le_rfl, by omega, initial, by omega⟩
      · rintro ⟨lo, _, val, noEarlier⟩
        have eq : start = hit := by
          by_contra ne
          have none := noEarlier start le_rfl (by omega)
          simp [initial] at none
        subst hit
        exact ⟨rfl, Option.some.inj (initial.symm.trans val)⟩
    | none =>
      simp only [scan, initial, follows, ih]
      constructor
      · rintro ⟨lo, hi, val, earlier⟩
        refine ⟨by omega, by omega, val, ?_⟩
        intro k fromStart before
        by_cases eq : k = start
        · simpa only [eq] using initial
        · exact earlier k (by omega) before
      · rintro ⟨lo, hi, val, earlier⟩
        have ne : start ≠ hit := by rintro rfl; simp [initial] at val
        exact ⟨by omega, by omega, val, fun k fromStart => earlier k (by omega)⟩

theorem scan_none_iff (next : Nat → X → X) (reply : X → Option Y) (orbit : Nat → X)
    (follows : ∀ n, next n (orbit n) = orbit (n+1)) (fuel start : Nat) :
    scan next reply fuel start (orbit start) = none ↔
      ∀ k, start ≤ k → k ≤ start+fuel → reply (orbit k) = none := by
  induction fuel generalizing start with
  | zero =>
    constructor
    · intro missing k lo hi
      have eq : k = start := by omega
      simpa [scan, eq] using missing
    · intro all
      simp [scan, all start le_rfl (by omega)]
  | succ n ih =>
    cases initial : reply (orbit start) with
    | some a =>
      simp only [scan,initial]
      constructor
      · intro impossible; cases impossible
      · intro all
        have none := all start le_rfl (by omega)
        simp [initial] at none
    | none =>
      simp only [scan, initial, follows, ih]
      constructor
      · intro after k lo hi
        by_cases eq : k = start
        · simpa only [eq] using initial
        · exact after k (by omega) (by omega)
      · exact fun all k lo hi => all k (by omega) (by omega)

theorem time_eq_some (result : Option (Nat × Unit)) (hit : Nat) :
    result.map Prod.fst = some hit ↔ result = some (hit,()) := by
  cases result with
  | none => simp
  | some pair => obtain ⟨time,⟨⟩⟩ := pair; simp

end Mettapedia.GSLT.FirstObservation
