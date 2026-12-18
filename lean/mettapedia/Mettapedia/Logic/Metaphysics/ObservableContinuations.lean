module

public import Mettapedia.Logic.Metaphysics.ObservableAnswers
public import Mettapedia.Logic.TheoryModel.LiveSupports
public import Mettapedia.Coalgebra.StreamFinality

/-!
# What finite observations can reconstruct

All finite observations recover a behaviour. A single uniform depth
recovers that behaviour exactly when there are only finitely many
different behaviours. A fixed terminating dialogue cannot in general
do the job of an indefinitely extendible search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.Reconstruction

open Mettapedia.Coalgebra.StreamFinality
open Mettapedia.Logic.TheoryModel.LiveSupports

variable {X : Type*} (m : X → ℕ → Bool)

def Resolves (n : ℕ) := ∀ x y, depth n (m x) = depth n (m y) → m x = m y

theorem resolves_iff :
    (∃ n, Resolves m n) ↔ (Set.range m).Finite := by
  constructor
  · rintro ⟨n,h⟩
    refine Set.Finite.of_injOn (f := depth n) ?_ ?_ (Set.toFinite (Set.range (depth n)))
    · exact fun _ _ => Set.mem_range_self _
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
      exact h x y eq
  · intro fin
    let B := Set.range m
    have small : Finite B := fin.to_subtype
    have distinguish : ∀ p : B × B, ∃ i : ℕ, p.1.val i = p.2.val i → p.1.val = p.2.val := by
      intro p
      by_cases h : p.1.val = p.2.val
      · exact ⟨0,fun _ => h⟩
      · obtain ⟨i,ne⟩ := Function.ne_iff.mp h
        exact ⟨i,fun e => (ne e).elim⟩
    choose atBit detects using distinguish
    obtain ⟨n,le⟩ := (Set.finite_range atBit).bddAbove
    refine ⟨n+1, fun x y e => ?_⟩
    let pair : B × B := (⟨m x,x,rfl⟩,⟨m y,y,rfl⟩)
    exact detects pair (congrFun e ⟨atBit pair,Nat.lt_succ_of_le (le (Set.mem_range_self pair))⟩)

theorem identifies_iff :
    (∃ n, Function.Injective (depth n ∘ m)) ↔ Function.Injective m ∧ Finite X := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨fun _ _ e => h (congrArg (depth n) e), Finite.of_injective _ h⟩
  · rintro ⟨inj,small⟩
    obtain ⟨n,h⟩ := (resolves_iff m).mpr (Set.finite_range m)
    exact ⟨n,fun x y e => inj (h x y e)⟩

theorem limit_eq_iff (x y : X) :
    toShadowLimit (m x) = toShadowLimit (m y) ↔ m x = m y :=
  shadowLimitHomeomorph.injective.eq_iff

/-- Prefix completion commutes with the final behaviour map. The
calculation uses the successor of the actual generator, not the
representation of its internal state. -/
theorem next (C : Coalgebra Bool) (x : C.Carrier) :
    tail (ofShadowLimit (toShadowLimit (unfold C x))) = unfold C (C.next x) := by
  rw [ofShadowLimit_toShadowLimit, tail_unfold]

theorem replies_finite {Y : Type*} (d : DecisionTree Y) :
    (Set.range d.run).Finite := by
  induction d with
  | answer y => exact (Set.finite_singleton y).subset (by rintro _ ⟨_,rfl⟩; rfl)
  | query i l r left right =>
    apply (left.union right).subset
    rintro _ ⟨s,rfl⟩
    rw [DecisionTree.run]
    cases s i
    · exact .inl (Set.mem_range_self _)
    · exact .inr (Set.mem_range_self _)

/-- Even the designer's choice of a more informative report channel
cannot rescue a single finite dialogue. -/
theorem no_dialogue (report : ℕ → ℕ → Bool) (d : DecisionTree ℕ) :
    ∃ n, d.run (report n) ∉ Translators.live n := by
  obtain ⟨n,h⟩ := Translators.no_finite_menu _ (replies_finite d)
  exact ⟨n,h _ (Set.mem_range_self _)⟩

/-- The diagonal enumerator calls one current availability test per
round. It may return nothing at a finite cutoff. -/
def discover (available : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if available fuel then some fuel else discover available fuel

theorem discover_exact (available : ℕ → Bool) (fuel : ℕ) :
    (discover available fuel).isSome = true ↔ ∃ k < fuel, available k = true := by
  induction fuel with
  | zero => simp [discover]
  | succ n ih =>
    rw [discover]
    split
    · rename_i h
      exact iff_of_true rfl ⟨n, Nat.lt_succ_self _, h⟩
    · rename_i h
      rw [ih]
      exact ⟨fun ⟨k,le,h⟩ => ⟨k,Nat.lt_succ_of_lt le,h⟩, fun ⟨k,le,yes⟩ =>
        ⟨k, lt_of_le_of_ne (Nat.le_of_lt_succ le) (by rintro rfl; contradiction), yes⟩⟩

theorem discover_valid {a : ℕ → Bool} {fuel k : ℕ}
    (found : discover a fuel = some k) : k < fuel ∧ a k = true := by
  induction fuel with
  | zero => contradiction
  | succ n ih =>
    rw [discover] at found
    split at found
    · rename_i h
      cases found
      exact ⟨Nat.lt_succ_self _,h⟩
    · exact ⟨Nat.lt_succ_of_lt (ih found).1, (ih found).2⟩

theorem discovery_boundary (n : ℕ) :
    let a := fun k => decide (n ≤ k)
    discover a n = none ∧ discover a (n+1) = some n := by
  intro a
  constructor
  · cases e : discover a n with
    | none => rfl
    | some k =>
      obtain ⟨lt,ok⟩ := discover_valid e
      exact ((not_le_of_gt lt) (of_decide_eq_true ok)).elim
  · simp [discover, a]

section Selection

variable {P D : Type} [Nonempty D] [TopologicalSpace X] [CompactSpace X]
  (stock : X → Set P) (uses : D → Finset P)

/-- Under a continuous report and open token availability, selecting
a derivation from reports needs exactly one common proof per report fibre.
The set of authorised proofs itself need not be constant on the fibre. -/
theorem policy_iff (hm : Continuous m) (op : ∀ p : P, IsOpen {x | p ∈ stock x}) :
    (∃ d : DecisionTree D, ∀ x, (uses (d.run (m x)) : Set P) ⊆ stock x) ↔
      ∀ x, ∃ d : D, (uses d : Set P) ⊆ core (stock '' {y | m y = m x}) := by
  have opened (d : D) : IsOpen {x | (uses d : Set P) ⊆ stock x} := by
    have e : {x | (uses d : Set P) ⊆ stock x} =
        ⋂ p ∈ (uses d : Set P), {x | p ∈ stock x} := by
      ext x
      exact ⟨fun h => Set.mem_iInter₂.mpr fun _ hp => h hp,
        fun h _ hp => Set.mem_iInter₂.mp h _ hp⟩
    rw [e]
    exact isOpen_biInter_finset fun p _ => op p
  rw [Reports.selection_iff hm (fun x d => (uses d : Set P) ⊆ stock x)]
  apply forall_congr'
  intro x
  apply exists_congr
  intro d
  rw [IsOpen.interior_eq (opened d)]
  constructor
  · intro h p hp _ hw
    obtain ⟨y,e,rfl⟩ := hw
    exact h y e hp
  · exact fun h y e _ hp => h hp _ ⟨y,e,rfl⟩

end Selection
end Mettapedia.Logic.Metaphysics.Ultrainfinite.Reconstruction
