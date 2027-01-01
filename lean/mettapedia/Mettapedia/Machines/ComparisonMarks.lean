module

public import Mathlib.Logic.Relation

/-!
# Meeting an earlier state on the other side of a comparison

A visit carries both its state and a name for one side of one comparison.
Even concurrent or nested searches can use the same array of marks.
A write can evict an unrelated entry, including one made by a suspended
caller. Only an exact match is evidence. A missed probe establishes
nothing about either positive or negative conversion.

The number zero disables publication and lookup. The numbering saturates
before either name of a comparison would be reused. Starting over requires
a new table and the end of the old comparisons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonMarks

open Relation

variable {V : Type} {step : V → V → Prop}

/-- Number the two sides together. A table with room for n distinct
comparisons needs names up to 2*n. -/
def label (capacity serial : Nat) (side : Bool) : Nat :=
  if serial < capacity then 2 * serial + 1 + side.toNat else 0

theorem limit (capacity serial : Nat) (side : Bool) :
    label capacity serial side ≤ 2 * capacity := by
  cases side <;> simp [label] <;> split <;> omega

theorem saturate (capacity serial : Nat) (side : Bool) :
    label capacity (min capacity serial) side = label capacity serial side := by
  unfold label
  split <;> split <;> omega

theorem same_label {capacity i j : Nat} {s t : Bool}
    (used : label capacity i s ≠ 0) :
    label capacity i s = label capacity j t ↔ i = j ∧ s = t := by
  refine ⟨?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  intro eq
  cases s <;> cases t <;> simp [label] at used eq ⊢ <;>
    rw [ite_eq_left used] at eq <;> split at eq <;> omega

/-- Each address stores at most one pair. Hash collisions are arbitrary. -/
abbrev Table (V : Type) := Nat → Option (Nat × V)
abbrev Address (V : Type) := Nat → V → Nat
abbrev Starts (V : Type) := Nat → Bool → V

structure Visit (V : Type) where
  serial : Nat
  side : Bool
  value : V

namespace Visit

def own (capacity : Nat) (v : Visit V) := label capacity v.serial v.side
def other (capacity : Nat) (v : Visit V) := label capacity v.serial (!v.side)

def reached (step : V → V → Prop) (source : Starts V) (v : Visit V) :=
  ReflTransGen step (source v.serial v.side) v.value

end Visit

variable {source : Starts V} {cap : Nat} {table : Table V} {v : Visit V}

def Tracks (step : V → V → Prop) (source : Starts V) (cap : Nat) (table : Table V) :=
  ∀ i mark x, table i = some (mark,x) →
    ∃ n side, label cap n side = mark ∧ ReflTransGen step (source n side) x

def put (slot : Address V) (cap : Nat) (t : Table V) (v : Visit V) : Table V :=
  let m := v.own cap
  if m = 0 then t else
  fun i => if slot m v.value = i then some (m,v.value) else t i

theorem initial (step : V → V → Prop) (source : Starts V) (cap : Nat) :
    Tracks step source cap (fun _ => none) := by
  simp [Tracks]

theorem place (ok : Tracks step source cap table) (moved : v.reached step source)
    (slot : Address V) : Tracks step source cap (put slot cap table v) := by
  simp only [put]
  split
  · exact ok
  · intro j m x read
    simp only at read
    split at read
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      exact ⟨v.serial, v.side, rfl, moved⟩
    · exact ok j m x read

theorem discard (ok : Tracks step source cap table) (keep : Nat → Bool) :
    Tracks step source cap (fun i => if keep i then table i else none) := by
  intro j mark x read
  simp only at read
  split at read
  · exact ok j mark x read
  · contradiction

def found [DecidableEq V] (slot : Address V) (cap : Nat) (t : Table V) (v : Visit V) : Bool :=
  let m := v.other cap
  decide (m ≠ 0 ∧ t (slot m v.value) = some (m,v.value))

theorem shared [DecidableEq V] {slot : Address V}
    (ok : Tracks step source cap table) (moved : v.reached step source)
    (hit : found slot cap table v = true) :
    Join (ReflTransGen step) (source v.serial false) (source v.serial true) := by
  obtain ⟨active,read⟩ := of_decide_eq_true hit
  obtain ⟨n,s,tag,prior⟩ := ok _ _ _ read
  obtain ⟨eq,side⟩ := (same_label active).mp tag.symm
  subst n s
  refine ⟨v.value, ?_⟩
  unfold Visit.reached at moved
  cases h : v.side
  · rw [h] at moved prior
    exact ⟨moved,prior⟩
  · rw [h] at moved prior
    exact ⟨prior,moved⟩

/-- Any equivalence preserved by each transition is preserved by a
successful probe. Determinism is unnecessary in this direction. -/
theorem valid [DecidableEq V] {slot : Address V} {rel : V → V → Prop}
    (equiv : Equivalence rel) (preserve : step ≤ rel)
    (ok : Tracks step source cap table) (moved : v.reached step source)
    (hit : found slot cap table v = true) :
    rel (source v.serial false) (source v.serial true) :=
  join_le_of_equivalence_of_le equiv (reflTransGen_le_of_equivalence_of_le equiv preserve)
    _ _ (shared ok moved hit)

/-- A different result can be concluded at distinct terminal states
when the reduction has the diamond property. -/
theorem ends {a b x y : V}
    (diamond : ∀ i j k, step i j → step i k → ∃ u, ReflGen step j u ∧ ReflTransGen step k u)
    (left : ReflTransGen step a x) (right : ReflTransGen step b y)
    (terminal : ∀ z, ¬step x z) (stopped : ∀ z, ¬step y z) :
    Join (ReflTransGen step) a b ↔ x = y := by
  constructor
  · intro agree
    have eq := equivalence_join_reflTransGen diamond
    have lx : Join (ReflTransGen step) x a := ⟨x,.refl,left⟩
    have ry : Join (ReflTransGen step) b y := ⟨y,right,.refl⟩
    obtain ⟨_,u,w⟩ := eq.trans lx (eq.trans agree ry)
    exact ((reflTransGen_iff_eq terminal).mp u).symm.trans ((reflTransGen_iff_eq stopped).mp w)
  · rintro rfl
    exact ⟨x,left,right⟩

end Mettapedia.Machines.ComparisonMarks
