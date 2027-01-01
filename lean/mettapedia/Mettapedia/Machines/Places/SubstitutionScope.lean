module

public import Mettapedia.Machines.Places.ShiftOrigin
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Where an open substitution can be shared

A stack is ordered newest frame first. A slot lookup may fail. Its
successful reply records the depth of the supplying frame, counted
from the outside, and its payload. The maximum depth among the slots
of an open term is the least prefix which retains all these replies.

This result concerns the explicit substitution of a fixed term.
Unresolved metavariables may read additional data. The stack is one
live chain, so a depth cannot identify a frame on another branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SubstitutionScope

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ReadOnlyQuery SupportShape

variable {V H : Type}

abbrev Frames (V : Type) := List (Nat → Option V)

def resolve : Frames V → Nat → Option (Nat × V)
  | [], _ => none
  | f :: fs, k => match f k with
    | none => resolve fs k
    | some v => some (fs.length + 1, v)

def level (fs : Frames V) (k : Nat) := ((resolve fs k).map Prod.fst).getD 0

def keep (fs : Frames V) (d : Nat) := fs.drop (fs.length - d)

def owner (fs : Frames V) : List Nat → Nat
  | [] => 0
  | k :: ks => max (level fs k) (owner fs ks)

theorem level_le (fs : Frames V) (k : Nat) : level fs k ≤ fs.length := by
  induction fs with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    cases h : f k with
    | none => simpa [level, resolve, h] using Nat.le.step ih
    | some v => simp [level, resolve, h]

theorem same_source (fs : Frames V) (k d : Nat) :
    resolve (keep fs d) k = resolve fs k ↔ level fs k ≤ d := by
  induction fs with
  | nil => simp [level, resolve, keep]
  | cons f fs ih =>
    by_cases large : fs.length + 1 ≤ d
    · have h := (level_le (f :: fs) k).trans large
      simp [keep, Nat.sub_eq_zero_of_le large, h]
    have skip : keep (f :: fs) d = keep fs d := by
      unfold keep
      rw [List.length_cons, show fs.length + 1 - d = (fs.length - d) + 1 by omega]
      rfl
    rw [skip]
    cases h : f k with
    | none => simpa only [level, resolve, h] using ih
    | some v =>
      have different : resolve (keep fs d) k ≠ some (fs.length + 1, v) := by
        intro hit
        have bound := level_le (keep fs d) k
        rw [level, hit] at bound
        change fs.length + 1 ≤ (keep fs d).length at bound
        rw [keep, List.length_drop] at bound
        omega
      simp [level, resolve, h, large, different]

theorem owner_le_iff (fs : Frames V) (keys : List Nat) (d : Nat) :
    owner fs keys ≤ d ↔ ∀ k ∈ keys, level fs k ≤ d := by
  induction keys with
  | nil => simp [owner]
  | cons k ks ih => simp [owner, max_le_iff, ih]

theorem least (fs : Frames V) (keys : List Nat) (d : Nat) :
    (∀ k ∈ keys, resolve (keep fs d) k = resolve fs k) ↔ owner fs keys ≤ d := by
  simp only [owner_le_iff, same_source]

theorem at_owner (fs : Frames V) (keys : List Nat) :
    ∀ k ∈ keys, resolve (keep fs (owner fs keys)) k = resolve fs k :=
  (least fs keys _).mpr le_rfl

/-- Nondestructive reduction to the underlying term operation. A value
is written in the context in which the binding was made. -/
structure Binding (H : Type) where
  entered : Nat
  value : Term H

def lookup (fs : Frames (Binding H)) (depth : Nat) (k : Nat) : Term H :=
  match resolve fs k with
  | none => .idx k
  | some (_, a) => Term.lift 0 (depth - a.entered) a.value

def applyAt (t : Term H) (fs : Frames (Binding H)) (depth : Nat) :=
  Term.substituteMany (lookup fs depth) t

/-- For actual images, even distinct providers can agree. -/
theorem reuse_iff (t : Term H) (left right : Frames (Binding H)) (d e : Nat) :
    applyAt t left d = applyAt t right e ↔
      ∀ k ∈ support t, lookup left d k = lookup right e k := by
  rw [applyAt, applyAt, image_iff rfl]
  exact List.map_inj_left

theorem reuse (t : Term H) (fs : Frames (Binding H)) (depth : Nat) :
    applyAt t (keep fs (owner fs (support t))) depth = applyAt t fs depth := by
  apply (reuse_iff ..).mpr
  intro k used
  simp only [lookup, at_owner fs _ k used]

/-- At fixed input every slot in the support must be observed by any
algorithm for simultaneous substitution over arbitrary image arrays.
This is a lower bound on array reads, not on walks up a frame chain. -/
theorem must_inspect (t : Term H) (program : Program Nat (Term H) (Term H))
    (right : ∀ σ, (run σ program).answer = Term.substituteMany σ t)
    (store : Nat → Term H) (k : Nat) (used : k ∈ support t) :
    k ∈ (run store program).reads.map Prod.fst := by
  let : Nontrivial (Term H) := ⟨.idx 0, .idx 1, by nofun⟩
  have full : ExactSupport (fun σ => Term.substituteMany σ t) (support t) := by
    intro σ τ
    rw [image_iff rfl]
    exact List.map_inj_left
  exact full.required program right store k used

/-- A later lift of a value can refer to the unshifted argument, even
beneath additional binders inside the first gap. -/
theorem under_binders (a : Binding H) (depth inside extra : Nat)
    (gap : inside ≤ depth - a.entered) :
    Term.lift inside extra (Term.lift 0 (depth - a.entered) a.value) =
      Term.lift 0 (depth - a.entered + extra) a.value :=
  ShiftOrigin.combine _ _ _ _ _ (Nat.zero_le _) (by simpa)

namespace Controls

def first : Nat → Option (Binding Nat)
  | 0 => some ⟨0, .idx 1⟩
  | _ => none

def other : Nat → Option (Binding Nat)
  | 1 => some ⟨0, .idx 2⟩
  | _ => none

def rebound : Nat → Option (Binding Nat)
  | 0 => some ⟨0, .idx 2⟩
  | _ => none

theorem irrelevant_frame :
    owner [other, first] [0] = 1 ∧
    applyAt (.idx 0) [other, first] 1 = applyAt (.idx 0) [first] 1 := by
  refine ⟨rfl, ?_⟩
  simp only [applyAt, Term.substituteMany_idx]
  rfl

theorem shadow :
    owner [rebound, first] [0] = 2 ∧
    applyAt (.idx 0) [rebound, first] 0 ≠ applyAt (.idx 0) [first] 0 := by
  refine ⟨rfl, ?_⟩
  simp only [applyAt, Term.substituteMany_idx]
  change (Term.idx 2 : Term Nat) ≠ .idx 1
  nofun

theorem unbound_then_bound :
    applyAt (.idx 1) [first] 0 ≠ applyAt (.idx 1) [other, first] 0 := by
  simp only [applyAt, Term.substituteMany_idx]
  change (Term.idx 1 : Term Nat) ≠ .idx 2
  nofun

theorem siblings :
    owner [rebound] [0] = owner [first] [0] ∧
    applyAt (.idx 0) [rebound] 0 ≠ applyAt (.idx 0) [first] 0 := by
  refine ⟨rfl, ?_⟩
  simp only [applyAt, Term.substituteMany_idx]
  change (Term.idx 2 : Term Nat) ≠ .idx 1
  nofun

theorem different_depth :
    applyAt (.idx 0) [first] 0 ≠ applyAt (.idx 0) [first] 1 := by
  simp only [applyAt, Term.substituteMany_idx]
  change (Term.idx 1 : Term Nat) ≠ .idx 2
  nofun

theorem outside_gap :
    Term.lift 2 1 (Term.lift 0 1 (.idx 0 : Term Nat)) ≠ Term.lift 0 2 (.idx 0) := by
  simp [ShiftOrigin.shift_idx, ShiftOrigin.rise]

end Controls

end Mettapedia.Machines.Places.SubstitutionScope
