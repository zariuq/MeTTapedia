module

public import Mettapedia.Machines.Places.SupportShape

/-!
# When a returned value can be used without another binding walk

An image can expose variables absent from the source. The relevant
support for another walk is that of the returned image. A position
in this support is free relative to all the binding fields traversed
on the way to it. A reference local to a binder is never a store read.

There are two distinct questions. Reusing an image of the source
requires the actual images of the free positions. Recognizing an
already resolved image only requires knowing which positions would
change under substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ResolvedValues

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open SupportShape

variable {H : Type}

abbrev Store (H : Type) := Nat → Term H

def Fixed (σ : Store H) (v : Term H) : Prop := Term.substituteMany σ v = v

theorem same_image (σ τ : Store H) (v : Term H) :
    Term.substituteMany σ v = Term.substituteMany τ v ↔
      ∀ i ∈ support v, σ i = τ i := by
  rw [image_iff (s := v) (t := v) rfl]
  exact List.map_inj_left

theorem fixed_iff (σ : Store H) (v : Term H) :
    Fixed σ v ↔ ∀ i ∈ support v, σ i = .idx i := by
  simpa only [Term.substituteMany_ids, Fixed] using same_image σ Term.idx v

theorem write_iff (σ : Store H) (v : Term H) (x : Nat) (w : Term H) :
    Term.substituteMany (Function.update σ x w) v = Term.substituteMany σ v ↔
      x ∉ support v ∨ w = σ x := by
  rw [same_image]
  constructor
  · intro h
    by_cases mem : x ∈ support v
    · exact .inr (by simpa using h x mem)
    · exact .inl mem
  · rintro (fresh|rfl) i mem
    · exact Function.update_of_ne (show i ≠ x from fun eq => fresh (eq ▸ mem)) _ _
    · simp

theorem Fixed.write {σ : Store H} {v : Term H} (done : Fixed σ v) (x : Nat) (w : Term H) :
    Fixed (Function.update σ x w) v ↔ x ∉ support v ∨ w = .idx x := by
  have same := write_iff σ v x w
  rw [show Term.substituteMany σ v = v from done] at same
  rw [Fixed, same]
  by_cases mem : x ∈ support v
  · rw [(fixed_iff σ v).mp done x mem]
  · simp [mem]

/-- A fixed value remains unchanged through any number of further
simultaneous expansions. No assumption on unreachable cycles is needed. -/
def expand (σ : Store H) : Nat → Term H → Term H
  | 0, t => t
  | n+1, t => Term.substituteMany σ (expand σ n t)

theorem Fixed.more {σ : Store H} {t : Term H} {n : Nat}
    (h : Fixed σ (expand σ n t)) (k : Nat) :
    expand σ (n+k) t = expand σ n t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, expand, ih]; exact h

theorem Fixed.all {σ : Store H} {v : Term H} (h : Fixed σ v) (k : Nat) :
    expand σ k v = v := by
  simpa [expand] using Fixed.more (n := 0) (t := v) (σ := σ) h k

/-- The version of a context that a branch can see. The live set
includes free but allocated cells. -/
structure View (H : Type) where
  live : Nat → Prop
  store : Store H

def Visible (s : View H) (v : Term H) := ∀ i ∈ support v, s.live i

def SameFree (s t : View H) :=
  ∀ i, s.live i → t.live i → (s.store i = .idx i ↔ t.store i = .idx i)

theorem visible_idx {s : View H} {i : Nat} (live : s.live i) : Visible s (.idx i) := by
  intro j hj
  rw [mem_support] at hj
  have eq : i = j := by simpa using hj
  exact eq ▸ live

/-- The largest symmetric relation that can identify two views for a
table of positive fixedness decisions. Every differing coordinate is
detectable by a single variable. -/
theorem reuse_iff (s t : View H) :
    (∀ v, Visible s v → Visible t v → (Fixed s.store v ↔ Fixed t.store v)) ↔
      SameFree s t := by
  constructor
  · intro all i left right
    simpa only [Fixed, Term.substituteMany_idx] using
      all (.idx i) (visible_idx left) (visible_idx right)
  · intro common v left right
    rw [fixed_iff, fixed_iff]
    exact ⟨fun h i mem => (common i (left i mem) (right i mem)).mp (h i mem),
      fun h i mem => (common i (left i mem) (right i mem)).mpr (h i mem)⟩

/-- A table that also promises the result of substituting into the
original expression needs actual image agreement. -/
theorem original_iff (s t : View H) :
    (∀ v, Visible s v → Visible t v →
      Term.substituteMany s.store v = Term.substituteMany t.store v) ↔
      ∀ i, s.live i → t.live i → s.store i = t.store i := by
  constructor
  · intro all i left right
    simpa only [Term.substituteMany_idx] using all (.idx i) (visible_idx left) (visible_idx right)
  · intro cells v left right
    exact (same_image ..).mpr fun i mem => cells i (left i mem) (right i mem)

end Mettapedia.Machines.Places.ResolvedValues
