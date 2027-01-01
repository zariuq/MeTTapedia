module

public import Mathlib.Data.List.Basic

/-!
# Relocating records against a family of previously loaded regions

A reference stores a logical address. Relocation preserves its offset
inside the interval that supplied it. Two different observations matter.

* A reader of an immutable record inspects just its translated references.
  Equality there is necessary and sufficient for reusing that record.
* A reader opening the next layer also uses the ordered parent list to
  identify the layers loaded together. Files at consecutive positions,
  even with matching names, need not have this relation.

Addresses are natural numbers. The claims concern live regions with
representable endpoints and offsets. File validation, locking and
allocation lifetimes are separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RelocatedParts

structure Range where
  start : Nat
  stop : Nat
  base : Nat
  deriving DecidableEq

def Range.covers (r : Range) (p : Nat) := r.start ≤ p ∧ p < r.stop

instance (r : Range) (p : Nat) : Decidable (r.covers p) := by
  unfold Range.covers
  infer_instance

/-- External addresses are unchanged. -/
def move (p : Nat) : List Range → Nat
  | [] => p
  | r :: rs => if r.covers p then r.base + (p - r.start) else move p rs

theorem outside {p : Nat} {rs : List Range} (miss : ∀ r ∈ rs, ¬r.covers p) :
    move p rs = p := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [move, ite_eq_right (miss _ (by simp))]
    exact ih fun t h => miss t (List.mem_cons_of_mem _ h)

/-- The order used to search intervals is immaterial when no two
different intervals contain the same logical address. -/
theorem inside {rs : List Range} {p : Nat} {r : Range}
    (unique : ∀ a ∈ rs, a.covers p → a = r) (hit : r ∈ rs) (within : r.covers p) :
    move p rs = r.base + (p - r.start) := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [move]
    split
    · rename_i h
      rw [unique a (by simp) h]
    · rename_i h
      apply ih (fun t m => unique t (List.mem_cons_of_mem _ m))
      rcases List.mem_cons.mp hit with eq | tail
      · exact (h (eq ▸ within)).elim
      · exact tail

inductive Word (Data : Type) where
  | literal (x : Data)
  | pointer (p : Nat)

variable {D : Type}

/-- Literal words are never relocated, even if they look like addresses. -/
def translate (parents : List Range) : Word D → Word D
  | .literal x => .literal x
  | .pointer p => .pointer (move p parents)

def references (image : List (Word D)) : List Nat :=
  image.filterMap fun
    | .literal _ => none
    | .pointer p => some p

theorem reuse_iff (image : List (Word D)) (old new : List Range) :
    image.map (translate old) = image.map (translate new) ↔
      ∀ p ∈ references image, move p old = move p new := by
  induction image with
  | nil => simp [references]
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, List.cons.injEq, translate, Word.pointer.injEq, ih] <;>
      simp [references]

/-- Every representation of a family of maps from which a particular
image can be reconstructed must distinguish changes at its references. -/
theorem distinguish {K : Type} (image : List (Word D)) (key : List Range → K)
    (decode : K → List (Word D))
    (ok : ∀ rs, decode (key rs) = image.map (translate rs))
    {old new : List Range} {p : Nat} (hit : p ∈ references image)
    (different : move p old ≠ move p new) : key old ≠ key new := by
  intro same
  apply different
  apply (reuse_iff image old new).mp _ p hit
  rw [← ok, ← ok, same]

structure Part (Key Payload : Type) where
  key : Key
  parents : List Key
  body : Payload

variable {K V : Type}

/-- Each new part can refer to all earlier parts in this group. -/
def load (parents : List K) : List (K × V) → List (Part K V)
  | [] => []
  | (key, value) :: tail =>
    ⟨key, parents, value⟩ :: load (parents ++ [key]) tail

theorem load_append (parents : List K) (xs ys : List (K × V)) :
    load parents (xs ++ ys) = load parents xs ++ load (parents ++ xs.map Prod.fst) ys := by
  induction xs generalizing parents with
  | nil => simp [load]
  | cons x xs ih => simp [load, ih, List.append_assoc]

def chain [DecidableEq K] (prior : List K) : List (Part K V) → Bool
  | [] => true
  | x :: xs => decide (x.parents = prior) && chain (prior ++ [x.key]) xs

/-- Acceptance of every parent vector recovers the original layered
construction, no matter what the parts are named. -/
theorem chain_iff [DecidableEq K] (prior : List K) (xs : List (Part K V)) :
    chain prior xs = true ↔ load prior (xs.map (fun x => (x.key, x.body))) = xs := by
  induction xs generalizing prior with
  | nil => simp [chain, load]
  | cons x xs ih =>
    obtain ⟨k, ps, body⟩ := x
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, load,
      List.cons.injEq, Part.mk.injEq, true_and, and_true]
    rw [eq_comm (a := ps)]

inductive Group (Key Payload : Type) where
  | one (a : Key × Payload)
  | two (a b : Key × Payload)
  | three (a b c : Key × Payload)

def Group.entries : Group K V → List (K × V)
  | .one a => [a]
  | .two a b => [a,b]
  | .three a b c => [a,b,c]

def Group.complete : Group K V → Option (V × V × V)
  | .three a b c => some (a.2,b.2,c.2)
  | _ => none

def joined [DecidableEq K] : List (Part K V) → Option (V × V × V)
  | a :: b :: c :: _ =>
      if b.parents = [a.key] ∧ c.parents = [a.key,b.key] then some (a.body,b.body,c.body) else none
  | _ => none

/-- A partial group must never borrow a missing companion from the next
group. Nothing is assumed about the equality of file names or payloads. -/
theorem no_splice [DecidableEq K] (first : Group K V) (rest : List (Group K V)) :
    joined ((first :: rest).flatMap (fun x => load [] x.entries)) = first.complete := by
  cases first with
  | three a b c => simp [Group.complete, Group.entries, load, joined]
  | two a b =>
    cases rest with
    | nil => rfl
    | cons next _ => cases next <;> simp [Group.complete, Group.entries, load, joined]
  | one a =>
    cases rest with
    | nil => rfl
    | cons next tail =>
      cases next <;> simp [Group.complete, Group.entries, load, joined]
      generalize List.flatMap _ tail = later
      cases later <;> simp

/-- The scan starts at an anchor, so a preceding group may have any size. -/
theorem after_prefix [DecidableEq K] (before : List (Part K V)) (first : Group K V)
    (rest : List (Group K V)) :
    joined ((before ++ (first :: rest).flatMap (fun x => load [] x.entries)).drop before.length) =
      first.complete := by
  rw [List.drop_left, no_splice]

theorem unused_changes :
    let a : Range := ⟨100,120,200⟩
    let b : Range := ⟨100,121,200⟩
    let image := [Word.literal 120, .pointer 119]
    image.map (translate [a]) = image.map (translate [b]) ∧
      move 120 [a] ≠ move 120 [b] := by
  intro a b image
  constructor
  · rw [reuse_iff]
    simp [image, references]
    decide +revert
  · decide +revert

end Mettapedia.Machines.RelocatedParts
