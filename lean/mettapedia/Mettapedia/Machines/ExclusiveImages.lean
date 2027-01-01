module

public import Mettapedia.Machines.CompoundOccurrences
public import Mathlib.Data.Fintype.Pi

/-!
# Reissuing an image after its last reader leaves

A closed tree can have the same contents on every call. Its locations
still distinguish two live occurrences, including at a projected child.
Give the whole image a location, and address a child by its position
within that image. Observers know equality of references and can follow
aliases. The implementation is free to retain readers conservatively.

For a pool of candidate locations, a bit per location suffices to decide
which can be issued now. It is also necessary if every subset of readers
is possible and the decisions must be exact. This says nothing about
the space needed to *maintain* the bits under arbitrary individual
releases. An extra owner or a suspended reader must count until it leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ExclusiveImages

open CompoundOccurrences
variable {Reader Cell Position : Type}

/-- Existing readers retain their images. The new reader is indexed by none. -/
def issue (old : Reader → Cell) (slot : Cell) : Option Reader → Cell
  | none => slot
  | some i => old i

theorem can_issue (old : Reader → Cell) (unique : Function.Injective old) (slot : Cell) :
    Function.Injective (issue old slot) ↔ ∀ i, old i ≠ slot := by
  constructor
  · intro h i eq
    exact (show some i ≠ (none : Option Reader) by simp) (h eq)
  · intro free i j h
    cases i <;> cases j <;> simp only [issue] at h
    · rfl
    · exact (free _ h.symm).elim
    · exact (free _ h).elim
    · exact congrArg some (unique h)

theorem after_release {Left : Type} (old : Reader → Cell) (unique : Function.Injective old)
    (keep : Left → Reader) (sub : Function.Injective keep) (previous : Reader) :
    Function.Injective (issue (old ∘ keep) (old previous)) ↔ previous ∉ Set.range keep := by
  rw [can_issue _ (unique.comp sub)]
  simp [unique.eq_iff, Set.mem_range]

/-- Equality of every pair of projected locations, including aliases. -/
theorem child_probes [DecidableEq Reader] [DecidableEq Cell] [DecidableEq Position]
    (old : Reader → Cell) (unique : Function.Injective old) (slot : Cell)
    (free : ∀ i, old i ≠ slot) (a b : Option Reader × Position) :
    probe (Prod.map (issue old slot) id) a b = probe id a b := by
  apply (exact_iff _).mpr
  intro i j eq
  exact Prod.ext (((can_issue old unique slot).mpr free) (congrArg Prod.fst eq))
    (congrArg (@Prod.snd Cell Position) eq)

/-- An occupied location gives a separating pair at *every* position. -/
theorem conflict [DecidableEq Reader] [DecidableEq Cell] [DecidableEq Position]
    (old : Reader → Cell) (i : Reader) (k : Position) :
    probe (Prod.map (issue old (old i)) id) (none,k) (some i,k) = true ∧
    probe id (none,k) (some i,k) = false := by
  constructor
  · exact (probe_iff _ _ _).mpr rfl
  · simp [Bool.eq_false_iff, probe_iff]

/-- Realise any pattern of live references as projections from its support. -/
def holders (live : Cell → Bool) : {x // live x} → Cell := Subtype.val

theorem one_bit (live : Cell → Bool) (slot : Cell) :
    Function.Injective (issue (holders live) slot) ↔ live slot = false := by
  rw [can_issue (holders live) Subtype.val_injective]
  constructor
  · intro free
    exact Bool.eq_false_iff.mpr (fun h => free ⟨slot,h⟩ rfl)
  · intro h i eq
    have used := (congrArg live eq).symm.trans i.property
    simp [h] at used

theorem exact_states [DecidableEq Cell] [Fintype Cell] :
    Fintype.card (Cell → Bool) = 2 ^ Fintype.card Cell := by
  simp

theorem minimum [Fintype Cell] {State : Type} [Fintype State]
    (save : (Cell → Bool) → State) (allow : State → Cell → Prop)
    (right : ∀ live slot, allow (save live) slot ↔
      Function.Injective (issue (holders live) slot)) :
    2 ^ Fintype.card Cell ≤ Fintype.card State := by
  classical
  have inj : Function.Injective save := by
    intro a b same
    funext slot
    have test : a slot = false ↔ b slot = false := by
      rw [← one_bit, ← one_bit, ← right, ← right, same]
    cases ha : a slot <;> cases hb : b slot <;> simp_all
  rw [← exact_states]
  exact Fintype.card_le_of_injective save inj

end Mettapedia.Machines.ExclusiveImages
