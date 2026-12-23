module

public import Mathlib.Data.List.FinRange

/-!
Projected environments for scoped readback. A row is indexed by the
source and the number of substituted variables. It stores a list of the
values of the selected slots, in application order, and a syntax result.
Clients separately check every typing obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Projected

variable {α β : Type} {n : Nat}

/-- Slot zero denotes the most recent binding. -/
def pack (use : Fin n → Bool) (ρ : Fin n → α) : List α :=
  ((List.finRange n).filter use).reverse.map ρ

theorem pack_eq {use : Fin n → Bool} {ρ σ : Fin n → α} :
    pack use ρ = pack use σ ↔ ∀ i, use i = true → ρ i = σ i := by
  simp only [pack, List.map_inj_left, List.mem_reverse, List.mem_filter,
    List.mem_finRange, true_and]

/-- The mask can select unused slots. A selection that omits an actual
read cannot be used to justify an arbitrary replacement. -/
structure Observation (α β : Type) (n : Nat) where
  use : Fin n → Bool
  read : (Fin n → α) → β
  agrees : ∀ ρ σ, (∀ i, use i = true → ρ i = σ i) → read ρ = read σ

structure Row (α β : Type) where
  key : List α
  value : β

namespace Observation

variable (op : Observation α β n)

def save (ρ : Fin n → α) : Row α β := ⟨pack op.use ρ, op.read ρ⟩

/-- Only a previously computed image of this operation may be offered.
The earlier environment need not be retained by the implementation. -/
inductive Origin : Option (Row α β) → Prop
  | empty : Origin none
  | written (ρ) : Origin (some (op.save ρ))

def readWith [DecidableEq α] (entry : Option (Row α β)) (ρ : Fin n → α) : β :=
  match entry with
  | none => op.read ρ
  | some row => if row.key = pack op.use ρ then row.value else op.read ρ

theorem readWith_eq [DecidableEq α] {entry : Option (Row α β)}
    (fromRow : op.Origin entry) (ρ : Fin n → α) :
    op.readWith entry ρ = op.read ρ := by
  cases fromRow with
  | empty => rfl
  | written σ =>
    change (if pack op.use σ = pack op.use ρ then op.read σ else op.read ρ) = op.read ρ
    split
    · rename_i h
      exact op.agrees σ ρ (pack_eq.mp h)
    · rfl

end Observation

end Mettapedia.Machines.Projected
