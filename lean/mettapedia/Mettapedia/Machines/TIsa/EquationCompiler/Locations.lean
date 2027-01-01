module

public import Mettapedia.Machines.TIsa.EquationCompiler.Placement

/-!
# Registers first, then frame words

A parameter has both a public word between runs and an active place
during a run. Their identities must differ. The reserved interval
between the parameter words and the spill area can be empty or can
hold control data. A local may reuse the place of a finished sibling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

inductive Place where
  | reg (i : Nat)
  | frame (i : Nat)
  deriving DecidableEq, Repr

structure Room where
  registers : Nat
  behind : Nat

namespace Room

variable {V : Type} {n : Nat}

/-- Logical level zero is the first parameter. -/
def locate (r : Room) (i : Nat) : Place :=
  if i < r.registers then .reg i else .frame (r.behind + (i - r.registers))

theorem injective (r : Room) : Function.Injective r.locate := by
  intro i j eq
  unfold locate at eq
  split_ifs at eq <;> simp only [Place.reg.injEq,Place.frame.injEq] at eq <;> omega

def opened (r : Room) (n : Nat) : Layout (Fin n) Place where
  name i := r.locate i.val
  spare i := r.locate (n+i)
  unique := fun _ _ h => Fin.ext (r.injective h)
  distinct := fun _ _ h => Nat.add_left_cancel (r.injective h)
  apart x j := by
    intro same
    have := r.injective same
    omega

theorem protected_word {r : Room} {i : Nat} (small : i < r.behind) (n : Nat) :
    (r.opened n).Outside (.frame i) := by
  have far (k : Nat) : r.locate k ≠ .frame i := by
    unfold locate
    split
    · simp
    · simpa only [ne_eq,Place.frame.injEq] using
        (show r.behind + (k-r.registers) ≠ i by omega)
  exact ⟨fun x => far x.val,fun j => far (n+j)⟩

/-- Initialization copies only the parameters. All sources are in
the original frame. -/
def load (r : Room) (n : Nat) (s : Place → V) : Place → V
  | .reg i => if i < n then s (.frame i) else s (.reg i)
  | .frame j =>
    if r.behind ≤ j ∧ j - r.behind + r.registers < n
    then s (.frame (j - r.behind + r.registers)) else s (.frame j)

def parameters (s : Place → V) (n : Nat) : Fin n → V := fun i => s (.frame i.val)

theorem started (r : Room) (s : Place → V) (n : Nat) :
    (r.opened n).read (r.load n s) = parameters s n := by
  funext i
  change r.load n s (r.locate i.val) = s (.frame i.val)
  unfold locate
  split
  · simp [load]
  · have eq : r.behind + (i.val-r.registers) - r.behind + r.registers = i.val := by omega
    rw [load,eq,ite_eq_left (by omega)]

theorem load_keeps {r : Room} {i : Nat} (small : i < r.behind) (n : Nat) (s : Place → V) :
    r.load n s (.frame i) = s (.frame i) := by
  simp [load,Nat.not_le_of_lt small]

theorem address_bound {r : Room} {i j limit : Nat} (used : i < limit)
    (placed : r.locate i = .frame j) :
    r.behind ≤ j ∧ j < r.behind + (limit - r.registers) := by
  unfold locate at placed
  split at placed
  · contradiction
  · cases placed; omega

theorem last_spill {r : Room} {limit : Nat} (full : r.registers < limit) :
    r.locate (limit-1) = .frame (r.behind + (limit-r.registers) - 1) := by
  rw [locate,ite_eq_right (by omega)]
  congr 1
  omega

end Room

end Mettapedia.Machines.TIsa.EquationCompiler
