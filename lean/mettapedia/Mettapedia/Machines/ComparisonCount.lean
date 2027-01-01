module

public import Mettapedia.Machines.ComparisonStrength
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# An adaptive lower bound for comparing repeated occurrences

The client can ask binary questions about pairs of positions. On a
two-value family each question answers whether the two bits agree.
The client must recognize exactly the constant assignments. Even
on the all-equal path it needs at least one fewer comparison than
there are positions. We count comparison queries only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonStrength

variable {I : Type}

namespace Binary

def constant (input : I → Bool) := ∀ i j, input i = input j

def reply (input : I → Bool) (a b : I) := input a == input b

/-- One bit at an anchor, followed by the replies on fixed edges. -/
def encode (root : I) (edges : List (I × I)) (input : I → Bool) :
    Option (Fin edges.length) → Bool
  | none => input root
  | some i => reply input (edges.get i).1 (edges.get i).2

private theorem flip (a b c d : Bool) (h : (a == b) = (c == d)) :
    (a == c) = (b == d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

/-- Equal replies force pointwise agreement or a global exchange of
the two values. The anchor rules out the exchange. -/
theorem injective (root : I) (edges : List (I × I))
    (forces : ∀ bits : I → Bool, (∀ e ∈ edges, bits e.1 = bits e.2) → constant bits) :
    Function.Injective (encode root edges) := by
  intro x y same
  have initial : x root = y root := congrFun same none
  have agreed : constant (fun i => x i == y i) := by
    apply forces
    intro e used
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp used
    exact flip _ _ _ _ (congrFun same (some i))
  funext i
  have hit := agreed i root
  simpa [initial] using hit

theorem lower [Fintype I] (root : I) (edges : List (I × I))
    (forces : ∀ bits : I → Bool, (∀ e ∈ edges, bits e.1 = bits e.2) → constant bits) :
    Fintype.card I ≤ edges.length + 1 := by
  classical
  have size : (2 : Nat) ^ Fintype.card I ≤ 2 ^ (edges.length + 1) := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (injective root edges forces)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp size

inductive Strategy (I : Type)
  | finish (value : Bool)
  | compare (i j : I) (agree differ : Strategy I)

namespace Strategy

def run (ask : I → I → Bool) : Strategy I → Bool
  | .finish b => b
  | .compare i j yes no => if ask i j then run ask yes else run ask no

def positive : Strategy I → List (I × I)
  | .finish _ => []
  | .compare i j yes _ => (i,j) :: positive yes

theorem follows (program : Strategy I) (bits : I → Bool)
    (same : ∀ e ∈ program.positive, bits e.1 = bits e.2) :
    program.run (reply bits) = program.run (reply (fun _ => false)) := by
  induction program with
  | finish => rfl
  | compare i j yes no ih _ =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp same
    change bits i = bits j at here
    simp only [run,reply,here,beq_self_eq_true,ite_true]
    exact ih rest

/-- The order, the choice of pairs, and early exits on a disagreement
are unrestricted. The two values need only separate the comparisons
that the strategy can observe. -/
theorem necessary [Fintype I] (root : I) (program : Strategy I)
    (correct : ∀ bits : I → Bool, program.run (reply bits) = true ↔ constant bits) :
    Fintype.card I ≤ program.positive.length + 1 := by
  apply lower root
  intro bits same
  rw [← correct, program.follows bits same]
  exact (correct _).mpr fun _ _ => rfl

end Strategy
end Binary
end Mettapedia.Machines.ComparisonStrength
