module

public import Mettapedia.Languages.Lean.Spec.ArithmeticCancellation

/-!
# Exact scope of offset cancellation

The arithmetic recognizer validates equations over variables. Its
comparison rules can peel successors on both sides simultaneously.
Its subtraction rule unfolds one step at a time on the *right*.
We derive both the concrete residual expression and the evidence
that the residual computes the right answer. An algebra of open
normal forms separates the two sets of premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatLitArith

open _root_.Lean (DefinitionSafety)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {x y : Expr}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "H" => OpClaim.Holds ext pg E eqs U safety

/-- A suspended sequence of predecessor observations. -/
def retreat (x : Expr) : Nat → Expr
  | 0 => x
  | i+1 => .app predC (retreat x i)

namespace Setting

variable (S : Setting ext pg E eqs U safety)
include S

theorem difference (sub : ∀ c ∈ NatOp.sub.claims, H c) (hx : J Γ x x natE) (n : Nat) :
    J Γ (app2 `Nat.sub x (litE n)) (retreat x n) natE := by
  have rule : ∀ c ∈ subClaims, H c := fun c h =>
    sub c (List.mem_append_right _ h)
  have f := (sub ⟨[], predC, predC, .forallE natE natE⟩
    (by simp [NatOp.claims, predClaims])).append Γ
  induction n with
  | zero => exact S.sub_zero rule hx
  | succ n ih => exact .trans (S.sub_next rule hx n) (.appDF f ih)

omit S in
/-- Any number of predecessors can be shared in the positive direction. -/
theorem same_retreat (pred : ∀ c ∈ predClaims, H c) (eq : J Γ x y natE) (n : Nat) :
    J Γ (retreat x n) (retreat y n) natE := by
  have f := (pred ⟨[], predC, predC, .forallE natE natE⟩ (by simp [predClaims])).append Γ
  induction n with
  | zero => exact eq
  | succ n ih => exact .appDF f ih

theorem sub_literal (sub : ∀ c ∈ NatOp.sub.claims, H c)
    (add : ∀ c ∈ NatOp.add.claims, H c)
    (hx : J Γ x x natE) (n i : Nat) :
    J Γ (app2 `Nat.sub (offset x n) (litE i))
      (retreat (offset x (n-i)) (i-n)) natE := by
  have series := S.offsets (fun c h => add c (List.mem_append_right _ h)) hx
  exact .trans (S.sub_cancel
    (fun c h => sub c (List.mem_append_left _ (List.mem_append_right _ h)))
    (fun c h => sub c (List.mem_append_right _ h)) series n i)
    (S.difference sub (series.typed _) _)

theorem compare_offsets {op : NatOp} (kind : op = .beq ∨ op = .ble)
    (cmp : ∀ c ∈ op.claims, H c)
    (add : ∀ c ∈ NatOp.add.claims, H c)
    (hx : J Γ x x natE) (hy : J Γ y y natE) (m n : Nat) :
    J Γ (app2 op.name (offset x m) (offset y n))
      (app2 op.name (offset x (m-n)) (offset y (n-m))) boolE := by
  have plus : ∀ c ∈ addClaims, H c := fun c h => add c (List.mem_append_right _ h)
  rcases kind with rfl | rfl
  · exact S.cancel (c := `Nat.beq) (u := true) (v := false) (w := false)
      (fun p h => cmp p (List.mem_append_right _ h)) (S.offsets plus hx) (S.offsets plus hy) m n
  · exact S.cancel (c := `Nat.ble) (u := true) (v := true) (w := false)
      (fun p h => cmp p (List.mem_append_right _ h)) (S.offsets plus hx) (S.offsets plus hy) m n

/-- The comparison after cancelling 2^31 successors can still depend
on a variable. No Boolean answer is asserted here. -/
theorem compare_open (cmp : ∀ c ∈ NatOp.ble.claims, H c)
    (add : ∀ c ∈ NatOp.add.claims, H c) (hx : J Γ x x natE) :
    J Γ (app2 `Nat.ble (litE 4294967296) (offset x 2147483648))
      (app2 `Nat.ble (litE 2147483648) x) boolE :=
  S.cancel (c := `Nat.ble) (u := true) (v := true) (w := false)
    (fun p h => cmp p (List.mem_append_right _ h)) (S.numerals Γ)
    (S.offsets (fun p h => add p (List.mem_append_right _ h)) hx) 4294967296 2147483648

end Setting

namespace OffsetControls

/-- Open natural expressions with unreduced elimination at a variable. -/
inductive Head where
  | zero
  | succ (x : Head)
  | neutral (id : Nat)
  | previous (x : Head)
  | difference (x y : Head)
  deriving DecidableEq

open Head

def previousOf : Head → Head
  | .zero => .zero
  | .succ x => x
  | x => .previous x

def minus (x : Head) : Head → Head
  | .zero => x
  | .succ y => previousOf (minus x y)
  | y => .difference x y

theorem only_numeral {x : Head} (n : Nat) :
    minus (.succ x) (Nat.repeat Head.succ (n+1) .zero) =
    minus x (Nat.repeat Head.succ n .zero) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg previousOf ih

/-- A countermodel to deriving the unrestricted diagonal from exactly
the open predecessor and subtraction equations. -/
theorem no_open_diagonal :
    ¬ (∀ (A : Type) (z : A) (s p : A → A) (d : A → A → A),
      p z = z → (∀ x, p (s x) = x) → (∀ x, d x z = x) →
      (∀ x y, d x (s y) = p (d x y)) → ∀ x y, d (s x) (s y) = d x y) := by
  intro derived
  have impossible := derived Head zero succ previousOf minus rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (neutral 0) (neutral 1)
  cases impossible

theorem not_injective :
    previousOf zero = previousOf (succ zero) ∧ zero ≠ succ zero := by decide

end OffsetControls

end Mettapedia.Languages.Lean.Spec.NatLitArith
