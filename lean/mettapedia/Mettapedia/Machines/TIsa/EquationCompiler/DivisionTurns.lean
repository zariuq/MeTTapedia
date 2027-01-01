module

public import Mettapedia.Machines.TIsa.EquationCompiler.Division
public import Mettapedia.Machines.TIsa.EquationCompiler.CheckedWords

/-!
# Signed quotient and remainder inside a paid turn

Build the guards, binders and adjustment expressions of a quotient or
remainder out of the word language. The two handoff causes have the
same observation at this boundary. The arithmetic result before that
observation is specified in `Division`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Division

open SignedArithmetic (minimum divide)

variable {X L : Type}

def Outcome.read : Outcome → Option Word
  | .value x => some x
  | .elsewhere | .overflow => none

def quotient (a b : Word) : Option Word := some (divide a b).1
def remainder (a b : Word) : Option Word := some (divide a b).2

def test (p : Word → Word → Bool) (x y : Word) : Option Word :=
  some (if p x y then 1 else 0)

def exceptional (x y : Word) := (x == minimum && y == -1)

def protect (a b : Expr X Word) (yes : Value Word X) : Value Word X :=
  .choose (.pair (test exceptional) a b) (· == 1)
    (.answer (.pair (Checked.machine .minus) (.num 0) a)) yes

/-- The nonzero path receives the two previously evaluated operands.
Only the chosen operation and its actual correction are evaluated. -/
def nonzero (op : DivKind) (a b : Expr X Word) : Value Word X :=
  let q := Expr.pair quotient a b
  let r := Expr.pair remainder a b
  match op with
  | .truncQuot => protect a b (.answer q)
  | .truncRem => .answer r
  | .exactQuot => .choose r (· == 0) (protect a b (.answer q)) .other
  | .floorRem =>
    .bind (.answer r)
      (.choose (.pair (test oppositeSigns) (.var none) (b.rename some)) (· == 1)
        (.answer (.pair (Checked.machine .plus) (.var none) (b.rename some)))
        (.answer (.var none)))
  | .floorQuot =>
    protect a b
      (.bind (.answer r) (.bind (.answer (q.rename some))
        (.choose (.pair (test oppositeSigns) (.var (some none)) (b.rename (some ∘ some)))
          (· == 1) (.answer (.pair (Checked.machine .minus) (.var none) (.num 1)))
          (.answer (.var none)))))

def dynamic (op : DivKind) (a b : Expr X Word) : Value Word X :=
  .bind (.answer a) (.bind (.answer (b.rename some))
    (.choose (.var none) (· == 0) .other (nonzero op (.var (some none)) (.var none))))

theorem correction_add (x y : Word) :
    Checked.machine .plus x y = (checkedAdd x y).read := by
  rw [Checked.machine,SignedOverflow.checkedAdd_eq,checkedAdd]
  split <;> rfl

theorem correction_sub (x y : Word) :
    Checked.machine .minus x y = (checkedSub x y).read := by
  rw [Checked.machine,SignedOverflow.checkedSub_eq,checkedSub]
  split <;> rfl

theorem test_word (p : Word → Word → Bool) (x y : Word) :
    ((if p x y then (1 : Word) else 0) == 1) = p x y := by
  cases p x y <;> decide

theorem dynamic_at (op : DivKind) (s : X → Word) (x y : Word) :
    (dynamic op (.num x) (.num y)).eval s = (spec op x y).read := by
  rw [← lowered_dynamic_exact]
  by_cases zero : y = 0
  · subst y
    cases op <;> rfl
  cases op <;>
    simp only [dynamic,nonzero,protect,Expr.rename,Function.comp_apply,Value.eval,
      Expr.eval,extend,Option.elim,Bind.bind,Option.bind_some,quotient,remainder,
      test,test_word,correction_add,correction_sub,lowered]
  all_goals simp only [exceptional,Bool.and_eq_true,beq_iff_eq,zero,↓reduceIte]
  all_goals first | rfl | split_ifs <;> rfl

theorem operands (op : DivKind) (a b : Expr X Word) (s : X → Word) :
    (dynamic op a b).eval s =
      (a.eval s).bind fun x => (b.eval s).bind fun y => (spec op x y).read := by
  rw [dynamic,Value.eval,Value.eval]
  cases hx : a.eval s with
  | none => rfl
  | some x =>
    simp only [Bind.bind,Option.bind_some,Value.eval,Expr.rename_eval,Expr.eval,
      show extend s x ∘ some = s from rfl]
    cases hy : b.eval s with
    | none => rfl
    | some y => exact dynamic_at op s x y

theorem placed [DecidableEq L] (op : DivKind) (a b : Expr X Word)
    (ρ : Layout X L) (dst : L) (fresh : ρ.Outside dst) (s : L → Word) :
    (((dynamic op a b).put ρ dst).run s).map (fun t => t dst) =
      (a.eval (ρ.read s)).bind fun x => (b.eval (ρ.read s)).bind fun y =>
        (spec op x y).read := by
  rw [Value.placed _ _ _ fresh,operands]

/-- Every subsequent branch or back edge receives the answer of the
mathematical operation. An operand failure returns control before entry
into that continuation. -/
theorem in_turn [DecidableEq X] (op : DivKind) (a b : Expr X Word)
    (rest : Body Word (Option X)) (s : X → Word) :
    (Body.bind (dynamic op a b) rest).eval s =
      match (a.eval s).bind (fun x => (b.eval s).bind fun y => (spec op x y).read) with
      | none => .elsewhere
      | some v => (rest.eval (extend s v)).read some := by
  rw [Body.eval,operands]
  cases (a.eval s).bind (fun x => (b.eval s).bind fun y => (spec op x y).read) <;> rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Division
