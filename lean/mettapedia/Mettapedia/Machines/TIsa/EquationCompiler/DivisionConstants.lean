module

public import Mettapedia.Machines.TIsa.EquationCompiler.DivisionTurns

/-!
# Constant divisors and resumption after a quotient

A literal permits a smaller piece of code. The dividend still runs
before a constant zero divisor or a constant zero remainder can be
handled. For a known nonunit divisor only one sign check remains.
The continuation receives the same value at any register limit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Division

open SignedArithmetic (minimum divide)

variable {X L : Type}

def ordinary (op : DivKind) (a : Expr X Word) (k : Word) (adjust : Word → Bool) :
    Value Word X :=
  let q := Expr.pair quotient a (.num k)
  let r := Expr.pair remainder a (.num k)
  match op with
  | .truncQuot => .answer q
  | .truncRem => .answer r
  | .exactQuot => .choose r (· == 0) (.answer q) .other
  | .floorRem =>
    .bind (.answer r) (.choose (.var none) adjust
      (.answer (.pair (Checked.machine .plus) (.var none) (.num k)))
      (.answer (.var none)))
  | .floorQuot =>
    .bind (.answer q) (.choose (r.rename some) adjust
      (.answer (.pair (Checked.machine .minus) (.var none) (.num 1)))
      (.answer (.var none)))

def specialized (op : DivKind) (a : Expr X Word) : Divisor → Value Word X
  | .divZero => .other
  | .divOne => match op with
    | .truncRem | .floorRem => .answer (.num 0)
    | _ => .answer a
  | .divNegOne => match op with
    | .truncRem | .floorRem => .answer (.num 0)
    | _ => .answer (.pair (Checked.machine .minus) (.num 0) a)
  | .divPos k => ordinary op a k (·.slt 0)
  | .divNeg k => ordinary op a k (fun r => (0 : Word).slt r)
  | .divWord b => dynamic op a (.num b)

def literal (op : DivKind) (a : Expr X Word) (k : Word) : Value Word X :=
  .bind (.answer a) (specialized op (.var none) (classify k))

theorem specialized_at (op : DivKind) (s : X → Word) (x : Word) (d : Divisor) :
    (specialized op (.var none) d).eval (extend s x) =
      (lowered op x d).read := by
  cases d with
  | divWord b =>
    rw [specialized,operands,lowered_dynamic_exact]
    rfl
  | divZero | divOne | divNegOne | divPos | divNeg =>
    cases op <;>
      simp only [specialized,ordinary,Value.eval,Expr.rename,Expr.eval,extend,Option.elim,
        Bind.bind,Option.bind_some,quotient,remainder,beq_iff_eq,
        correction_add,correction_sub,lowered]
    all_goals first | rfl | split_ifs <;> rfl

theorem literal_eq (op : DivKind) (a : Expr X Word) (k : Word) (s : X → Word) :
    (literal op a k).eval s = (dynamic op a (.num k)).eval s := by
  rw [literal,Value.eval,Value.eval,operands]
  cases a.eval s with
  | none => rfl
  | some x =>
    change (specialized op (.var none) (classify k)).eval (extend s x) = (spec op x k).read
    rw [specialized_at,lowered_constant_exact]

theorem literal_placed [DecidableEq L] (op : DivKind) (a : Expr X Word)
    (k : Word) (ρ : Layout X L) (dst : L) (fresh : ρ.Outside dst) (s : L → Word) :
    (((literal op a k).put ρ dst).run s).map (fun t => t dst) =
      (a.eval (ρ.read s)).bind fun x => (spec op x k).read := by
  rw [Value.placed _ _ _ fresh,literal_eq,operands]
  rfl

def accept [DecidableEq X] (op : DivKind) (a b : Expr X Word)
    (rest : Body Word (Option X)) : Equation X Word :=
  fun s =>
    match (a.eval s).bind (fun x => (b.eval s).bind fun y => (spec op x y).read) with
    | none => .elsewhere
    | some v => (rest.eval (extend s v)).read some

variable {n : Nat}

theorem paid_dynamic (op : DivKind) (a b : Expr (Fin n) Word)
    (rest : Body Word (Option (Fin n))) (ok : rest.Valid)
    (s : Fin n → Word) (pieces : List (Slice n Word)) :
    pieces.foldl (more (.bind (dynamic op a b) rest)) ⟨0,.pause s⟩ =
      calls (accept op a b rest) (pieces.map Slice.budget).sum s := by
  rw [runs _ ok]
  have same : (Body.bind (dynamic op a b) rest).eval = accept op a b rest :=
    funext fun _ => in_turn op a b rest _
  rw [same]

theorem paid_literal (op : DivKind) (a : Expr (Fin n) Word) (k : Word)
    (rest : Body Word (Option (Fin n))) (ok : rest.Valid)
    (s : Fin n → Word) (pieces : List (Slice n Word)) :
    pieces.foldl (more (.bind (literal op a k) rest)) ⟨0,.pause s⟩ =
      calls (accept op a (.num k) rest) (pieces.map Slice.budget).sum s := by
  rw [← paid_dynamic op a (.num k) rest ok, runs _ ok, runs _ ok]
  have same : (Body.bind (literal op a k) rest).eval =
      (Body.bind (dynamic op a (.num k)) rest).eval := by
    funext t
    rw [Body.eval,Body.eval,literal_eq]
  rw [same]

end Mettapedia.Machines.TIsa.EquationCompiler.Division
