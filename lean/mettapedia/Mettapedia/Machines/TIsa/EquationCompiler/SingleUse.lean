module

public import Mettapedia.Machines.TIsa.EquationCompiler.Slices

/-!
# Inlining a strict, single use

A word computation is pure but can fail. The lexical use must be
unavoidable on every successful path. The continuation of a let may
fail before reaching the use. Both orders then hand back the same turn,
though the reason for handoff need not coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler

variable {X V : Type}

/-- Exactly one path through a computation to the hole. -/
inductive ReadIn : (Expr X V → Expr X V) → Prop where
  | here : ReadIn id
  | left {k} (f : V → V → Option V) (b : Expr X V) (h : ReadIn k) :
    ReadIn (fun e => .pair f (k e) b)
  | right {k} (f : V → V → Option V) (a : Expr X V) (h : ReadIn k) :
    ReadIn (fun e => .pair f a (k e))

theorem ReadIn.inline {k : Expr X V → Expr X V} (h : ReadIn k)
    (e : Expr X V) (s : X → V) :
    (k e).eval s = (e.eval s).bind fun v => (k (.num v)).eval s := by
  induction h with
  | here => cases eq : e.eval s <;> simp [eq,Expr.eval]
  | left f b _ ih =>
    rw [Expr.eval,ih]
    cases e.eval s <;> rfl
  | right f a _ ih =>
    rw [Expr.eval,ih]
    cases e.eval s with
    | some => rfl
    | none => cases a.eval s <;> rfl

inductive ReadAmong : (Expr X V → Moves X V) → Prop where
  | first {k} (x : X) (ms : Moves X V) (h : ReadIn k) :
    ReadAmong (fun e => ⟨x,k e⟩ :: ms)
  | later {k} (m : Move X V) (h : ReadAmong k) : ReadAmong (fun e => m :: k e)

theorem ReadAmong.inline [DecidableEq X] {k : Expr X V → Moves X V}
    (h : ReadAmong k) (e : Expr X V) (s : X → V) :
    together s (k e) = (e.eval s).bind fun v => together s (k (.num v)) := by
  induction h with
  | first x ms inner =>
    rw [together,inner.inline]
    cases e.eval s <;> rfl
  | later m _ ih =>
    rw [together,ih]
    cases e.eval s with
    | some => rfl
    | none => cases m.rhs.eval s <;> rfl

/-- The non-tail version handles a binding computed for another let. -/
inductive InValue (V : Type) : {X : Type} → (Expr X V → Value V X) → Prop where
  | answer {X : Type} {k : Expr X V → Expr X V} (h : ReadIn k) :
    InValue V (fun e => .answer (k e))
  | producer {X : Type} {k : Expr X V → Expr X V} (h : ReadIn k)
      (b : Value V (Option X)) : InValue V (fun e => .bind (.answer (k e)) b)
  | rest {X : Type} {k : Expr (Option X) V → Value V (Option X)}
      (a : Value V X) (h : InValue V k) :
    InValue V (fun e => .bind a (k (e.rename some)))

theorem InValue.inline {k : Expr X V → Value V X} (h : InValue V k)
    (e : Expr X V) (s : X → V) :
    (k e).eval s = (e.eval s).bind fun v => (k (.num v)).eval s := by
  induction h with
  | answer inner => exact inner.inline e s
  | producer inner b =>
    rw [Value.eval,Value.eval,inner.inline]
    cases e.eval s <;> rfl
  | rest a _ ih =>
    rw [Value.eval]
    cases hv : a.eval s with
    | none => cases e.eval s <;> simp [Value.eval,hv]
    | some w =>
      simp only [Bind.bind,Option.bind_some]
      rw [ih,Expr.rename_eval,show extend s w ∘ some = s from rfl]
      cases e.eval s <;> simp [Value.eval,hv,Expr.rename]

inductive ReadOnce (V : Type) : {X : Type} → (Expr X V → Body V X) → Prop where
  | answer {X : Type} {k : Expr X V → Expr X V} (h : ReadIn k) :
    ReadOnce V (fun e => .answer (k e))
  | again {X : Type} {k : Expr X V → Moves X V} (h : ReadAmong k) :
    ReadOnce V (fun e => .again (k e))
  | producer {X : Type} {k : Expr X V → Expr X V} (h : ReadIn k)
      (b : Body V (Option X)) : ReadOnce V (fun e => .bind (.answer (k e)) b)
  | rest {X : Type} {k : Expr (Option X) V → Body V (Option X)}
      (a : Value V X) (h : ReadOnce V k) :
    ReadOnce V (fun e => .bind a (k (e.rename some)))

def strictLet [DecidableEq X] (e : Expr X V) (k : Expr X V → Body V X) : Equation X V :=
  fun s => match e.eval s with
  | none => .elsewhere
  | some w => (k (.num w)).eval s

theorem ReadOnce.inline [decX : DecidableEq X] {k : Expr X V → Body V X}
    (h : ReadOnce V k) (e : Expr X V) (s : X → V) :
    (k e).eval s = strictLet e k s := by
  revert decX
  induction h <;> intro inst
  case answer inner =>
    rw [Body.eval,inner.inline,strictLet]
    cases e.eval s <;> rfl
  case again inner =>
    rw [Body.eval,inner.inline,strictLet]
    cases e.eval s <;> rfl
  case producer inner b =>
    rw [Body.eval,Value.eval,inner.inline,strictLet]
    cases e.eval s <;> rfl
  case rest a _ ih =>
    rw [Body.eval,strictLet]
    cases value : a.eval s with
    | none => cases e.eval s <;> simp [Body.eval,value]
    | some w =>
      simp only
      rw [ih,strictLet,Expr.rename_eval,show extend s w ∘ some = s from rfl]
      cases e.eval s <;> simp [Body.eval,Expr.rename,value,Result.read]

theorem ReadOnce.slices {n : Nat} {k : Expr (Fin n) V → Body V (Fin n)}
    (h : ReadOnce V k) (e : Expr (Fin n) V) (ok : (k e).Valid) (s : Fin n → V)
    (pieces : List (Slice n V)) :
    pieces.foldl (more (k e)) ⟨0,.pause s⟩ =
      calls (strictLet e k) (pieces.map Slice.budget).sum s := by
  rw [runs _ ok,funext (h.inline e)]

/-- A conditional use can hide a failure even though the name occurs
only once in the syntax. -/
theorem hidden_failure :
    let e : Expr Nat Nat := .pair (fun _ _ => none) (.num 1) (.num 0)
    let k := fun a => Body.choose (.num 0) (fun n => decide (n ≠ 0)) (.answer a) (.answer (.num 9))
    strictLet e k id = .elsewhere ∧ (k e).eval id = .answer 9 := by
  exact ⟨rfl,rfl⟩

end Mettapedia.Machines.TIsa.EquationCompiler
