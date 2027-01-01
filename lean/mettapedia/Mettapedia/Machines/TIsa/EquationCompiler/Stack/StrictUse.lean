module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Restart
public import Mettapedia.Machines.TIsa.EquationCompiler.SingleUse

/-!
# Checked words must be used before suspension

A use in the continuation after a local computation is immediate at
the turn boundary. A use after a waiting call need not happen during
this turn, or ever. The admissible one-hole contexts below allow
local computations and binders, but do not cross a pending call.
A failure in one of the local expressions hands back the original
call. The theorem does not identify which local operation failed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat}

theorem operands_some {es : Fin m → Expr (Fin d) Word} {x : Env d} {y : Env m} :
    operands es x = some y ↔ ∀ i, (es i).eval x = some (y i) := by
  constructor
  · intro h
    unfold operands at h
    split at h
    · obtain rfl := Option.some.inj h
      intro i
      exact (Option.some_get _).symm
    · contradiction
  · intro eval
    unfold operands
    split
    · refine congrArg some (funext fun i => ?_)
      exact Option.some.inj ((Option.some_get _).trans (eval i))
    · rename_i h
      exact (h fun i => by rw [eval]; rfl).elim

theorem operands_congr {a b : Fin m → Expr (Fin d) Word} {x : Env d}
    (eq : ∀ i, (a i).eval x = (b i).eval x) :
    operands a x = operands b x := by
  have same (y : Env m) : operands a x = some y ↔ operands b x = some y := by
    rw [operands_some,operands_some]
    simp only [eq]
  cases ha : operands a x with
  | some y => exact ((same y).mp ha).symm
  | none =>
    cases hb : operands b x with
    | none => rfl
    | some y => exact ha.symm.trans ((same y).mpr hb)

theorem operands_blocked {es : Fin m → Expr (Fin d) Word} {x : Env d}
    {i : Fin m} (bad : (es i).eval x = none) : operands es x = none := by
  cases h : operands es x with
  | none => rfl
  | some y =>
    have := (operands_some.mp h) i
    rw [bad] at this
    contradiction

inductive Immediate (m : Nat) :
    {d : Nat} → (Expr (Fin d) Word → Phrase m d) → Prop where
  | answer {d : Nat} {k : Expr (Fin d) Word → Expr (Fin d) Word} (h : ReadIn k) :
      Immediate m (fun e => .answer (k e))
  | again {d : Nat} {k : Expr (Fin d) Word → Expr (Fin d) Word} (h : ReadIn k)
      (rest : Fin m → Expr (Fin d) Word) (i : Fin m) :
      Immediate m (fun e => .again (Function.update rest i (k e)))
  | producer {d : Nat} {k : Expr (Fin d) Word → Expr (Fin d) Word} (h : ReadIn k)
      (body : Phrase m (d+1)) :
      Immediate m (fun e => .assign (.answer (k e)) body)
  | rest {d : Nat} {k : Expr (Fin (d+1)) Word → Phrase m (d+1)}
      (a : Value Word (Fin d)) (h : Immediate m k) :
      Immediate m (fun e => .assign a (k (e.rename Fin.castSucc)))

def eager (e : Expr (Fin d) Word) (k : Expr (Fin d) Word → Phrase m d)
    (p : Path) (x : Env d) (ks : List (Pending m)) : Exit m :=
  match e.eval x with
  | none => .handoff
  | some v => turn (k (.num v)) p x ks

theorem Immediate.inline {k : Expr (Fin d) Word → Phrase m d} (h : Immediate m k)
    (e : Expr (Fin d) Word) (p : Path) (x : Env d) (ks : List (Pending m)) :
    turn (k e) p x ks = eager e k p x ks := by
  induction h generalizing p with
  | answer inner =>
    rw [turn,inner.inline,eager]
    cases e.eval x <;> rfl
  | @again d k inner rest i =>
    rw [turn,eager]
    have eq := inner.inline e x
    cases he : e.eval x with
    | none =>
      rw [he] at eq
      rw [operands_blocked (i := i) (by rw [Function.update_self];exact eq)]
    | some v =>
      rw [he] at eq
      have all : ∀ j, (Function.update rest i (k e) j).eval x =
          (Function.update rest i (k (.num v)) j).eval x := by
        intro j
        by_cases same : j = i
        · subst j; simpa using eq
        · simp [same]
      rw [operands_congr all]; rfl
  | producer inner body =>
    rw [turn,Value.eval,inner.inline,eager]
    cases e.eval x <;> rfl
  | rest a _ ih =>
    rw [turn,eager]
    cases ha : a.eval x with
    | none => cases e.eval x <;> simp [turn,ha]
    | some v =>
      simp only
      have old : extend x v ∘ Fin.castSucc = x := by
        funext i; simp [extend]
      rw [ih,eager,Expr.rename_eval,old]
      cases e.eval x <;> simp [turn,ha,Expr.rename]

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
