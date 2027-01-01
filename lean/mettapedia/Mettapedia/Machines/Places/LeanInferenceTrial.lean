module

public import Mettapedia.Machines.Places.LeanInferenceAccess

/-!
# An executable positive comparison on two possibly suspended values

Both operands receive their types from a single visit to each input.
The conversion subquestion compares these types in the original
context, while residual agreement compares the values. A failed
inference or a missed comparison leaves the question open to other
rules. There is no negative decision at this boundary.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.LeanClosures

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open LeanExpr Whnf Whnf.Residual LeanHeadService

variable {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {E : Env} {U : Nat} {safety : DefinitionSafety}

/-- Inference supplies the extra structural hypotheses of the
weak-head service on its entire successful fragment. -/
theorem fast_of_infer {fuel : Nat} {Γ : List LocalDecl} {e A : Expr}
    (got : infer ext E U safety fuel Γ e = some A) :
    FastTyped ext pg E eqs U safety Γ e A := by
  induction fuel generalizing Γ e A with
  | zero => cases got
  | succ n ih =>
    cases e with
    | bvar => exact .bvar (localTy?_sound got)
    | proj => cases got
    | sort l =>
      rw [infer] at got
      split at got
      · cases got; exact .sort (by assumption)
      · cases got
    | const c ls =>
      rw [infer] at got
      split at got
      · rename_i ci known
        split at got
        · rename_i allowed
          cases got
          exact .const known allowed.1 allowed.2.1 allowed.2.2.1 allowed.2.2.2
        · cases got
      · cases got
    | app f a =>
      rw [infer] at got
      split at got
      · rename_i A B fn
        split at got
        · rename_i arg
          cases got; exact .app (ih fn) (ih arg)
        · cases got
      · cases got
    | lam a b =>
      rw [infer] at got
      split at got
      · rename_i u dom
        obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp got
        exact .lam (ih dom) (ih body)
      · cases got
    | forallE a b =>
      rw [infer] at got
      split at got
      · rename_i u v dom cod
        cases got; exact .forallE (ih dom) (ih cod)
      · cases got
    | letE a v b =>
      rw [infer] at got
      split at got
      · rename_i extended
        split at got
        · rename_i u dom
          split at got
          · rename_i val
            obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp got
            exact .letE extended (ih dom) (ih val) (ih body)
          · cases got
        · cases got
      · cases got
    | lit l =>
      cases l <;> rw [infer] at got <;> split at got
      · rename_i ci found
        split at got
        · rename_i valid
          cases got
          exact .natLit valid.1
            (found.trans (congrArg some (ConstInfo.isNatInductB_iff.mp valid.2.1)))
            (infer_sound valid.2.2)
        · cases got
      · cases got
      · rename_i ci found
        split at got
        · rename_i valid
          cases got
          exact .strLit valid.1 ⟨ci,found,valid.2.1⟩ (infer_sound valid.2.2)
        · cases got
      · cases got

variable {B Node : Type} {V : Backing exprSyntax B Node}
    {d : Nat} (s : LeanStore V ext)

def inferValue (fuel : Nat) (p : Cell Node) (valid : p.Valid exprSyntax d) :=
  inferAt (leanBacking V ext) s ext s.cfg.E s.cfg.U s.cfg.safety fuel s.cfg.Γ
    ⟨d,p,valid.1,valid.2⟩

theorem inferred_type {fuel : Nat} {p : Cell Node} {A : Expr} {valid : p.Valid exprSyntax d}
    (hit : inferValue s fuel p valid = some A) :
    FastTyped ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (denoteAt (leanBacking V ext) s d p) A := by
  rw [inferValue,inferred] at hit
  exact fast_of_infer hit

/-- The subquestion can use the regular comparison procedure with
its own work allowance. -/
def trial (rec : Check.Task → Check.Res Expr) (fuel left right : Nat)
    (x y : Cell Node) (vx : x.Valid exprSyntax d) (vy : y.Valid exprSyntax d) : Option Expr :=
  if meet (leanHeadService V ext) s d left right x y then
    (inferValue s fuel x vx).bind fun A =>
      (inferValue s fuel y vy).bind fun B =>
        (Check.conv rec s.cfg.Γ B A).toOption.map (fun _ => A)
  else none

variable {fuel left right : Nat} {x y : Cell Node} {vx : x.Valid exprSyntax d}
    {vy : y.Valid exprSyntax d} {A : Expr}

theorem trial_sound (admitted : CfgAdmitted ext pg s.cfg eqs)
    {rec : Check.Task → Check.Res Expr}
    (safe : Check.ResSound ext pg s.cfg.E eqs s.cfg.U s.cfg.safety rec)
    (hit : trial s rec fuel left right x y vx vy = some A) :
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (denoteAt (leanBacking V ext) s d x) (denoteAt (leanBacking V ext) s d y) A := by
  rw [trial] at hit
  split at hit
  · rename_i agree
    obtain ⟨_,tx,inner⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,ty,last⟩ := Option.bind_eq_some_iff.mp inner
    obtain ⟨_,cast,rfl⟩ := Option.map_eq_some_iff.mp last
    exact converts s admitted vx vy (inferred_type s tx) (inferred_type s ty)
      (Check.conv_sound safe (Check.Res.toOption_eq_some cast)) agree
  · contradiction

theorem checked (admitted : CfgAdmitted ext pg s.cfg eqs)
    {L : List Equation} {ops : List NatLitArith.NatOp} {depth : Nat}
    (rules : ∀ df ∈ L, eqs df)
    (arith : ∀ op ∈ ops, op.Family ext pg s.cfg.E eqs s.cfg.U s.cfg.safety)
    (hit : trial s (Check.run ext pg s.cfg.E L ops s.cfg.U s.cfg.safety depth)
      fuel left right x y vx vy = some A) :
    TypedDefEq ext pg s.cfg.E eqs s.cfg.U s.cfg.safety s.cfg.Γ
      (denoteAt (leanBacking V ext) s d x) (denoteAt (leanBacking V ext) s d y) A :=
  trial_sound s admitted (Check.run_sound rules arith depth) hit

end Mettapedia.Machines.Places.LeanClosures
