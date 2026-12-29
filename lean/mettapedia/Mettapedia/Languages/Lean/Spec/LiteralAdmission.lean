module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.Lean.Spec.OuterContext

/-!
# Reusing the defining equations of literal operations

An operation is first checked without arithmetic at zero universe
parameters. This suffices at every later use. The induction giving the
literal family, weakening of the environment and weakening of the local
telescope are separate results. No instance ever depends on what the
constant happens to be called.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LiteralAdmission

open Lean4Lean NatLitArith

variable {E E' : Env} {eqs eqs' : Equation → Prop} {eqL : List Equation}
  {fuel : Nat} {op : NatOp}

abbrev Valid (E : Env) (eqs : Equation → Prop) (op : NatOp) :=
  op.Family true .strictNeverZero E eqs 0 .safe

/-- All expressions in the closed instance of a literal family are
unchanged by level substitution. No level is supplied by the caller. -/
theorem reuse (licensed : Valid E eqs op) (U : Nat) (s : Lean.DefinitionSafety) :
    op.Family true .strictNeverZero E eqs U s := by
  intro Γ m n
  have atZero := licensed [] m n
  have lifted := TypedDefEq.instL_strict (U' := U) (us := []) (by simp) atZero
  have expanded := (lifted.safeMono s).append Γ
  cases op <;> exact expanded

theorem transport (licensed : Valid E eqs op) (inc : E.LE E')
    (equations : ∀ df, eqs df → eqs' df) :
    Valid E' eqs' op :=
  fun Γ m n => TypedDefEq.envMono inc.lookup equations (licensed Γ m n)

/-- Decide the obligations for one requested operation. The context in
each claim binds the variables of its defining equation. -/
def check (E : Env) (eqL : List Equation) (fuel : Nat) (op : NatOp) : Bool :=
  match E.lookup natName with
  | none => false
  | some ci =>
    ci.isNatInductB && op.claims.all fun c =>
      Check.check true .strictNeverZero E eqL [] 0 .safe fuel (c.ctx.map .cdecl) c.lhs c.rhs c.ty

theorem checked_iff :
    check E eqL fuel op ↔
      op ∈ Check.arithAdmit true .strictNeverZero E eqL 0 .safe fuel := by
  have present : op ∈ NatOp.all := by cases op <;> simp [NatOp.all]
  unfold check Check.arithAdmit
  cases E.lookup natName with
  | none => simp
  | some ci =>
    cases h : ci.isNatInductB <;> simp [h,present]

theorem checked (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (yes : check E eqL fuel op) : Valid E eqs op :=
  Check.arithAdmit_sound closed allowed _ (checked_iff.mp yes)

theorem later (policy : AxiomPolicy) (allowed : ∀ df ∈ eqL, eqs' df)
    (ops : List NatOp) (valid : ∀ op ∈ ops, Valid E eqs op)
    (inc : E.LE E') (equations : ∀ df, eqs df → eqs' df)
    (d : Check.Decl)
    (accepted : Check.checkDecl true .strictNeverZero policy E' eqL ops fuel d)
    (written : d.parametersB) :
    TypedDeclStep true .strictNeverZero policy (E',eqs') (d.env E',d.eqs eqs') :=
  Check.checkDecl_sound allowed
    (fun U s c h => reuse (transport (valid c h) inc equations) U s) accepted written

#print axioms reuse
#print axioms transport
#print axioms checked_iff
#print axioms checked
#print axioms later

end Mettapedia.Languages.Lean.Spec.LiteralAdmission
