module

public import Mettapedia.Languages.Lean.Spec.OpenEquations

/-!
# Head reduction of an open expression in the common context
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

open NatLitArith (NatOp)
variable {L : List Equation} {ops : List NatOp}

private theorem arith_eval (ρ : Nat → Nat) (op : NatOp) (m n : Nat) :
    ren ρ (op.eval m n) = op.eval m n := by cases op <;> rfl

theorem arith_value (ρ : Nat → Nat) (f a : Expr) :
    Res.ofOption (arithJ ops (.app (ren ρ f) (ren ρ a))) =
      (Res.ofOption (arithJ ops (.app f a))).map (both ρ) := by
  cases f <;> try rfl
  rename_i g b
  cases g <;> try rfl
  rename_i c ls
  cases ls <;> try rfl
  cases b <;> try rfl
  rename_i u
  cases u <;> try rfl
  cases a <;> try rfl
  rename_i v
  cases v <;> try rfl
  simp only [app, const, lit, arithJ]
  cases ops.find? (fun op => nameEqB op.name c) with
  | none => rfl
  | some op =>
    simp only [Option.map_some, Res.ofOption, map_ok, both, arith_eval, const]

theorem arith_demand (ρ : Nat → Nat) (f a : Expr) :
    arithArgB ops (.app (ren ρ f) (ren ρ a)) = arithArgB ops (.app f a) := by
  cases f <;> try rfl
  case const c ls => cases ls <;> cases a <;> rfl
  case app g b =>
    cases g <;> try rfl
    rename_i c ls
    cases ls <;> cases a <;> rfl

theorem Natural.arithmetic (h : Natural rec) (w : Embeds ρ Γ Δ)
    (f a : Expr) {sa sb : Unit → Res (Expr × Expr)}
    (arg : sb () = (sa ()).map (both ρ)) :
    arithStepJ ops rec Δ (ren ρ f) (ren ρ a) sb =
      (arithStepJ ops rec Γ f a sa).map (both ρ) := by
  simp only [arithStepJ, arith_value, arith_demand, arg, h.compare w, mapped_bind, both,
    h.stepArgument w, map_after_bind, map_after_else, map_ite, map_twice, map_no, app]

theorem Natural.zero (h : Natural rec) (w : Embeds ρ Γ Δ) (c : Name) (ls : List VLevel) :
    zeroArgJ ext E rec Δ (.const c ls) =
      (zeroArgJ ext E rec Γ (.const c ls)).map (both ρ) := by
  cases ls with
  | cons => rfl
  | nil =>
    simp only [zeroArgJ, h.numeral w, map_ite, map_no, map_twice]
    rfl

theorem Natural.successor (h : Natural rec) (w : Embeds ρ Γ Δ)
    (f a : Expr) {sa sb : Unit → Res (Expr × Expr)}
    (arg : sb () = (sa ()).map (both ρ)) :
    succArgJ ext E rec Δ (ren ρ f) (ren ρ a) sb =
      (succArgJ ext E rec Γ f a sa).map (both ρ) := by
  cases f <;> try rfl
  rename_i c ls
  cases ls <;> try rfl
  have cmp := h.compare w (.const c []) (.const c [])
  simp only [const] at cmp
  simp only [succArgJ, const, map_ite, map_no]
  split
  · have other :
        ((sb ()).bind fun p =>
          (rec (.synth Δ (.const c []) (.const c []))).bind fun T =>
          (argStepJ rec Δ T (ren ρ a) p.2).map fun R => (Expr.app (.const c []) p.1, R)) =
        Res.map (both ρ) ((sa ()).bind fun p =>
          (rec (.synth Γ (.const c []) (.const c []))).bind fun T =>
          (argStepJ rec Γ T a p.2).map fun R => (Expr.app (.const c []) p.1, R)) := by
      simp only [arg, cmp, mapped_bind, both, h.stepArgument w, map_after_bind, map_twice, app, const]
    cases a <;> try exact other
    rename_i literal
    cases literal with
    | strVal => exact other
    | natVal =>
      simp only [lit, h.numeral w, map_twice]
      rfl
  · rfl

theorem Natural.headStep (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (allow : ∀ df ∈ L, eqs df) (e : Expr) (δ ν : Bool) :
    stepJ ext pg E L ops U safety rec Δ δ ν (ren ρ e) =
      (stepJ ext pg E L ops U safety rec Γ δ ν e).map (both ρ) := by
  induction e generalizing δ ν with
  | sort | forallE | lam => rfl
  | bvar i => simp only [var, stepJ, map_ite, map_no, w.value, map_option]
  | const c ls =>
    have eq := h.rewrite (U := U) (safety := safety) (ext := ext) (pg := pg)
      w hE allow (.const c ls)
    rw [const] at eq
    simp only [const, stepJ, map_after_else, map_ite, map_no, h.zero w, eq]
    rw [← delta_fixed ρ hE]
  | letE A v b =>
    simp only [letE, stepJ, h.compare w, h.compare (w.definition A v), mapped_bind,
      h.convert w, map_ite, map_after_bind, map_twice, map_no, both, ren_inst]
  | lit l =>
    cases l with
    | natVal n =>
      simp only [lit, stepJ, map_ite, h.numeral w, map_twice, map_no, both, const,
        closed ρ (natLitToConstructor_closed n 0)]
    | strVal s =>
      simp only [lit, stepJ, map_ite, h.string w, map_twice, map_no, both, const,
        closed ρ (strLitToConstructor_closed s 0)]
  | proj tn i s ih =>
    simp only [proj, stepJ, h.fieldStep w hE, map_after_else, ih, mapped_bind, both,
      h.project w hE, map_twice, map_after_bind]
  | app f a ihf iha =>
    have eq := h.rewrite (U := U) (safety := safety) (ext := ext) (pg := pg)
      w hE allow (.app f a)
    have pat := major ρ L (.app f a)
    rw [app] at eq pat
    rw [app, stepJ, stepJ]
    rw [h.successor w _ _ (sa := fun _ => stepJ ext pg E L ops U safety rec Γ true true a)
          (iha true true), h.beta w, eq,
        h.arithmetic w _ _ (sa := fun _ => stepJ ext pg E L ops U safety rec Γ true true a)
          (iha true true)]
    rw [pat]
    cases majorPat L (.app f a) <;>
      simp only [map_after_else, map_ite, map_no, ihf, iha, mapped_choice, both,
        h.argument w, h.compare w, h.stepArgument w, h.constructorFor w,
        map_after_choice, map_after_bind, map_twice, mapped_bind, app]

end Mettapedia.Languages.Lean.Spec.OpenTerms
