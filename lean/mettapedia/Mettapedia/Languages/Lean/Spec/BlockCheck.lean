module

public import Mettapedia.Languages.Lean.Spec.BlockClaims
public import Mettapedia.Languages.Lean.Spec.Infer

/-!
# Checking a block by inference

Inference supplies the sorts a block's claims ask for (`inferSort`) and checks claims: a claim
`Γ ⊢ e ≡ e : A` is checked when inference computes `A` for `e` (`checkClaim`, sound by
`checkClaim_sound`). A block whose claims are defined and checked passes the block check over the
specification's judgment (`Block.blockCheck_wf`), hence is admitted once its names are fresh and its
parameters are written in the type of its first type former (`TypedDeclStep.ofBlockCheck`). As one
decision, `Block.checkB` computes the claims with inference as the sort oracle and checks them
(`Block.checkB_wf`, `TypedDeclStep.ofCheckB`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- Inference as a sort oracle: the sort inference computes for a type. A type inference computes
that is not a sort is refused; inference that computes no type, which does not tell a refusal
from the end of its fuel, gives no answer. -/
def inferSort (ext : Bool) (E : Env) (safety : DefinitionSafety) (fuel : Nat) :
    Block.SortOracle := fun U Γ A =>
  match infer ext E U safety fuel (Γ.map .cdecl) A with
  | some (.sort u) => .ok u
  | some _ => .no
  | none => .out

/-- A claim `Γ ⊢ e ≡ e' : A` checked by inference: `e` and `e'` are the same term and inference
computes `A` for it. -/
def checkClaim (ext : Bool) (E : Env) (safety : DefinitionSafety) (fuel : Nat)
    (c : Block.Claim) : Bool :=
  c.2.2.1.eqB c.2.2.2.1 &&
    decide (infer ext E c.1 safety fuel (c.2.1.map .cdecl) c.2.2.1 = some c.2.2.2.2)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
  {safety : DefinitionSafety} {fuel : Nat}

/-- **A checked claim holds** in the specification's judgment. -/
theorem checkClaim_sound {c : Block.Claim} (h : checkClaim ext E safety fuel c = true) :
    (typedJ ext pg E eqs safety).At c := by
  obtain ⟨U, Γ, e, e', A⟩ := c
  simp only [checkClaim, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hi⟩ := h
  have he' : e = e' := Expr.eqB_iff.mp he
  subst he'
  exact infer_sound hi

theorem allAt_of_check {cs : List Block.Claim} (h : cs.all (checkClaim ext E safety fuel) = true) :
    (typedJ ext pg E eqs safety).AllAt cs :=
  fun c hc => checkClaim_sound (List.all_eq_true.mp h c hc)

section InferSort

variable {U : Nat} {Γ : List Expr}

/-- A sort that inference computes for a type is a sort of it. -/
theorem isType_of_inferSort {A : Expr} (h : (inferSort ext E safety fuel U Γ A).isOk = true) :
    ∃ u, TypedHasType ext pg E eqs U safety (Γ.map .cdecl) A (.sort u) := by
  unfold inferSort at h
  split at h
  · next u hu => exact ⟨u, infer_sound hu⟩
  · cases h
  · cases h

/-- A product whose domain inference sorts, over a body that is a type, is a type. -/
theorem forallE_of_inferSort {A B : Expr} {v : VLevel}
    (hA : (inferSort ext E safety fuel U Γ A).isOk = true)
    (hB : TypedHasType ext pg E eqs U safety ((A :: Γ).map .cdecl) B (.sort v)) :
    ∃ u, TypedHasType ext pg E eqs U safety (Γ.map .cdecl) (.forallE A B) (.sort u) :=
  let ⟨_, hA'⟩ := isType_of_inferSort (pg := pg) (eqs := eqs) hA
  ⟨_, .forallEDF hA' hB⟩

end InferSort

/-- **A block checked by inference passes the block check** over the specification's judgment,
in `E` and in `E` extended by the block's type formers `ET`. -/
theorem Block.blockCheck_wf {marked : Bool} {soE : Block.SortOracle} {soT : Block.FieldOracle} {decl : InductDecl}
    {cs csT : List Block.Claim} {ET : Env} (h : Block.blockClaims soE soT decl marked = .ok (cs, csT))
    (hc : cs.all (checkClaim ext E safety fuel) = true)
    (hcT : csT.all (checkClaim ext ET safety fuel) = true) (inEnv : InductDecl → Prop) :
    Block.WF (typedJ ext pg E eqs safety) inEnv (typedJ ext pg ET eqs safety) decl marked :=
  Block.blockClaims_wf h (allAt_of_check hc) (allAt_of_check hcT) inEnv

/-- **A block checked by inference is admitted** once its parameters are written in the type of its
first type former, its names are fresh and distinct, not the quotient's, and the policy allows its
safety. -/
theorem TypedDeclStep.ofBlockCheck {policy : AxiomPolicy} {isUnsafe : Bool} {decl : InductDecl}
    {soE : Block.SortOracle} {soT : Block.FieldOracle} {cs csT : List Block.Claim}
    (h : Block.blockClaims soE soT decl isUnsafe = .ok (cs, csT))
    (hc : cs.all (checkClaim ext E (if isUnsafe then .unsafe else .safe) fuel) = true)
    (hcT : csT.all (checkClaim ext ((Block.typeInfos decl isUnsafe).foldl Env.extend E)
      (if isUnsafe then .unsafe else .safe) fuel) = true)
    (written : Block.parametersB decl = true)
    (hpol : isUnsafe = true → policy.allowUnsafe = true)
    (hnotq : ∀ ci ∈ Block.blockInfos decl isUnsafe, isQuotFamily ci.name = false)
    (hfresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
    (hnodup : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    TypedDeclStep ext pg policy (E, eqs)
      ((Block.blockInfos decl isUnsafe).foldl Env.extend E,
        fun df => eqs df ∨ df ∈ Block.blockEqns decl isUnsafe) :=
  .addInductive isUnsafe decl hpol hnotq hfresh hnodup (Block.blockCheck_wf h hc hcT _)
    (.ordinary (Block.blockClaims_ordinary h) written (Block.blockClaims_uniform h))

/-- **The block check by inference**, as a decision: the claims are defined, with inference as the
sort oracle, and every claim is checked, in `E` and in `E` extended by the type formers `ET`. -/
def Block.checkB (ext : Bool) (E ET : Env) (safety : DefinitionSafety) (fuel : Nat)
    (decl : InductDecl) : Bool :=
  match Block.blockClaims (inferSort ext E safety fuel) (.written (inferSort ext ET safety fuel))
      decl (decide (safety = .unsafe)) with
  | .ok (cs, csT) =>
    cs.all (checkClaim ext E safety fuel) && csT.all (checkClaim ext ET safety fuel)
  | _ => false

theorem Block.checkB_wf {ET : Env} {decl : InductDecl}
    (h : Block.checkB ext E ET safety fuel decl = true) (inEnv : InductDecl → Prop) :
    Block.WF (typedJ ext pg E eqs safety) inEnv (typedJ ext pg ET eqs safety) decl
      (decide (safety = .unsafe)) := by
  unfold Block.checkB at h
  split at h
  · next cs csT hb =>
    rw [Bool.and_eq_true] at h
    exact Block.blockCheck_wf hb h.1 h.2 inEnv
  · cases h

/-- A block that passes the check by inference has no auxiliary type formers. -/
theorem Block.checkB_ordinary {ET : Env} {decl : InductDecl}
    (h : Block.checkB ext E ET safety fuel decl = true) : decl.norig = decl.types.length := by
  unfold Block.checkB at h
  split at h
  · next hb => exact Block.blockClaims_ordinary hb
  · cases h

theorem Block.checkB_uniform {ET : Env} {decl : InductDecl}
    (h : Block.checkB ext E ET safety fuel decl = true) : Block.RawUniform decl := by
  unfold Block.checkB at h
  split at h
  · next hb => exact Block.blockClaims_uniform hb
  · cases h

/-- **A block that passes the check by inference is admitted** once its parameters are written in
the type of its first type former, its names are fresh and distinct, not the quotient's, and the
policy allows its safety. -/
theorem TypedDeclStep.ofCheckB {policy : AxiomPolicy} {isUnsafe : Bool} {decl : InductDecl}
    (h : Block.checkB ext E ((Block.typeInfos decl isUnsafe).foldl Env.extend E)
      (if isUnsafe then .unsafe else .safe) fuel decl = true)
    (written : Block.parametersB decl = true)
    (hpol : isUnsafe = true → policy.allowUnsafe = true)
    (hnotq : ∀ ci ∈ Block.blockInfos decl isUnsafe, isQuotFamily ci.name = false)
    (hfresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
    (hnodup : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    TypedDeclStep ext pg policy (E, eqs)
      ((Block.blockInfos decl isUnsafe).foldl Env.extend E,
        fun df => eqs df ∨ df ∈ Block.blockEqns decl isUnsafe) :=
  .addInductive isUnsafe decl hpol hnotq hfresh hnodup
    (by cases isUnsafe <;> exact Block.checkB_wf h _)
    (.ordinary (Block.checkB_ordinary h) written (Block.checkB_uniform h))

end Mettapedia.Languages.Lean.Spec
