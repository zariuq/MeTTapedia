module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingBinders
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms

/-!
# Generation at both endpoints of reference conversion

Every result begins with the structural rule for its outer
constructor and then passes through conversions of its type.
The projection case retains the dependent field selection even
when the two receivers differ. Exposed definitions and equations
are accounted for separately at their time of issue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open TypeFormation (Context validity)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeGeneration

structure Exposed (t : Theory) (s : DefinitionSafety) : Prop where
  definition : ∀ ⦃name ci v⦄, t.visible.lookup name = some ci → constAllowed s ci →
    ci.deltaValue? = some v → ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Generated t U s [] (v.instL ls) (ci.type.instL ls)
  rule : ∀ ⦃df⦄, t.equations df → eqAllowed s df →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Generated t U s [] (df.lhs.instL ls) (df.type.instL ls) ∧
      Generated t U s [] (df.rhs.instL ls) (df.type.instL ls)

def Values (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :=
  ∀ i value type, LocalValLookup Γ i value type → Generated t U s Γ value type

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} (closed : EnvClosed t.visible t.equations)

theorem Values.empty : Values t U s [] := by intro _ _ _ a; cases a

include closed

theorem Values.extend (h : Values t U s Γ) (d : LocalDecl)
    (value : ∀ A v, d = .ldecl A v → Generated t U s Γ v A) : Values t U s (d :: Γ) := by
  intro i v A atVal
  cases atVal with
  | zero => exact (value _ _ rfl).shift closed _
  | succ old => exact (h _ _ _ old).shift closed _

variable (types : TypeFormation.Signature t s) (exposed : Exposed t s)
include types exposed

theorem endpoints (proof : Derives t U s Γ x y T) (ctx : Context t U s Γ) (values : Values t U s Γ) :
    Generated t U s Γ x T ∧ Generated t U s Γ y T := by
  induction proof with
  | bvar atVar => exact And.intro ((Shape.variableAt atVar).generated) ((Shape.variableAt atVar).generated)
  | bvarZeta atVal =>
    exact ⟨(Shape.variableAt (TypeFormation.declared atVal)).generated,values _ _ _ atVal⟩
  | symm _ ih => exact (ih ctx values).symm
  | trans _ _ left right => exact ⟨(left ctx values).1,(right ctx values).2⟩
  | sortDF wf wf' eq =>
    exact ⟨(Shape.sort wf).generated,(Shape.sort wf').generated.cast
      (.sortDF wf' wf (VLevel.succ_congr eq).symm)⟩
  | constDF hit safe scope left right size eq =>
    exact ⟨(Shape.constant hit safe scope left left size (forall₂_equiv_refl _)).generated,
      (Shape.constant hit safe scope left right size eq).generated⟩
  | appDF fn arg =>
    obtain ⟨dom,cod⟩ := TypeFormation.product closed types ctx (validity closed types fn ctx)
    exact ⟨(Shape.apply (fn.trans fn.symm) (arg.trans arg.symm)).generated,
      (Shape.apply (fn.symm.trans fn) (arg.symm.trans arg)).generated.follow (applied dom cod arg).symm⟩
  | lamDF domain body =>
    have left := domain.trans domain.symm
    have formed := validity closed types body (ctx.bind closed ⟨_,left⟩)
    exact ⟨(Shape.lambda left (body.trans body.symm)).generated,lambda closed domain body formed⟩
  | forallEDF domain body =>
    exact ⟨(Shape.product (domain.trans domain.symm) (body.trans body.symm)).generated,
      (Shape.product (domain.symm.trans domain)
        (RevisionProducts.change closed domain (body.symm.trans body))).generated⟩
  | defeqDF ty _ _ ih => exact ⟨(ih ctx values).1.cast ty,(ih ctx values).2.cast ty⟩
  | @beta Γ A e v B body typed underBinder arg =>
    obtain ⟨l,domain⟩ := validity closed types typed ctx
    have inside := underBinder (ctx.bind closed ⟨l,domain⟩) (values.extend closed _ (by nofun))
    exact ⟨(Shape.apply (.lamDF domain body) typed).generated,
      inside.1.fill closed typed (arg ctx values).1⟩
  | eta fn ih =>
    obtain ⟨⟨_,domain⟩,_⟩ := TypeFormation.product closed types ctx (validity closed types fn ctx)
    exact ⟨(Shape.lambda domain (fn.atFresh closed)).generated,(ih ctx values).1⟩
  | proofIrrel _ _ _ _ left right | unique _ _ _ _ left right _ =>
    exact ⟨(left ctx values).1,(right ctx values).1⟩
  | delta hit safe body scope _ wf size =>
    exact ⟨(Shape.constant hit safe scope wf wf size (forall₂_equiv_refl _)).generated,
      (exposed.definition hit safe body wf size).outside closed
        ((closed.value_closed hit body).instL _) ((closed.type_closed hit).instL _) _⟩
  | extra law safe _ _ _ wf size =>
    obtain ⟨l,r⟩ := exposed.rule law safe wf size
    obtain ⟨left,right,ty⟩ := closed.eqn_closed law
    exact ⟨l.outside closed (left.instL _) (ty.instL _) _,r.outside closed (right.instL _) (ty.instL _) _⟩
  | letDF domain value body =>
    have left := domain.trans domain.symm
    have typed := value.trans value.symm
    have formed := validity closed types body (ctx.define closed types ⟨_,left⟩ typed)
    exact ⟨(Shape.define left typed (body.trans body.symm)).generated,
      local_definition closed domain value body formed⟩
  | zeta typed body arg underBinder =>
    obtain ⟨l,domain⟩ := validity closed types typed ctx
    have given := (arg ctx values).1
    have inside := underBinder (ctx.define closed types ⟨l,domain⟩ typed)
      (values.extend closed _ (by intro _ _ eq; cases eq; exact given))
    exact ⟨(Shape.define domain typed body).generated,inside.1.fill closed typed given⟩
  | natLitDF hit _ ctor => exact ⟨(Shape.number _ hit).generated,(ctor ctx values).1⟩
  | strLitDF rev hit _ ctor => exact ⟨(Shape.text _ rev hit).generated,(ctor ctx values).1⟩
  | @projDF Γ tn _ T _ _ _ _ _ _ _ _ _ _ _ i ls ps is e _ _ _
      _ ΔC v w BC tys doms bodies last
      grant name ctor arity converted len inside np ni size levels wf scope kind subject
      _ _ _ start steps next depends final typed guard =>
    have walk := field_steps (owner := tn) (i := i) (x := e) (ds := doms) (bs := bodies)
      np start steps next depends final
    have observed := FieldAt.read grant name ctor arity converted ⟨ΔC,BC,rfl,len⟩ inside
      np ni size levels wf scope kind walk typed guard
    exact ⟨(Shape.projection ⟨e,observed,subject.trans subject.symm⟩).generated,
      (Shape.projection ⟨e,observed,subject⟩).generated⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ project field =>
    exact ⟨(project ctx values).1,(field ctx values).1⟩
  | structEta _ _ _ _ _ _ _ _ obj fields =>
    exact ⟨(obj ctx values).1,(fields ctx values).1⟩

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
