module

public import Mettapedia.Languages.Lean.Spec.RevisionProducts

/-!
# Formation of the type of a reference judgment

A visible type must be formed at each permitted use. Only products
exposed directly by a definition or an equation need the additional
domain information of `RevisionProducts.Signature`. Under these
signature conditions the type of every conversion is itself a type.
In particular, the beta rule can recover its missing domain
formation from the argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open RevisionProducts (Formed)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeFormation

structure Signature (t : Theory) (s : DefinitionSafety) : Prop where
  products : RevisionProducts.Signature t s
  constant : ∀ ⦃name ci⦄, t.visible.lookup name = some ci → constAllowed s ci →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Formed t s U [] (ci.type.instL ls)
  rule : ∀ ⦃df⦄, t.equations df → eqAllowed s df →
    ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
      Formed t s U [] (df.type.instL ls)

structure Context (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Prop where
  levels : ∀ d ∈ Γ, LocalDecl.LevelWF U d
  values : RevisionProducts.Values t s U Γ
  types : ∀ i A, LocalTyLookup Γ i A → Formed t s U Γ A

variable {t u : Theory} {U V : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {d : LocalDecl} {A B v x y : Expr}

theorem Context.empty : Context t U s [] where
  levels := by simp
  values := by intro _ _ _ a; cases a
  types := by intro _ _ a; cases a

theorem declared {i : Nat} (h : LocalValLookup Γ i v A) : LocalTyLookup Γ i A := by
  induction h with
  | zero => exact .zeroL
  | succ _ ih => exact .succ ih

theorem grow (h : Formed t s U Γ A) (more : Revision.Grows t u) : Formed u s U Γ A := by
  obtain ⟨l,typed⟩ := h
  exact ⟨l,typed.weakenTheory more⟩

theorem levels {ls : List VLevel} (h : Formed t s U [] A)
    (keep : LevelRenaming.Permitted t U ls) (wf : ∀ l ∈ ls, l.WF V) :
    Formed t s V [] (A.instL ls) := by
  obtain ⟨l,typed⟩ := h
  exact ⟨l.inst ls,LevelRenaming.specialize keep wf typed⟩

variable (closed : EnvClosed t.visible t.equations)
include closed

theorem shift (h : Formed t s U Γ A) (d : LocalDecl) : Formed t s U (d :: Γ) A.lift := by
  obtain ⟨l,typed⟩ := h
  exact ⟨l,typed.weak closed d⟩

theorem outside (h : Formed t s U [] A) (bound : A.ClosedN 0)
    (Γ : List LocalDecl) : Formed t s U Γ A := by
  induction Γ with
  | nil => exact h
  | cons d _ ih =>
    have step := shift closed ih d
    rwa [Expr.lift,bound.liftN_eq (Nat.le_refl 0)] at step

theorem Context.extend (ctx : Context t U s Γ) (d : LocalDecl) (wf : d.LevelWF U)
    (ty : Formed t s U Γ d.type) (value : ∀ A v, d = .ldecl A v → RevisionProducts.Parts t s U Γ v) :
    Context t U s (d :: Γ) := by
  refine ⟨List.forall_mem_cons.mpr ⟨wf,ctx.levels⟩,ctx.values.extend closed d value,?_⟩
  intro i A atVar
  cases atVar with
  | zeroC | zeroL => exact shift closed ty _
  | succ old => exact shift closed (ctx.types _ _ old) _

theorem Context.bind (ctx : Context t U s Γ) (ty : Formed t s U Γ A) :
    Context t U s (.cdecl A :: Γ) := by
  obtain ⟨l,h⟩ := ty
  exact ctx.extend closed _ ((h.forget (fun _ => closed)).levelScope ctx.levels).1 ⟨l,h⟩ (by nofun)

variable (known : Signature t s)
include known

theorem Context.define (ctx : Context t U s Γ) (ty : Formed t s U Γ A) (body : Derives t U s Γ v v A) :
    Context t U s (.ldecl A v :: Γ) := by
  have scope := (body.forget (fun _ => closed)).levelScope ctx.levels
  exact ctx.extend closed _ ⟨scope.2.2,scope.1⟩ ty
    (by intro _ _ e; cases e; exact (RevisionProducts.endpoints closed known.products body ctx.values).1)

theorem product (ctx : Context t U s Γ) (formed : Formed t s U Γ (.forallE A B)) :
    Formed t s U Γ A ∧ Formed t s U (.cdecl A :: Γ) B := by
  obtain ⟨l,typed⟩ := formed
  exact (RevisionProducts.endpoints closed known.products typed ctx.values).1 _ _ rfl

theorem validity (proof : Derives t U s Γ x y A) (ctx : Context t U s Γ) :
    Formed t s U Γ A := by
  induction proof with
  | bvar atVar => exact ctx.types _ _ atVar
  | bvarZeta atVal => exact ctx.types _ _ (declared atVal)
  | symm _ ih | eta _ ih => exact ih ctx
  | trans _ _ left _ => exact left ctx
  | sortDF wf _ _ => exact ⟨_,.sortDF wf wf rfl⟩
  | constDF hit safe _ wf _ length _ | delta hit safe _ _ _ wf length =>
    exact outside closed (known.constant hit safe wf length) ((closed.type_closed hit).instL _) _
  | extra law safe _ _ _ wf length =>
    exact outside closed (known.rule law safe wf length) ((closed.eqn_closed law).2.2.instL _) _
  | appDF _ arg fn _ =>
    obtain ⟨l,codomain⟩ := (product closed known ctx (fn ctx)).2
    exact ⟨l,codomain.inst_cdecl closed (arg.trans arg.symm)⟩
  | lamDF domain _ _ body =>
    have ty := domain.trans domain.symm
    obtain ⟨_,result⟩ := body (ctx.bind closed ⟨_,ty⟩)
    exact ⟨_,.forallEDF ty result⟩
  | forallEDF domain body =>
    have wf := ((Derives.forallEDF domain body).forget (fun _ => closed)).levelScope ctx.levels
    exact ⟨_,.sortDF wf.2.2 wf.2.2 rfl⟩
  | defeqDF ty _ => exact ⟨_,ty.symm.trans ty⟩
  | beta _ typed body arg =>
    obtain ⟨l,result⟩ := body (ctx.bind closed (arg ctx))
    exact ⟨l,result.inst_cdecl closed typed⟩
  | proofIrrel ty _ _ => exact ⟨_,ty⟩
  | letDF domain value _ _ _ body =>
    have typed := value.trans value.symm
    obtain ⟨l,result⟩ := body (ctx.define closed known ⟨_,domain.trans domain.symm⟩ typed)
    exact ⟨l,result.inst_ldecl closed typed⟩
  | zeta typed _ arg body =>
    obtain ⟨l,result⟩ := body (ctx.define closed known (arg ctx) typed)
    exact ⟨l,result.inst_ldecl closed typed⟩
  | natLitDF _ _ ctor | strLitDF _ _ _ ctor => exact ctor ctx
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ field _ => exact ⟨_,field⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ field => exact field ctx
  | structEta _ _ _ _ _ _ _ _ value _ | unique _ _ _ _ value _ _ => exact value ctx

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
