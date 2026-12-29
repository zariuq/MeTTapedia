module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionTerms

/-!
# Primitive requirements for a change of signature

Only type formers and constructors are inspected by the projection
rules. Their record data and permissions must remain available.
The other requirements are comparisons at the empty local context
for each instantiated constant, unfolding and active equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives Grows)
open InversionTransfer (SortMorphism)

namespace HeadAction

inductive RecordSymbol : ConstInfo → Prop where
  | family {n u T np ni nn all ctors recFlag reflFlag risk} :
      RecordSymbol (.inductInfo n u T np ni nn all ctors recFlag reflFlag risk)
  | constructorAt {n u T ind idx np nf risk} :
      RecordSymbol (.ctorInfo n u T ind idx np nf risk)

structure Layout (t u : Theory) (φ : Expr → Expr) : Prop where
  source : t.revision = .v438
  target : u.revision = .v438
  record : ∀ ⦃n ci⦄, t.visible.lookup n = some ci → RecordSymbol ci →
    u.visible.lookup n = some ci ∧ φ ci.type = ci.type ∧ ∀ ls, φ (.const n ls) = .const n ls
  projections : ∀ ⦃n⦄, t.allow Features.projections n = true → u.allow Features.projections n = true
  eta : ∀ ⦃n⦄, t.allow Features.eta n = true → u.allow Features.eta n = true
  literals : t.visible.lookup natName = some natInductInfo →
    ∀ i, φ (natLitToConstructor i) = natLitToConstructor i

structure Interprets (t u : Theory) (φ : Expr → Expr) : Prop extends Layout t u φ where
  action : Action φ
  closed : EnvClosed u.visible u.equations
  constant : ∀ ⦃U c ci ls ms⦄, t.visible.lookup c = some ci → constAllowed .safe ci →
    ci.type.LevelWF ci.uvars → (∀ l ∈ ls, l.WF U) → (∀ l ∈ ms, l.WF U) →
    ls.length = ci.uvars → List.Forall₂ (· ≈ ·) ls ms →
    Derives u U .safe [] (φ (.const c ls)) (φ (.const c ms)) (φ (ci.type.instL ls))
  delta : ∀ ⦃U c ci v ls⦄, t.visible.lookup c = some ci → constAllowed .safe ci →
    ci.deltaValue? = some v → ci.type.LevelWF ci.uvars → v.LevelWF ci.uvars →
    (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
    Derives u U .safe [] (φ (.const c ls)) (φ (v.instL ls)) (φ (ci.type.instL ls))
  equation : ∀ ⦃U df ls⦄, t.equations df → eqAllowed .safe df →
    df.lhs.LevelWF df.uvars → df.rhs.LevelWF df.uvars → df.type.LevelWF df.uvars →
    (∀ l ∈ ls, l.WF U) → ls.length = df.uvars →
    Derives u U .safe [] (φ (df.lhs.instL ls)) (φ (df.rhs.instL ls)) (φ (df.type.instL ls))

variable {t u : Theory} {φ : Expr → Expr}

theorem Interprets.restrict (shape : Layout t u φ) (ops : Action φ)
    (closed : EnvClosed u.visible u.equations) (maps : ∀ U, SortMorphism t u U φ) :
    Interprets t u φ where
  toLayout := shape
  action := ops
  closed := closed
  constant U _ _ _ _ hit safe wf ls ms size eq :=
    (maps U).map_derives (Γ := []) (.constDF hit safe wf ls ms size eq)
  delta U _ _ _ _ hit safe body wf val ls size :=
    (maps U).map_derives (Γ := []) (.delta hit safe body wf val ls size)
  equation U _ _ active safe left right type ls size :=
    (maps U).map_derives (Γ := []) (.extra active safe left right type ls size)

theorem Interprets.growth (rev : t.revision = .v438) (grow : Grows t u)
    (closed : EnvClosed u.visible u.equations) : Interprets t u id :=
  .restrict ⟨rev,grow.revision.symm.trans rev,
    (fun _ _ hit _ => ⟨grow.visible.lookup hit,rfl,fun _ => rfl⟩),
    (fun _ h => grow.keep h),(fun _ h => grow.keep h),(fun _ _ => rfl)⟩
    .identity closed (fun U => SortMorphism.ofGrows U grow)

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
