module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductPrepared
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortResults

/-!
# The structural hypotheses of substitution and inversion

Type formation establishes validity in every admitted local
context. The finite interpretation supplies the common shape
semantics used for simultaneous congruence. Once the tagged
interpretation is available, both typed components are recovered
under exactly the context that introduced them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace ProductObservation

open ShapeLogRelCore (ShapeModel)
open ProjectionShapes (Constant)
variable {w : Target} {A B : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation}
variable {Γ : List LocalDecl} {c : Constant} {A' B' : Expr}

open TypeGeneration (Generation Splits ShapeLaws)
open ReadbackTerms (Entered)
open EliminationInversion (toSpecPath ofSpecPath)

variable {t : Theory} {U : Nat} {P : Name → Prop}

theorem structural (shape : ShapeCalculus.Model c t) (ok : Generation t .safe) :
    ShapeModel c false t where
  revision := shape.revision
  closed := shape.closed
  no_delta := shape.noDelta
  validity h ctx := ShapeSoundCore.Derives.validity_of_formed shape.revision shape.closed shape.noDelta
    ok.types.products (fun _ _ _ _ hit safe wf len => ok.types.constant hit safe wf len)
    (fun _ _ _ hit safe _ _ _ wf len => ok.types.rule hit safe wf len) h (ShapeCalculus.context ctx)
  subst_self h values :=
    ShapeSoundCore.Derives.subst_self_of_no_delta shape.revision shape.closed shape.noDelta h
      ⟨values.bvar,values.bvarZeta⟩
  const_mono := shape.lower
  const_join := shape.joined
  le_sound h ctx fit := shape.sound_ctx ctx h fit

theorem Language.components (language : Language w c C) (ok : Generation w.theory .safe)
    (ctx : Entered .introduced w.levels P w.theory .safe w.locals) :
    Splits w.theory w.levels .safe w.locals := by
  intro A B A' B' h
  have inside := SortObservation.safe (UniverseObservation.entered ok ctx)
  obtain ⟨domain,body⟩ := language.split inside (toSpecPath h)
  exact ⟨ofSpecPath domain,ofSpecPath body⟩

theorem inversion (shape : SortObservation.Sound c t) (ok : Generation t .safe)
    (language : ∀ Γ, ∃ C, Language ⟨t,U,Γ,shape.closed⟩ c C) :
    ShapeLaws t U .safe P := by
  have all : ∀ ⦃Γ⦄, Entered .introduced U P t .safe Γ → Splits t U .safe Γ := by
    intro Γ ctx
    obtain ⟨_,ready⟩ := language Γ
    exact ready.components ok ctx
  refine ⟨⟨?_,fun _ _ _ _ _ ctx h => (all ctx h).2⟩,
    fun _ _ _ _ _ ctx h => (all ctx h).1,shape.unique ok⟩
  intro Γ l k ctx path
  exact shape.sorts (SortObservation.safe (UniverseObservation.entered ok ctx)) (toSpecPath path)

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
