module

public import Mettapedia.Languages.Lean.Spec.ProjectionBeta
public import Mettapedia.Languages.Lean.Spec.ProjectionStabilityControls
import all Lean.Level

/-!
# Projections with changing universes and skipped fields

The first computation uses the actual declaration of Wrap. The second
pair of tests differs in one variable index. The earlier component of
a proof may be ignored, but cannot supply data to the remaining type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProjectionWalkControls

open ProjectionWalk FieldGuard FieldGuard.Controls
open CheckControls (wrapEnv wCtx)

def header : Check.StructRec :=
  ⟨1, 1, 0, false, `Wrap.mk, 1, 1, [.sort universe0], universe0,
    [.sort universe0, .bvar 0], wrap (.bvar 1)⟩

theorem read : Check.structRec? wrapEnv `Wrap = some header := by
  unfold Check.structRec?
  rw [record]
  dsimp only
  rw [constructor]
  rfl

def val := Expr.proj `Wrap 0 (.bvar 0)
def rebuilt := (Expr.const `Wrap.mk levels).appN [.bvar 1, val]

theorem selected (eqs : Equation → Prop) :
    Reads (Allowed wrapEnv eqs .safe wCtx (header.lT.inst levels)) `Wrap rebuilt
      [.bvar 1] 0 (header.ctorTy.instL levels) (.bvar 1) := by
  refine ⟨specialized, .apply .start, .here (allowed_iff.mpr ⟨universe0, ?_, parameter eqs⟩)⟩
  exact equal_levels universe0

/-- The selected field reduces at all universe substitutions, including
the substitution sending the type parameter to Prop. -/
theorem reduces (eqs : Equation → Prop) :
    Instances wrapEnv eqs .safe wCtx (.proj `Wrap 0 rebuilt) val (.bvar 1) := by
  refine ProjectionBeta.compute (params := [.bvar 1]) (fields := [val]) (indices := [])
    (ls := levels) read ?_ rfl rfl rfl rfl rfl (by decide) (record_sort eqs)
    (.enter (parameter eqs) (.enter (projection eqs) .stop)) rfl (selected eqs) ?_
  · intro ci lookup
    change wrapEnv.lookup `Wrap.mk = _ at lookup
    rw [constructor] at lookup
    cases lookup
    decide
  · intro a b before
    change Parameters (.forallE (.sort universe0) body) [.bvar 1] (.forallE a b) at before
    cases before with
    | apply more =>
      change Parameters specialized [] (.forallE a b) at more
      unfold specialized at more
      cases more
      exact .inl rfl

def ask := asks .semEqZero 0 (Check.run true .semEqZero .empty [] [] 0 .safe 10)
    [.cdecl (.sort .zero)] .zero

theorem data_denied : ¬ ask (.sort .zero) := by
  rintro (data | isProp)
  · cases data
  · cases isProp

theorem unused (x : Expr) :
    Select ask `Pair x 0 1 (.forallE (.sort .zero) (.forallE (.bvar 1) (.bvar 2))) (.bvar 0) := by
  refine .later (fun h => by cases h) ?_
  change Select ask `Pair x 1 1 (.forallE (.bvar 0) (.bvar 1)) (.bvar 0)
  exact .here (.inr rfl)

theorem used (x t : Expr) :
    ¬ Select ask `Pair x 0 1 (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 2))) t := by
  intro p
  cases p with
  | later guarded _ => exact data_denied (guarded rfl)

theorem out_of_range (x s t : Expr) :
    ¬ Select ask `Pair x 2 1 s t :=
  fun p => Nat.not_succ_le_self 1 p.le

theorem exhausted :
    Check.isProp 0 (Check.run true .semEqZero .empty [] [] 0 .safe 0)
      [.cdecl (.sort .zero)] (.bvar 0) = .out := rfl

end Mettapedia.Languages.Lean.Spec.ProjectionWalkControls
