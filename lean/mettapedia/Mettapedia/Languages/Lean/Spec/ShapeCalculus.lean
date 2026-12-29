module

public import Mettapedia.Languages.Lean.Spec.ShapeUniverses
public import Mettapedia.Languages.Lean.Spec.ShapeLogRelCore
public import Mettapedia.Languages.Lean.Spec.ShapeSoundCore

/-!
# Shape soundness with a chosen interpretation of constants

The language rules for binders, conversion, beta, eta, let and
proof irrelevance use the same finite graphs in every theory.
An interpretation supplies the observations at each declared
constant and at each registered computation rule. This first
application concerns revised theories without field elimination
or structural eta. The function eta rule remains available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ShapeCalculus

open NatWeakHead NatShapeLattice ProjectionShapes
open LE_InterpWith (InterpTypedWith FitsWith)
open Revision (Theory Derives)
open ShapeLogRelCore (SafeCtx)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {C : Constant} {t : Theory} {ρ : Valuation} {Γ : List LocalDecl} {U : Nat}

/-- A constant only needs a type for the observations it supports.
An inactive constant can supply no extra information. -/
def Declared (C : Constant) (t : Theory) :=
  ∀ ⦃c ci⦄ ⦃ls : List VLevel⦄, t.visible.lookup c = some ci → ls.length = ci.uvars →
    ∀ ⦃ρ m⦄, C m c ls → InterpTypedWith C ρ m (.const c ls) (zetaErase (ci.type.instL ls))

def Active (C : Constant) (t : Theory) :=
  ∀ ⦃law⦄ ⦃ls : List VLevel⦄, t.equations law → ls.length = law.uvars → ∀ ρ,
    EquationAt C ρ (zetaErase (law.lhs.instL ls)) (zetaErase (law.rhs.instL ls))
      (zetaErase (law.type.instL ls))

structure Model (C : Constant) (t : Theory) : Prop where
  lower : Lower C
  joined : Directed C
  levels : Respects C
  revision : t.revision = .v438
  closed : EnvClosed t.visible t.equations
  noDelta : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none
  noProject : ∀ n, t.allow Features.projections n = false
  noExpand : ∀ n, t.allow Features.eta n = false
  constants : Declared C t
  equations : Active C t

/-- Soundness needs a rank only for accessing fields of earlier
structures. With both field permissions off the initial segment of
length one already contains the entire visible signature. -/
theorem Model.sound (M : Model C t) {X Y A : Expr}
    (h : Derives t U .safe Γ X Y A) (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (fit : FitsWith C Γ ρ) :
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) ↔ LE_InterpWith C ρ m (stripExpr Γ Y)) ∧
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) →
      InterpTypedWith C ρ m (stripExpr Γ X) (stripExpr Γ A)) := by
  refine ShapeSoundCore.LE_InterpWith.sound_of_ranked M.revision M.closed M.noDelta
    M.lower M.joined (fun _ => 0) 1 (fun _ _ _ => Nat.zero_lt_one) ?_ ?_ ?_ ?_ h scope fit
  · intro _ _ c ci ls us _ hit _ _ _ _ len same
    rw [stripExpr_closed ((M.closed.type_closed hit).instL _)]
    refine ⟨fun {_} => M.levels.observations (.const c same), fun obs => ?_⟩
    cases obs with
    | bot low => exact InterpTypedWith.bot low
    | const h => exact M.constants hit len h
  · intro _ _ df ls σ law _ _ _ _ _ len
    obtain ⟨cl,cr,ct⟩ := M.closed.eqn_closed law
    rw [stripExpr_closed (cl.instL _),stripExpr_closed (cr.instL _),stripExpr_closed (ct.instL _)]
    exact ⟨fun {m} => (M.equations law len σ m).1,fun {m} => (M.equations law len σ m).2⟩
  · intro tn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant
    rw [M.noExpand] at grant
    contradiction
  · intro tn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant
    rw [M.noProject] at grant
    contradiction

theorem context (ctx : SafeCtx t U Γ) : InertShapeInversion.InertCtx t U Γ := by
  induction ctx with
  | nil => exact .nil
  | cdecl _ h ih => exact .cdecl ih h
  | ldecl _ ht hv ih => exact .ldecl ih ht hv

theorem Model.sound_ctx (M : Model C t) {X Y A : Expr} (ctx : SafeCtx t U Γ)
    (h : Derives t U .safe Γ X Y A) (fit : FitsWith C Γ ρ) :
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) ↔ LE_InterpWith C ρ m (stripExpr Γ Y)) ∧
    (∀ {m}, LE_InterpWith C ρ m (stripExpr Γ X) →
      InterpTypedWith C ρ m (stripExpr Γ X) (stripExpr Γ A)) :=
  M.sound h (ShapeSoundCore.InertCtx.levelScope_of_closed M.closed (context ctx)) fit

theorem Model.fits (M : Model C t) (ctx : SafeCtx t U Γ) :
    FitsWith C Γ Valuation.nil :=
  ShapeSoundCore.LE_InterpWith.ctx_fits_of_sound M.closed
    (fun h scope fit _ observed => (M.sound h scope fit).2 observed) (context ctx)

variable {x A : Expr} {m : TShape}

/-- A proof contributes no data even when the proof term itself is
an application of an active constant. -/
theorem Model.proof_zero (M : Model C t) (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (W : FitsWith C Γ ρ) (hp : Derives t U .safe Γ A A (.sort .zero))
    (hx : Derives t U .safe Γ x x A) (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    m ≤ TShape.bot := by
  obtain ⟨f,a,le,_,ha,hf⟩ := (M.sound hx scope W).2 seen
  obtain ⟨b,above,_,prop⟩ := InterpTypedWith.hsort'
    (fun h => by simpa only [stripExpr_sort] using (M.sound hp scope W).2 h) ha
  rw [vlevelNonZero_zero] at prop
  exact TShape.le_trans le (prop.proofIrrel (TShape.HasType.mono_r above prop.toType hf))

/-- The test at two arbitrary variables excludes a positive
observation. Give its left variable the proposed value and its right
variable the bottom observation at the same type. -/
theorem Model.unique_zero (M : Model C t) (scope : ∀ d ∈ Γ, LocalDecl.LevelWF U d)
    (W : FitsWith C Γ ρ)
    (pair : Derives t U .safe (GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2))
    (hx : Derives t U .safe Γ x x A) (seen : LE_InterpWith C ρ m (stripExpr Γ x)) :
    m ≤ TShape.bot := by
  have wf : A.LevelWF U := ((hx.forget (fun _ => M.closed)).levelScope scope).2.2
  have both : ∀ d ∈ GenericPair.context Γ A, LocalDecl.LevelWF U d :=
    List.forall_mem_cons.mpr ⟨(Expr.levelWF_liftN _ _ _).mpr wf,
      List.forall_mem_cons.mpr ⟨wf,scope⟩⟩
  obtain ⟨f,a,le,_,ha,hf⟩ := (M.sound hx scope W).2 seen
  have arg : LE_InterpWith C (ρ.push f) a (stripExpr (.cdecl A :: Γ) A.lift) := by
    rw [stripExpr_lift_cdecl]
    exact ha.weak
  have test : FitsWith C (GenericPair.context Γ A) ((ρ.push f).push TShape.bot) :=
    (W.cdecl ha hf).cdecl arg (TShape.HasType.bot_iff.mpr hf.isType)
  have left : LE_InterpWith C ((ρ.push f).push TShape.bot) f
      (stripExpr (GenericPair.context Γ A) (.bvar 1)) := by
    unfold GenericPair.context
    rw [stripExpr_bvar_succ_cdecl,stripExpr_bvar_zero_cdecl]
    exact .bvar (TShape.le_refl f)
  have right := (M.sound pair both test).1.mp left
  unfold GenericPair.context at right
  rw [stripExpr_bvar_zero_cdecl] at right
  exact TShape.le_trans le (LE_InterpWith.bvar_iff.mp right)

end Mettapedia.Languages.Lean.Spec.ShapeCalculus
