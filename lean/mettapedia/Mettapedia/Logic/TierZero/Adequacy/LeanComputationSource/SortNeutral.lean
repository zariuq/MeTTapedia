module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortJoint
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingExposed

/-!
# The finite collision does not imply equality with a sort

The six local declarations are the actual domains of the
installed equality recursor. Reading their formation from
the history avoids an assumption that this context is valid.
The same neutral expression has all observations of a sort
at one fitted valuation, yet cannot equal any sort in either
of the two admitted theories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

open ProjectionShapes (Constant)
open Revision (Theory History Grows)
open NatWeakHead
open ShapeLogRelCore (SafeCtx)
open TypeGeneration (Generation)
open EqualityShapes (WithRec naturals context neutral)
open EqualityModel

variable {C : Constant} {t : Theory} {Γ : List LocalDecl} {U : Nat}
  {l v u : VLevel} {B : Expr}

theorem Sound.inactive (model : Sound C t) : ProjectionFree.Inactive t := by
  intro n _ _ _ _ _ _ _ _ _ _ _ allowed
  rw [model.noProject n] at allowed
  contradiction

theorem Sound.regular (model : Sound C t) (run : History .standard t) :
    TypeGeneration.Regular t .safe :=
  .of_history run model.inactive (.of_history rfl run)

theorem telescope (ok : Generation t .safe) (ds : List Expr)
    (ctx : TypeFormation.Context t U .safe Γ) (safe : SafeCtx t U Γ)
    (formed : RevisionProducts.Formed t .safe U Γ (.forallTel ds B)) :
    SafeCtx t U (ds.reverse.map .cdecl ++ Γ) := by
  induction ds generalizing Γ with
  | nil => exact safe
  | cons A ds ih =>
    rw [Expr.forallTel_cons] at formed
    obtain ⟨dom,body⟩ := TypeFormation.product ok.closed ok.types ctx formed
    obtain ⟨_,hA⟩ := dom
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append] using
      ih (ctx.bind ok.closed ⟨_,hA⟩) (.cdecl safe hA) body

theorem recursor_context (ok : Generation t .safe) (more : Grows base t)
    (wv : v.WF U) (wu : u.WF U) : SafeCtx t U (context v u) := by
  have wf : ∀ l ∈ [v,u], l.WF U :=
    List.forall_mem_cons.mpr ⟨wv,List.forall_mem_singleton.mpr wu⟩
  have active := more.visible.lookup base_header
  have formed : RevisionProducts.Formed t .safe U [] (eqRecType.instL [v,u]) :=
    ok.types.constant active ⟨by nofun,by nofun⟩ wf rfl
  let ds := [.sort u,.bvar 0,EqualityShapes.motive v u,EqualityShapes.minorTy u,.bvar 3,
    Expr.app (.app (.app (.const eqName [u]) (.bvar 4)) (.bvar 3)) (.bvar 0)]
  exact telescope (B := .app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) ok ds .empty .nil formed

theorem Sound.neutral (model : Sound C t) (ctx : SafeCtx t U (context v u)) :
    ¬ TypePath t U .safe (context v u) (.sort l) (neutral v u) := by
  intro path
  obtain ⟨_,report,_⟩ := model.reads ctx path Subst.id
  rw [esubst_id] at report
  change Report (EqualityShapes.neutral v u) [] _ at report
  have move := Same.equality v u (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)
  have none := (move _ _).mp report
  cases none

open EqualityShapes.Controls (V)

theorem collision (N : Nat) :
    let Γ := context V EqualityShapes.Controls.U
    let x := neutral V EqualityShapes.Controls.U
    (∃ ρ, LE_InterpWith.FitsWith (WithRec naturals) Γ ρ ∧
      ∀ m, LE_InterpWith (WithRec naturals) ρ m x ↔
        LE_InterpWith (WithRec naturals) ρ m (.sort .zero)) ∧
    ∀ l, (¬ TypePath Order.forward N .safe Γ (.sort l) x) ∧
      (¬ TypePath Order.reverse N .safe Γ (.sort l) x) := by
  refine ⟨EqualityShapes.Controls.concrete,fun _ => ⟨joint.1.neutral ?_,joint.2.neutral ?_⟩⟩
  · exact recursor_context (joint.1.regular Order.forward_history).generation
      Order.from_eq trivial trivial
  · exact recursor_context (joint.2.regular Order.reverse_history).generation
      Order.reverse_fragment.extendsEq trivial trivial

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
