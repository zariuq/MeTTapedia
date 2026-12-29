module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityArguments

/-!
# Typed K computation from the admitted equality equation

The major index may be any term already definitionally equal to
the initial point. There is no constructor test on its equality
proof. The calculation uses the registered equation only at the
reflexive constructor and transports that result to the original
dependent result type.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Controls (eqNew)

namespace EqualityRecursion

open Revision.HistoryControls (admitted)
open ProjectionUniverses (Stable)
open Lean4Lean (VLevel recName)

variable {t : Theory} {U : Nat} {u v : VLevel} {Γ : List LocalDecl} {A a b M z h : Expr}

def partialCall (v u : VLevel) (A a M z : Expr) :=
  (Expr.const (recName eqName) [v,u]).appN [A,a,M,z]

def remaining (u : VLevel) (A a M : Expr) : Expr :=
  .forallE A (.forallE (relation u A.lift a.lift (.bvar 0))
    (resultType (M.liftN 2) (.bvar 1) (.bvar 0)))

theorem major_domain (u : VLevel) (A a M b : Expr) :
    (Expr.forallE (relation u A.lift a.lift (.bvar 0))
      (resultType (M.liftN 2) (.bvar 1) (.bvar 0))).inst b =
    .forallE (relation u A a b) (resultType M.lift b.lift (.bvar 0)) := by
  change Expr.forallE ((relation u A.lift a.lift (.bvar 0)).inst b)
    (resultType ((M.liftN 2).inst b 1) b.lift (.bvar 0)) = _
  rw [at_index,Expr.inst_liftN_gap M b 1 0 1 (by decide) (by decide)]

theorem at_proof (M b h : Expr) :
    (resultType M.lift b.lift (.bvar 0)).inst h = resultType M b h := by
  change resultType ((M.liftN 1).inst h) ((b.liftN 1).inst h) (h.liftN 0) = _
  rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.liftN_zero]

variable (more : Grows (admitted eqNew) t) (valid : t.Valid)
    (stable : Stable t) (wv : v.WF U) (wu : u.WF U)
    (kind : Revision.Derives t U .safe Γ A A (.sort u))
    (index : Revision.Derives t U .safe Γ a a A)
    (motive : Revision.Derives t U .safe Γ M M (motiveType v u A a))
    (minor : Revision.Derives t U .safe Γ z z (minorType u A a M))
include more valid stable wv wu kind index motive minor

theorem initial_arguments :
    Revision.Derives t U .safe Γ (partialCall v u A a M z) (partialCall v u A a M z)
      (remaining u A a M) := by
  have stage := TelescopeEquation.installation base more valid.hidden
  have initial := stage.at_head (i := 0) Nat.zero_lt_one []
  rw [List.length_nil,Expr.liftN_zero] at initial
  have wf : ∀ l ∈ [v,u], l.WF U := List.forall_mem_cons.mpr ⟨wv,List.forall_mem_singleton.mpr wu⟩
  have formed := RecursiveCalls.domains stage (List.mem_of_getElem? position)
  have term := TelescopeEquation.at_caller (args := [A,a,M,z]) (Γ := Γ) valid stable wf
    formed initial (arguments kind index motive minor)
  simp only [TelescopeEquation.simultaneous] at term
  exact term

theorem call_congr {c k : Expr} (path : Revision.Derives t U .safe Γ b c A)
    (equality : Revision.Derives t U .safe Γ h k (relation u A a b)) :
    Revision.Derives t U .safe Γ (call v u A a M z b h) (call v u A a M z c k)
      (resultType M b h) := by
  have first := Revision.Derives.appDF
    (initial_arguments more valid stable wv wu kind index motive minor) path
  rw [major_domain] at first
  have second := Revision.Derives.appDF first equality
  rw [at_proof] at second
  exact second

theorem compute_equal (shift : Revision.Derives t U .safe Γ b a A)
    (proof : Revision.Derives t U .safe Γ h h (relation u A a b)) :
    Revision.Derives t U .safe Γ (call v u A a M z b h) z (resultType M b h) := by
  have same := same_proof more wu kind index shift proof
  have comparison := call_congr more valid stable wv wu kind index motive minor shift same
  have equation := iota more valid stable wv wu kind index motive minor
  exact comparison.trans (.defeqDF (same_result more wu kind index shift proof motive).symm equation)

theorem at_loop (proof : Revision.Derives t U .safe Γ h h (relation u A a a)) :
    Revision.Derives t U .safe Γ (call v u A a M z a h) z (resultType M a h) :=
  compute_equal more valid stable wv wu kind index motive minor index proof

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
