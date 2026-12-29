module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityRecursion

/-!
# The index and its equality proof move together

A path from the major index to the reflexive one identifies the
two propositions. The reflexivity term can then be transported
and compared with the given proof by proof irrelevance. Applying
the motive to this comparison preserves its dependence on the proof.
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
open Lean4Lean (VLevel)

variable {t : Theory} {U : Nat} {u v : VLevel} {Γ : List LocalDecl} {A a b M h : Expr}

def formerInfo : ConstInfo :=
  .inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false false

def reflInfo : ConstInfo :=
  .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false

theorem former_present : (admitted eqNew).visible.lookup eqName = some formerInfo :=
  base.available formerInfo List.mem_cons_self

theorem refl_present : (admitted eqNew).visible.lookup eqReflName = some reflInfo :=
  base.available reflInfo (.tail _ List.mem_cons_self)

theorem at_index (u : VLevel) (A a b : Expr) :
    (relation u A.lift a.lift (.bvar 0)).inst b = relation u A a b := by
  change relation u ((A.liftN 1).inst b) ((a.liftN 1).inst b) (b.liftN 0) = _
  rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.liftN_zero]

variable (more : Grows (admitted eqNew) t) (wu : u.WF U)
    (kind : Revision.Derives t U .safe Γ A A (.sort u))
    (index : Revision.Derives t U .safe Γ a a A)
include more wu

theorem former : Revision.Derives t U .safe Γ (.const eqName [u]) (.const eqName [u])
    (.forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
  have scope : formerInfo.type.LevelWF formerInfo.uvars := by decide +kernel
  have allowed : ∀ l ∈ [u], l.WF U := List.forall_mem_singleton.mpr wu
  exact .constDF (more.visible.lookup former_present) ⟨by nofun,by nofun⟩ scope
    allowed allowed rfl (.cons rfl .nil)

theorem reflexivity_head : Revision.Derives t U .safe Γ (.const eqReflName [u]) (.const eqReflName [u])
    (.forallE (.sort u) (.forallE (.bvar 0) (relation u (.bvar 1) (.bvar 0) (.bvar 0)))) := by
  have scope : reflInfo.type.LevelWF reflInfo.uvars := by decide +kernel
  have allowed : ∀ l ∈ [u], l.WF U := List.forall_mem_singleton.mpr wu
  exact .constDF (more.visible.lookup refl_present) ⟨by nofun,by nofun⟩ scope
    allowed allowed rfl (.cons rfl .nil)

include kind index

theorem compare_indices {c : Expr} (path : Revision.Derives t U .safe Γ b c A) :
    Revision.Derives t U .safe Γ (relation u A a b) (relation u A a c) (.sort .zero) := by
  have first := Revision.Derives.appDF (former more wu) kind
  change Revision.Derives _ _ _ _ _ _ (.forallE (A.liftN 0) (.forallE (A.liftN 1) (.sort .zero))) at first
  rw [Expr.liftN_zero] at first
  have second := Revision.Derives.appDF first index
  change Revision.Derives _ _ _ _ _ _ (.forallE ((A.liftN 1).inst a) (.sort .zero)) at second
  rw [Expr.inst_lift_self] at second
  exact .appDF second path

theorem reflexivity :
    Revision.Derives t U .safe Γ (reflexive u A a) (reflexive u A a) (relation u A a a) := by
  have first := Revision.Derives.appDF (reflexivity_head more wu) kind
  change Revision.Derives _ _ _ _ _ _
    (.forallE (A.liftN 0) (relation u (A.liftN 1) (.bvar 0) (.bvar 0))) at first
  rw [Expr.liftN_zero] at first
  have second := Revision.Derives.appDF first index
  change Revision.Derives _ _ _ _ _ _
    (relation u ((A.liftN 1).inst a) (a.liftN 0) (a.liftN 0)) at second
  rw [Expr.inst_lift_self,Expr.liftN_zero] at second
  exact second

variable (shift : Revision.Derives t U .safe Γ b a A)
    (proof : Revision.Derives t U .safe Γ h h (relation u A a b))
include shift proof

theorem same_proof :
    Revision.Derives t U .safe Γ h (reflexive u A a) (relation u A a b) := by
  have compare := compare_indices more wu kind index shift
  exact .proofIrrel (compare.trans compare.symm) proof
    (.defeqDF compare.symm (reflexivity more wu kind index))

theorem same_result (motive : Revision.Derives t U .safe Γ M M (motiveType v u A a)) :
    Revision.Derives t U .safe Γ (resultType M b h) (minorType u A a M) (.sort v) := by
  have first := Revision.Derives.appDF motive shift
  change Revision.Derives _ _ _ _ _ _
    (.forallE ((relation u A.lift a.lift (.bvar 0)).inst b) (.sort v)) at first
  rw [at_index] at first
  exact .appDF first (same_proof more wu kind index shift proof)

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
