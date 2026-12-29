module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopeInstances
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SmallEqualitySeparation

/-!
# Computing the active equality recursor

Open the actual equation at its four local hypotheses, then
supply any two caller levels and any well-typed arguments in
the caller's context. The motive may depend on both the index
and its equality proof. The result is a conversion to the
minor premise at precisely its dependent type.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Controls (eqNew)

namespace EqualityRecursion

open Revision.HistoryControls (admitted)
open RecursorApplication (Installed)
open ProjectionUniverses (Stable)
open Lean4Lean (VLevel recName)
open TelescopeEquation (atBase)

variable {t : Theory} {U : Nat} {u v : VLevel} {Γ : List LocalDecl} {A a M z : Expr}

def policy := Recursors.declared ⟨false,true,true,false,false⟩

def constructor : Constructor :=
   ⟨eqReflName,[.sort (.param 0),.bvar 0],[],[.bvar 0]⟩

def relation (u : VLevel) (A a b : Expr) := (Expr.const eqName [u]).appN [A,a,b]

def reflexive (u : VLevel) (A a : Expr) := (Expr.const eqReflName [u]).appN [A,a]

def motiveType (v u : VLevel) (A a : Expr) : Expr :=
  .forallE A (.forallE (relation u A.lift a.lift (.bvar 0)) (.sort v))

def resultType (M b h : Expr) := Expr.app (.app M b) h

def minorType (u : VLevel) (A a M : Expr) := resultType M a (reflexive u A a)

def call (v u : VLevel) (A a M z b h : Expr) :=
  (Expr.const (recName eqName) [v,u]).appN [A,a,M,z,b,h]

theorem position : eqNew.d.ctors[0]? = some (0,constructor) := rfl

theorem row :
    {policy.equation eqNew.d 0 0 constructor with isUnsafe := eqNew.isUnsafe} = eqIotaEqn := rfl

theorem canonical : SmallEquality.originalRule = eqIotaEqn := rfl

theorem active (more : Grows (admitted eqNew) t) : t.equations eqIotaEqn :=
  more.laws (canonical ▸ SmallEquality.original_computes)

theorem base : Installed (admitted eqNew) eqNew policy := by
  have earlier := RecursorApplication.revised (p := policy) Theory.init SmallEquality.original_family rfl
  exact TelescopeEquation.installation earlier (Theory.grows_contribute ..)
    (Revision.HistoryControls.first Revision.HistoryControls.equality).valid.hidden

theorem open_equation :
    Revision.familyJ (admitted eqNew) .safe 2
      [eqMinorTy,eqMotiveTy,.bvar 0,.sort (.param 1)]
      (call (.param 0) (.param 1) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0) (.bvar 2)
        (reflexive (.param 1) (.bvar 3) (.bvar 2)))
      (.bvar 0) (minorType (.param 1) (.bvar 3) (.bvar 2) (.bvar 1)) :=
  TelescopeEquation.activated base position (by rw [row]; exact active (.refl _))

theorem domains (v u : VLevel) :
    (RecursiveCalls.binders eqNew.d policy constructor).map (·.instL [v,u]) =
      [.sort u,.bvar 0, .forallE (.bvar 1)
        (.forallE (relation u (.bvar 2) (.bvar 1) (.bvar 0)) (.sort v)),
       minorType u (.bvar 2) (.bvar 1) (.bvar 0)] := rfl

theorem arguments (kind : Revision.Derives t U .safe Γ A A (.sort u))
    (index : Revision.Derives t U .safe Γ a a A)
    (motive : Revision.Derives t U .safe Γ M M (motiveType v u A a))
    (minor : Revision.Derives t U .safe Γ z z (minorType u A a M)) :
    (atBase t .safe Γ).ArgsWF U [] [A,a,M,z]
      ((RecursiveCalls.binders eqNew.d policy constructor).map (·.instL [v,u])) := by
  rw [← TelescopeEquation.untouched 0
    ((RecursiveCalls.binders eqNew.d policy constructor).map (·.instL [v,u])),domains]
  simp only [TelescopeEquation.next_argument]
  exact ⟨kind,index,motive,minor,by trivial⟩

theorem iota (more : Grows (admitted eqNew) t) (valid : t.Valid)
    (stable : Stable t) (wv : v.WF U) (wu : u.WF U)
    (kind : Revision.Derives t U .safe Γ A A (.sort u)) (index : Revision.Derives t U .safe Γ a a A)
    (motive : Revision.Derives t U .safe Γ M M (motiveType v u A a))
    (minor : Revision.Derives t U .safe Γ z z (minorType u A a M)) :
    Revision.Derives t U .safe Γ (call v u A a M z a (reflexive u A a)) z (minorType u A a M) := by
  have stage := TelescopeEquation.installation base more valid.hidden
  have wf : ∀ l ∈ [v,u], l.WF U := List.forall_mem_cons.mpr ⟨wv,List.forall_mem_singleton.mpr wu⟩
  have args := arguments kind index motive minor
  exact TelescopeEquation.at_values (args := [A,a,M,z]) (Γ := Γ) stage position
    (by rw [row]; exact active more) valid stable wf args

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
