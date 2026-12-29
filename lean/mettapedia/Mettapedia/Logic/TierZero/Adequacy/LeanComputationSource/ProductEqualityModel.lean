module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityCalls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductStructure
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortExtensions

/-!
# The registered equality equation at all levels

The four binders of the registered equation use the interpretation
of the six-argument recursor. Supplying the old index and the
reflexivity proof recovers the full minor, with its dependent type.
The independent language induction therefore applies with the
actual computation law enabled.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open NatWeakHead (Subst)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

namespace ProductObservation

open ProjectionShapes (Constant)
open EqualityModel (base)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {Γ : List LocalDecl} {ρ : Environment}
    {σ τ : Subst} {u v : VLevel}

variable (given : Basis w c (meaning w C))
include given

theorem redex (levels : Levels w v u v u) :
    Valid w (meaning w C) (atMinor v u Γ) (EqualityShapes.redex v u) (.bvar 0)
      (EqualityShapes.response u) := by
  intro ρ σ τ pair
  have observed := reflexive_call given levels (pair.left given.model)
  rw [observed]
  exact ⟨rfl,pair.first.variableAt .zeroC⟩

theorem iota (levels : Levels w v u v u) :
    Valid w (meaning w C) Γ (eqIotaEqn.lhs.instL [v,u]) (eqIotaEqn.rhs.instL [v,u])
      (eqIotaEqn.type.instL [v,u]) :=
  (Prepared.sort (C := meaning w C) levels.carrier levels.carrier rfl).lam given.model
    (index.lam given.model ((motives given levels).lam given.model
      ((minors given levels).lam given.model (redex given levels))))

theorem law {ls : List VLevel} (good : ∀ l ∈ ls, l.WF w.levels) (width : ls.length = eqIotaEqn.uvars) :
    Valid w (meaning w C) Γ (eqIotaEqn.lhs.instL ls) (eqIotaEqn.rhs.instL ls)
      (eqIotaEqn.type.instL ls) := by
  rcases ls with _ | ⟨v,_ | ⟨u,_ | ⟨_,_⟩⟩⟩ <;> cases width
  exact iota given (.refl (good _ List.mem_cons_self) (good _ (.tail _ List.mem_cons_self)))

theorem constant {ci : ConstInfo} {ls us : List VLevel}
    (hit : w.theory.visible.lookup (recName eqName) = some ci)
    (left : ∀ l ∈ ls, l.WF w.levels) (right : ∀ l ∈ us, l.WF w.levels)
    (width : ls.length = ci.uvars) (same : List.Forall₂ (· ≈ ·) ls us) :
    meaning w C (recName eqName) ls = meaning w C (recName eqName) us ∧
      ∀ ρ σ, Realizes w (meaning w C (recName eqName) ls) (Read w (meaning w C) ρ σ (ci.type.instL ls)) := by
  have header := given.installed.visible.lookup EqualityModel.base_header
  obtain rfl := Option.some.inj (hit.symm.trans header)
  change ls.length = 2 at width
  rcases ls with _ | ⟨v,_ | ⟨u,_ | ⟨_,_⟩⟩⟩ <;> cases width
  cases same with
  | cons hv more =>
    cases more with
    | cons hu rest =>
      cases rest
      exact at_levels given ⟨left _ List.mem_cons_self,left _ (.tail _ List.mem_cons_self),
        right _ List.mem_cons_self,right _ (.tail _ List.mem_cons_self),hv,hu⟩

omit given

theorem language (model : w.model c) (fragment : EqualityModel.Fragment w.theory)
    (only : ∀ ⦃df⦄, w.theory.equations df → df = eqIotaEqn) :
    Language w c (meaning w inactive) := by
  have ready := basis model fragment.extendsEq inactive_stable (fun _ => rfl) (fun _ => rfl)
  refine ⟨model,fragment.noProject,fragment.noExpand,ready.stable,?_,?_⟩
  · intro n ci ls us hit _ left right width same
    by_cases active : n = recName eqName
    · subst n
      exact constant ready hit left right width same
    rw [absent active,absent active]
    exact ⟨rfl,fun _ _ _ bad => False.elim bad⟩
  · intro df ls active _ wf len Γ
    obtain rfl := only active
    exact law ready wf len

end Equality

open SortObservation (Sparse)
open TypeGeneration (Generation ShapeLaws)
open Revision (Theory)

theorem sparse {t : Theory} (given : Sparse false t) (ok : Generation t .safe)
    (U : Nat) (P : Name → Prop) : ShapeLaws t U .safe P := by
  apply inversion given.sound ok
  intro Γ
  exact ⟨_,Equality.language (structural given.sound.toModel ok) given.toFragment
    (fun _ h => (given.laws h).resolve_right (fun impossible => Bool.false_ne_true impossible.1))⟩

theorem equality (U : Nat) (P : Name → Prop) : ShapeLaws EqualityModel.base U .safe P := by
  have shape := SortObservation.equality_base
  have base : Sparse false EqualityModel.base :=
    ⟨⟨.refl _,shape.closed,shape.noDelta,shape.noProject,shape.noExpand⟩,
      by nofun,fun _ h => .inl (EqualityModel.base_law.mp h)⟩
  exact sparse base (shape.regular EqualityModel.Order.base_history).generation U P

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
