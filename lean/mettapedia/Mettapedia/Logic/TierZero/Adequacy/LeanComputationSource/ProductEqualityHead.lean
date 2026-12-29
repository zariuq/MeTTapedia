module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductEqualityOperation

/-!
# Adjoining the equality interpretation to an existing signature

The recursor uses exactly its two universe arguments. The
declaration contains only the two inert equality names below
its binders, so the resulting operation is independent of every
other interpretation and of the outer variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

namespace ProductObservation

open ProjectionShapes (Constant)
open Revision (Grows)
open EqualityModel (base)
open EqualityShapes (motive minorTy)
open EqualityRecursion (relation resultType)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {ρ : Environment} {σ : Subst}
    {u u' v v' : VLevel}

abbrev inactive : Interpretation := fun _ _ => silent
abbrev vacant : Environment := fun _ => silent

def meaning (w : Target) (C : Interpretation) : Interpretation := fun n ls =>
  if n = recName eqName then
    match ls with
    | [v,u] => operation w inactive v u vacant Subst.id
    | _ => silent
  else C n ls

theorem absent {n : Name} (ne : n ≠ recName eqName) (ls : List VLevel) :
    meaning w C n ls = C n ls := by unfold meaning; rw [ite_eq_right ne]

theorem inactive_stable : Stable w inactive := fun _ _ _ _ _ bad => False.elim bad

theorem stable (old : Stable w C) : Stable w (meaning w C) := by
  intro n ls
  by_cases eq : n = recName eqName
  · subst n
    unfold meaning
    rw [ite_eq_left rfl]
    rcases ls with _ | ⟨v,_ | ⟨u,_ | ⟨_,_⟩⟩⟩
    · exact inactive_stable eqName []
    · exact inactive_stable eqName []
    ·
      exact (continuous (w := w) (C := inactive) (u := u) (v := v)).closed (ρ := vacant)
        (fun _ _ _ _ bad => False.elim bad) Subst.id
    · exact inactive_stable eqName []
  rw [absent eq]
  exact old _ _

theorem ignores (w : Target) (C : Interpretation) (v u : VLevel) (ρ : Environment) (σ : Subst) :
    operation w C v u ρ σ = operation w C v u vacant Subst.id := rfl

theorem closed (w : Target) (C : Interpretation) (v u : VLevel) (ρ : Environment) (σ : Subst) :
    Read w C ρ σ (eqRecType.instL [v,u]) = Read w C vacant Subst.id (eqRecType.instL [v,u]) := rfl

theorem independent (silentEq : ∀ ls, C eqName ls = silent)
    (silentRefl : ∀ ls, C eqReflName ls = silent) (v u : VLevel) (ρ : Environment) (σ : Subst) :
    operation w C v u ρ σ = operation w inactive v u ρ σ := by
  simp only [operation,onIndex,onMotive,onMinor,onOther,onProof,finish,bind,proofType,
    output,resultType,relation,motive,minorTy,eqMotiveTy,Expr.instL,Expr.appN,Read,
    silentEq,silentRefl,inactive]
  rfl

theorem basis (model : w.model c) (installed : Grows base w.theory)
    (old : Stable w C) (silentEq : ∀ ls, C eqName ls = silent)
    (silentRefl : ∀ ls, C eqReflName ls = silent) : Basis w c (meaning w C) :=
  ⟨model,stable old,installed,
    fun ls => (absent (by intro eq; rw [← nameEqB_iff] at eq; contradiction : eqName ≠ recName eqName) ls).trans (silentEq ls),
    fun ls => (absent (by intro eq; rw [← nameEqB_iff] at eq; contradiction : eqReflName ≠ recName eqName) ls).trans (silentRefl ls)⟩

variable (b : Basis w c (meaning w C))
include b

theorem active (v u : VLevel) (ρ : Environment) (σ : Subst) :
    meaning w C (recName eqName) [v,u] = operation w (meaning w C) v u ρ σ := by
  rw [independent b.former b.constructor,ignores]
  unfold meaning
  rw [ite_eq_left rfl]

theorem at_levels (levels : Levels w v u v' u') :
    meaning w C (recName eqName) [v,u] = meaning w C (recName eqName) [v',u'] ∧
      ∀ ρ σ, Realizes w (meaning w C (recName eqName) [v,u])
        (Read w (meaning w C) ρ σ (eqRecType.instL [v,u])) := by
  have fit : Fits w (meaning w C) [] vacant Subst.id := ⟨by nofun,by nofun⟩
  have emptyPair : Pair w (meaning w C) [] vacant Subst.id Subst.id :=
    ⟨fun _ _ _ _ bad => False.elim bad,fit,fit,.nil b.model Subst.id⟩
  obtain ⟨same,typed⟩ := supported b levels emptyPair
  rw [active b v u vacant Subst.id,active b v' u' vacant Subst.id]
  exact ⟨same,fun ρ σ => by rw [closed]; exact typed⟩

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
