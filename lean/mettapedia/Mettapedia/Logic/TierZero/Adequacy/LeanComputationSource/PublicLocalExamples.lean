module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLocalSeeds

/-!
# When a local witness is strictly more general

The first family takes a type in an arbitrary universe as an
index. That index itself supplies a type at the required level.
A second family has dependent indices. There is no common witness
of the earlier syntactic grammar in the empty parameter context.
An out-of-scope index remains impossible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open FamilyDomains (staged)
open Lean4Lean (VLevel)

namespace FamilyReading

open ProjectionUniverses (Fixed)

theorem Seed.fixed_empty {U : Nat} {v : VLevel} (seed : Seed U [] v) : Fixed v := by
  induction seed with
  | prop => exact .inl rfl
  | successor => exact .inr (isNeverZero_of_levelNeverZero rfl)
  | parameter hit => cases hit
  | @product u v _ _ _ right =>
    rcases right with zero | positive
    · exact .inl (VLevel.imax_eq_zero.mpr zero)
    exact .inr (isNeverZero_of_levelNeverZero ((levelNeverZero_iff v).mpr positive))
  | convert _ _ same _ valid =>
    rcases valid with zero | positive
    · exact .inl (VLevel.equiv_def.mpr fun ρ =>
        (VLevel.equiv_def.mp same ρ).symm.trans (VLevel.equiv_def.mp zero ρ))
    exact .inr fun ρ bad => positive ρ ((VLevel.equiv_def.mp same ρ).trans bad)

namespace LocalExample

def member (n : _root_.Lean.Name) (xs : List Expr) : InductiveType :=
  ⟨n,Expr.forallTel xs (.sort (.param 0)),xs,.param 0,[],none⟩

def first := member `Earlier [.sort (.param 0)]
def second := member `Later [.sort .zero,.bvar 0]
def missing := member `Missing [.bvar 0]

theorem local_only (row : InductiveType) :
    LocalSeeds 1 [] [first,row] ∧ ¬ Seed 1 [] (.param 0) := by
  refine ⟨.pair List.mem_cons_self,?_⟩
  intro supplied
  rcases supplied.fixed_empty with zero | positive
  · exact (by decide : ¬ (VLevel.param 0 ≈ .zero)) zero
  exact positive [] rfl

theorem formed (t : Theory) :
    (familyJ t .safe).TelWF 1 [] (staged 0 [first,second]) := by
  have scope : (VLevel.param 0).WF 1 := Nat.zero_lt_succ _
  have level (Γ : List LocalDecl) :
      Revision.Derives t 1 .safe Γ (.sort (.param 0)) (.sort (.param 0))
        (.sort (.succ (.param 0))) := .sortDF scope scope rfl
  have prop (Γ : List LocalDecl) : Revision.Derives t 1 .safe Γ (.sort .zero) (.sort .zero)
      (.sort (.succ .zero)) := .sortDF trivial trivial rfl
  exact ⟨⟨_,Revision.Derives.forallEDF (level _) (level _)⟩,
    ⟨_,Revision.Derives.forallEDF (prop _) (.forallEDF (.bvar .zeroC) (level _))⟩,trivial⟩

theorem discharged : ∀ ty ∈ [first,second],
    (familyJ .empty .safe).TelWF 1 [] ty.indices :=
  (local_only second).1.separate Theory.init TypeFormation.initial.products (formed _)

theorem rejected : ¬ (familyJ .empty .safe).TelWF 1 [] (staged 0 [first,missing]) := by
  intro valid
  have actual := (local_only missing).1.separate Theory.init TypeFormation.initial.products valid
  obtain ⟨⟨_,typed⟩,_⟩ := actual missing (.tail _ List.mem_cons_self)
  exact Nat.lt_irrefl 0 (Theory.init.stored typed).1

end LocalExample

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
