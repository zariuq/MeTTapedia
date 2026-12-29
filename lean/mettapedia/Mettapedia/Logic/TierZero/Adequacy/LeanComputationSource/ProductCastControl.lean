module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCastTerms
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityK

/-!
# A convertible pair whose neutral transport stays unobserved

The two minors differ by beta under their first binder. Applying
transport and then the argument at the new fibre gives a genuine
comparison in Sort 1. Neither expression can issue a product
observation by jumping through the neutral transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst)
open Lean4Lean (recName)

namespace ProductObservation

open EqualityModel (base)
open Equality (one two)
namespace DependentCast

open EqualityRecursion (partialCall remaining)
open Lean4Lean (recName)

abbrev operator := Expr.const (recName eqName) [two,one]
abbrev transport (d : Expr) := EqualityRecursion.call two one carrier x motive (minor d) y h
abbrev term (d : Expr) := (transport d).app a

theorem recursor : J operator operator (eqRecType.instL [two,one]) := by
  have level : ∀ l ∈ [two,one], l.WF 0 :=
    List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_singleton.mpr trivial⟩
  have well : eqRecType.LevelWF 2 := by decide +kernel
  exact .constDF EqualityModel.base_header ⟨by nofun,by nofun⟩ well level level rfl
    (.cons rfl (.cons rfl .nil))

theorem prefix_call : J (partialCall two one carrier x motive (minor redex))
    (partialCall two one carrier x motive (minor field)) (remaining one carrier x motive) := by
  have head := Revision.Derives.appDF recursor kind
  have atX := Revision.Derives.appDF head left
  have atM := Revision.Derives.appDF atX motive_typed
  exact .appDF atM minors

theorem transported : J (transport redex) (transport field) (maps y) := by
  have reached := Revision.Derives.appDF prefix_call right
  rw [EqualityRecursion.major_domain] at reached
  have pair := Revision.Derives.appDF reached proof
  rw [EqualityRecursion.at_proof] at pair
  exact .defeqDF (motive_at right proof) pair

theorem compared : J (term redex) (term field) (.sort one) := .appDF transported argument

abbrev W : Target := ⟨base,0,scope,SortObservation.equality_base.closed⟩
abbrev interpretation := Equality.meaning W Equality.inactive

theorem basis : Equality.Basis W EqualityModel.plain interpretation :=
  Equality.basis (structural SortObservation.equality_base.toModel
    (SortObservation.equality_base.regular EqualityModel.Order.base_history).generation)
    (.refl base) Equality.inactive_stable (fun _ => rfl) (fun _ => rfl)

theorem no_report {ρ : Environment} (env : Sealed W ρ) (d : Expr) :
    Read W interpretation ρ Subst.id (term d) = silent :=
  Equality.stuck (terms := [a]) (v := two) (u := one) (M := motive) (z := minor d) (h := h)
    (x := x) (y := y) (A := carrier) basis env apart

theorem guarded_pair : J (term redex) (term field) (.sort one) ∧
    ∃ ρ, Pair W interpretation scope ρ Subst.id Subst.id ∧
      Read W interpretation ρ Subst.id (term redex) = silent ∧
      Read W interpretation ρ Subst.id (term field) = silent := by
  have shape := SortObservation.equality_base
  have fragment : EqualityModel.Fragment base :=
    ⟨.refl _,shape.closed,shape.noDelta,shape.noProject,shape.noExpand⟩
  have model : Language W EqualityModel.plain interpretation :=
    Equality.language basis.model fragment (fun _ law => EqualityModel.base_law.mp law)
  obtain ⟨ρ,pair⟩ := model.fitted valid .id
  exact ⟨compared,ρ,pair,no_report pair.sealed _,no_report pair.sealed _⟩

end DependentCast

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
