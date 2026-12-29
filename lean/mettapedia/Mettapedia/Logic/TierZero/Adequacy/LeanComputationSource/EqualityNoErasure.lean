module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleEquationWitness

/-!
# Uniformly erasing equality transport to its minor is impossible

A sort/product preserving map would have to assign its translated
transport the original product type. The minor is a sort and
cannot have that type in a target with generation and sort/product
separation. The target need not be inert. Applied to the scheduled
headers, all target-side hypotheses are theorems.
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
open _root_.Lean (Name)

namespace EqualityRecursion

open Revision.HistoryControls (admitted)
open ProjectionUniverses (Stable)
open NaturalCases (product)
open InertShapeInversion (PropStructTheory)
open InversionTransfer (SortMorphism mapCtx)
open TypeGeneration (Generation SortsApart)
open ReadbackTerms (Entered)
open EliminationInversion (toSpecPath)

namespace Transport

variable {t target : Theory} {U : Nat} {Γ : List LocalDecl} {τ : Expr → Expr}

theorem minor_has_no_product {P : Name → Prop} {x : Expr} (generated : Generation t .safe)
    (apart : SortsApart t U) (scope : Entered .introduced U P t .safe Γ) :
    ¬ Revision.Derives t U .safe Γ value x right := by
  intro typed
  obtain ⟨_,shape,path⟩ := (generated.recover scope typed).1
  cases shape with
  | sort => exact apart (UniverseObservation.entered generated scope) (toSpecPath path)

theorem right_fixed (map : SortMorphism t target U τ) : τ right = right := by
  rw [right,product,map.map_forallE,map.map_sort,map.map_sort]

variable (more : Grows (admitted eqNew) t)
    (map : SortMorphism t target U τ) (generated : Generation target .safe)
    (apart : SortsApart target U)
include more map generated apart

theorem no_minor : ¬ Revision.Derives target U .safe (mapCtx τ context) (τ term) value right := by
  have typ := map.map_derives (premise (U := U) (Γ := []) more)
  rw [map.map_sort] at typ
  have scope : Entered .introduced U (NameCoverage.Active target) target .safe (mapCtx τ context) :=
    .formed .initial typ
  exact fun eq => minor_has_no_product generated apart scope eq.symm

theorem preserves_difference (valid : t.Valid) (stable : Stable t) : τ term ≠ value := by
  intro erase
  have converted := map.map_derives (typed more valid stable U)
  rw [right_fixed map,erase] at converted
  apply no_minor more map generated apart
  rw [erase]
  exact converted

theorem source_difference : ¬ Revision.Derives t U .safe context term value right := by
  intro erased
  have converted := map.map_derives erased
  rw [right_fixed map,value,map.map_sort] at converted
  exact no_minor more map generated apart converted

omit generated apart in
theorem no_inert_erasure (valid : t.Valid) (stable : Stable t) (model : PropStructTheory target) :
    τ term ≠ value :=
  preserves_difference more map (UniverseObservation.generation model)
    (fun {_ _ _ _} => InertShapeInversion.propStruct_sort_forallE_false model) valid stable

end Transport

open BranchSchedule
open IndependentSignatures (headers)

theorem header_erasure {xs : List Command} {large : Bool} (good : ordered [] xs = true)
    (used : Entry.standard .equality ∈ published xs) {U : Nat} {τ : Expr → Expr}
    (map : SortMorphism (finalTheory large xs) (headers (finalTheory large xs)) U τ) :
    τ Transport.term ≠ Transport.value :=
  Transport.no_inert_erasure (equality_extension large good used) map (library large good).2.1.valid
    (stable large good) (header_model large good)

end EqualityRecursion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
