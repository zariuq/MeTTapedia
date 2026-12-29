module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UniverseObservationModel
public import Mettapedia.Logic.TierZero.Adequacy.EliminationInversion

/-!
# Finite-shape models for natural recursion and proof records

The observations are shared by two different interpretations.
The first interprets the equations of the large natural recursor.
The second treats ranked constants as inert and retains projections
from structures with proposition-valued fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatShapeLogRel
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

namespace UniverseObservation

open NatWeakHead (natTheory)
open InertShapeInversion (InertLE InertFits InertCtx PropStructTheory)
open TypeGeneration (Generation)

theorem natural_rules : Graph LE_Interp where
  lower _ _ _ _ := LE_InterpGen.mono
  raise _ _ _ _ := LE_InterpGen.mono_l
  sort _ _ := .sort (TShape.le_refl _)
  bound _ _ _ := LE_InterpGen.sort_le
  input _ _ _ _ := LE_Interp.inst_iff.mp
  single _ _ _ _ _ _ _ := LE_InterpGen.forallE_single
  head _ _ _ _ := LE_InterpGen.forallE_shape_cases0
  next _ _ _ _ _ := LE_InterpGen.forallE_shape_casesS
  openProduct _ _ _ _ _ _ := LE_InterpGen.forallE_inv'

def natural (U : Nat) (P : Name → Prop) : Model LE_Interp natTheory U .safe P where
  fits := Valuation.Fits
  rules := natural_rules
  start _ ctx := (EliminationInversion.largeNat_entered_to_natCtx ctx).fits
  bind _ _ _ _ _ fit a x := fit.cdecl a x
  define _ _ _ _ fit v := fit.ldecl (fun h => v h)
  sound _ _ _ _ _ d _ fit := LE_Interp.sound d fit

theorem inert_rules : Graph InertLE where
  lower _ _ _ _ := InertLE.mono
  raise _ _ _ _ := InertLE.mono_l
  sort _ _ := .sort (TShape.le_refl _)
  bound _ _ _ := InertLE.sort_le
  input _ _ _ _ := InertLE.inst_iff.mp
  single _ _ _ _ _ _ _ := InertLE.forallE_single
  head _ _ _ _ := InertLE.forallE_shape_cases0
  next _ _ _ _ _ := InertLE.forallE_shape_casesS
  openProduct _ _ _ _ _ _ := InertLE.forallE_inv'

variable {t : Theory} {U : Nat} {P : Name → Prop} {Γ : List LocalDecl}

theorem generation (ht : PropStructTheory t) : Generation t .safe where
  closed := ht.closed
  types := {
    products := ht.products
    constant := fun ⦃_ _⦄ hit safe ⦃_ _⦄ wf size => ht.constant_formed hit safe wf size
    rule := fun ⦃_⦄ law => (ht.no_equations _ law).elim }
  exposed := {
    definition := by
      intro _ _ _ hit _ found
      rw [ht.no_delta hit] at found
      cases found
    rule := fun ⦃_⦄ law => (ht.no_equations _ law).elim }

theorem entered (ok : Generation t .safe) (ctx : Entered .introduced U P t .safe Γ) : InertCtx t U Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at ctx
  induction ctx with
  | initial => exact .nil
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .cdecl ih ty
  | inhabited before term ih =>
    obtain ⟨_,ty⟩ := TypeFormation.regular ok.closed ok.types (eq.symm ▸ before) term
    exact .cdecl ih ty
  | domain before fn ih =>
    have inside := TypeFormation.entered ok.closed ok.types (eq.symm ▸ before)
    have formed := TypeFormation.validity ok.closed ok.types fn inside
    obtain ⟨_,ty⟩ := (TypeFormation.product ok.closed ok.types inside formed).1
    exact .cdecl ih ty
  | defined before term ih =>
    obtain ⟨_,ty⟩ := TypeFormation.regular ok.closed ok.types (eq.symm ▸ before) term
    exact .ldecl ih ty term

def proofRecords (ht : PropStructTheory t) (U : Nat) (P : Name → Prop) : Model InertLE t U .safe P where
  fits := InertFits
  rules := inert_rules
  start _ ctx := (entered (generation ht) ctx).fits ht
  bind _ _ _ _ _ fit a x := fit.cdecl a x
  define _ _ _ _ fit v := fit.ldecl (fun h => v h)
  sound _ _ _ _ ctx d _ fit :=
    InertLE.sound ht d (ReadbackContexts.levels (fun _ => ht.closed) ctx) fit

end UniverseObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
