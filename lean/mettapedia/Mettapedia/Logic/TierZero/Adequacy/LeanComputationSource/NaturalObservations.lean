module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentSignatures
public import Mettapedia.Languages.Lean.Spec.NatIffInversion

/-!
# Universe observations beside the large natural recursor

A join with a ranked signature supplies the same interpretation
of natural terms as the natural theory alone. The extra signature
may enable projections from structures with proof fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open NatIffInversion
open Revision (Theory)
open InertShapeInversion (PropStructTheory)
open _root_.Lean (Name)

variable {a t : Theory}

theorem IndependentSignatures.Join.arithmetic (parts : IndependentSignatures.Join a NatWeakHead.natTheory t)
    (ranked : PropStructTheory a) : LargeNatPropStructTheory t :=
  largeNatPropStruct_of_join ranked parts.left parts.right parts.cover parts.apart parts.first parts.equations

namespace UniverseObservation

open TypeGeneration (Generation ProofRecords ShapeLaws)
open EliminationInversion (toSpecPath ofSpecPath)

def arithmetic (ht : LargeNatPropStructTheory t) (ok : Generation t .safe)
    (U : Nat) (P : Name → Prop) : Model LE_Interp t U .safe P where
  fits := Valuation.Fits
  rules := natural_rules
  start _ ctx := largeNatPropStruct_ctx_fits ht (entered ok ctx)
  bind _ _ _ _ _ fit a x := fit.cdecl a x
  define _ _ _ _ fit v := fit.ldecl (fun h => v h)
  sound _ _ _ _ ctx d _ fit := largeNatPropStruct_LE_Interp_sound ht d (ht.levelScope (entered ok ctx)) fit

theorem arithmetic_laws (ht : LargeNatPropStructTheory t) (ok : Generation t .safe)
    (proofs : ProofRecords t) (U : Nat) (P : Name → Prop) : ShapeLaws t U .safe P := by
  refine .observable ok proofs ⟨?_,?_⟩ ?_ (arithmetic ht ok U P).visibility
  · intro _ _ _ ctx path
    exact largeNatPropStruct_sort_inv ht (entered ok ctx) (toSpecPath path)
  · intro _ _ _ _ _ ctx path
    exact ofSpecPath (largeNatPropStruct_forallE_inv ht (entered ok ctx) (toSpecPath path)).2
  · intro _ _ _ _ _ ctx path
    exact ofSpecPath (largeNatPropStruct_forallE_inv ht (entered ok ctx) (toSpecPath path)).1

end UniverseObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
