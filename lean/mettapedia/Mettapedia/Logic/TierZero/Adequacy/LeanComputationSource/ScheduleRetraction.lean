module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleJoin

/-!
# Reading a schedule by eliminating its computation rules

The reference theory of the whole schedule supplies generation.
For type inversion it suffices to retract the theory onto another
one with known shape laws. If the target keeps the declarations
and drops all computation rules, its ranks can be obtained from
independently ordered components.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InertShapeInversion (PropStructTheory)
open InversionTransfer (ConservativeRetraction)
open IndependentSignatures (headers)
open TypeGeneration (ProofRecords ShapeLaws)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

variable {xs ys zs : List Command} {large : Bool} {U : Nat}
    {u : Theory} {τ : Expr → Expr} {P : Name → Prop}

theorem header_records (large : Bool) (good : ordered [] xs = true) :
    ProofRecords (headers (finalTheory large xs)) :=
  (equivalence_only large good).proof_records

theorem SpineConditions.of_retraction (good : ordered [] xs = true)
    (ret : ConservativeRetraction (finalTheory large xs) u U τ)
    (laws : ShapeLaws u U .safe P) : SpineConditions large xs U :=
  .of_shape_laws (P := P) good (.pullback ret (generation large good) laws)

theorem SpineConditions.of_headers (good : ordered [] xs = true)
    (ret : ConservativeRetraction (finalTheory large xs) (headers (finalTheory large xs)) U τ)
    (ranked : PropStructTheory (headers (finalTheory large xs))) :
    SpineConditions large xs U :=
  .of_retraction good ret (.records ranked (header_records large good) U (exportedNames xs))

theorem SpineConditions.of_parts
    (left : ordered [] xs = true) (right : ordered [] ys = true) (whole : ordered [] zs = true)
    (order : (published zs).Perm (published xs ++ published ys))
    (ret : ConservativeRetraction (finalTheory large zs) (headers (finalTheory large zs)) U τ)
    (first : PropStructTheory (headers (finalTheory large xs)))
    (second : PropStructTheory (headers (finalTheory large ys))) :
    SpineConditions large zs U :=
  .of_shape_laws (P := exportedNames zs) whole
    ((signature_join left right whole order large).headers.pullback first second
      (header_records large left) (header_records large right) ret (generation large whole))

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
