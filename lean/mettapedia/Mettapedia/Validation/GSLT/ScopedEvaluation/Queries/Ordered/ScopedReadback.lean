module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedPremises
public import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.History
public import Mettapedia.GSLT.Control.LocalStrategyOccurrences
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Queries.Ordered.GuestDepth

/-! # Addressed readback of scoped Transform replies

The source path supplies the declaration occurrence. Its witness supplies
the ordered captures, including their local binders. A wire reply agrees
only when both the result and those captures read back along that path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedReadback

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy.Occurrences (Path readAddress readAddress_sound)
open EvaluationLocalWords (Program)
open GuestDepth (Receipt readScopedAnswer)

/-- Reconstruct the receipt using the source declaration's capture
inventory. Captures used under a rule's own binders carry abstractions. -/
def captureKey (language : LanguageDef.Source) : Witness → Option Pattern
  | .rule ordinal bindings premises => do
    let rule ← language.rewrites[ordinal]?
    let plan ← (Source.ScopedPremises.compile language rule).toOption
    guard (premises.length == plan.calls.length)
    let captures ← plan.origin.captures.mapM fun capture => do
      let body ← bindings.lookup capture.name
      return capture.context.foldl (fun body _ => .lambda none body) body.eraseBinderMetadata
    let replies ← premises.attach.zipIdx.mapM fun (child,index) => do
      let .step call ← plan.calls[index]? | none
      match _read : child.val with
      | .premiseStep proof .. =>
        let visible ← captureKey language proof
        return .apply "PcPremise" [call.context.foldl (fun body _ => .lambda none body) visible]
      | _ => none
    return .apply s!"PcProof{ordinal}" (captures ++ replies)
  | _ => none
termination_by witness => sizeOf witness
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  rw [_read] at smaller
  simp at smaller
  simp_wf
  omega

structure Checked (p : Program) (mode : String) (start : Pattern) (address : List Nat)
    (rawValue rawHistory : Pattern) where
  value : Pattern
  receipt : Receipt
  sourceValue : Pattern
  witnesses : List Witness
  path : Path p.interface mode (.search (.eval (kind := mode) start .nil)) address witnesses
    (.search (.ret sourceValue .nil))
  decoded : readScopedAnswer p .outer rawValue rawHistory = .ok (value,receipt)
  sameValue : sourceValue.eraseBinderMetadata = value
  sameCaptures : witnesses.mapM (captureKey p.presentation) = some receipt.occurrences

/-- A replayed native receipt is a typed history report when its address
lies below the certified publication cut. -/
theorem Checked.reports {p : Program} {mode : String} {start : Pattern} {address : List Nat}
    {rawValue rawHistory : Pattern} (checked : Checked p mode start address rawValue rawHistory)
    {cut : WithTop Control.LocalStrategy.Occurrences.Rank}
    (before : (Control.LocalStrategy.Occurrences.rank address : WithTop _) < cut) :
    ∃ history : Quiver.Path
        (⟨.search (.eval (kind := mode) start .nil)⟩ : History.Vertex p.interface mode)
        ⟨.search (.ret checked.sourceValue .nil)⟩,
      (History.atCut _ cut).Reports history (address,checked.witnesses,checked.sourceValue) :=
  (History.reports_at_cut cut).mpr ⟨checked.path,before⟩

/-- The checker reads the addressed source path and compares its result
and witnesses to the reclosed private return. -/
def verify (p : Program) (mode : String) (start : Pattern) (allowance : Nat)
    (address : List Nat) (rawValue rawHistory : Pattern) : Except String (Checked p mode start address rawValue rawHistory) :=
  match decoded : readScopedAnswer p .outer rawValue rawHistory with
  | .error reason => .error reason
  | .ok (value,receipt) =>
    match traced : readAddress p.interface allowance (.search (.eval (kind := mode) start .nil)) address with
    | none => .error "the source does not return at this address within the transition allowance"
    | some (witnesses,sourceValue) =>
      if equal : sourceValue.eraseBinderMetadata = value then
        if captures : witnesses.mapM (captureKey p.presentation) = some receipt.occurrences then
          .ok ⟨value,receipt,sourceValue,witnesses,readAddress_sound traced,decoded,equal,captures⟩
        else .error "the scoped receipt differs from the captures of the addressed source path"
      else .error "the returned term differs from the value of the addressed source path"

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.ScopedReadback
