import Mettapedia.Languages.MeTTa.PeTTa.DeclarationTypeCandidates
import Mettapedia.Languages.MeTTa.PeTTa.PartialApplicationExpansion

/-!
# Type evidence at a PeTTa call

These two corpus fragments concern the evidence carried by a call. The same
declaration can relate a compound subject to its type, and evidence already
selected for a supplied argument belongs to the returned partial value.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaVisibilityTypeControls

open Mettapedia.Logic.LP
open Mettapedia.Languages.MeTTa.PeTTa
open DeclarationTypeCandidates (Request compile)
open JointSchemeContracts (Coordinate guard)
open SchematicCallTyping (Scheme)

private abbrev sig : LPSignature where
  constants := String
  vars := Coordinate
  relationSymbols := Unit
  relationArity _ := 0
  functionSymbols := Bool
  functionArity _ := 1

private def number : Term sig := .const "Number"
private def typeA : Term sig := .const "A"
private def result (value : String) : Request sig :=
  ⟨.const value, [⟨0, .const value, number⟩]⟩

private def wrap (x : Term sig) : Term sig := .app false fun _ => x
private def wrapType (x : Term sig) : Term sig := .app true fun _ => x
private def shared : Term sig := .var (.scheme 0 0)
private def supplied : Term sig := .var (.observation 0)

private def wrapClaim (slot : Nat) (value : Term sig) : Request sig :=
  let declared := Term.var (σ := sig) (.scheme slot 0)
  ⟨wrap value, [⟨slot, wrap declared, wrapType declared⟩]⟩

private def sameWrap : List (Scheme sig) :=
  [⟨0, [.typed (wrapType shared), .typed (wrapType shared)], .typed number⟩,
   ⟨1, [.typed (.const "String"), .typed (.const "String")], .typed number⟩]

/-- The static compound declaration in typed_declarations_once has a
joint solution that sends the caller's unknown to good. It cannot license
bad under the same observations. There are no program edits in this check. -/
theorem same_wrap_binding :
    let inputs := [wrapClaim 3 supplied, wrapClaim 4 (.const "good")]
    let alternatives := compile sameWrap inputs (result "1")
    guard alternatives [(supplied, .const "good")] = true ∧
      guard alternatives [(supplied, .const "bad")] = false := by
  cbv

private def partScheme : List (Scheme sig) :=
  [⟨0, [.typed shared, .typed shared, .typed number], .typed number⟩]

private def mark : Request sig := ⟨.const "part-mark", [⟨0, .const "part-mark", typeA⟩]⟩
private def witness : Request sig := ⟨.const "part-witness", [⟨1, .const "part-witness", typeA⟩]⟩
private def absentMark : Request sig := { mark with declarations := [] }

private def anchoredPartial : PartialApplicationExpansion.Partial (Request sig) :=
  ⟨⟨.const "part-evidence-three", []⟩, [mark]⟩

/-- The type evidence captured with the first argument survives completion
after removal. Looking the same argument up again in the current program
instead rejects it. This is a distinction in the lifetime of evidence. -/
theorem partial_completion_retains_type_evidence :
    let supplied := [witness, result "0"]
    let kept := (PartialApplicationExpansion.expand anchoredPartial supplied).tail
    let reread := absentMark :: supplied
    guard (compile partScheme kept (result "9")) [] = true ∧
      guard (compile partScheme reread (result "9")) [] = false := by
  cbv

#print axioms same_wrap_binding
#print axioms partial_completion_retains_type_evidence

end Mettapedia.Languages.MeTTa.ContextualTransform.PeTTaVisibilityTypeControls
