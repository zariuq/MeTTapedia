module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolTypes

/-!
# Symbolic applicability over live imports

The selected call consumes a complete operator family and a different
operand iterator. Both have witnessed reads of the same ordered imports.
The example below makes the distinction operational: eagerly completing
the operand would lose a compatible type reached before a later limit.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Spec.Eval Spec.Eval.Completed Spec.Type
open HEOrderedApplicability
open HEApplicabilityReadTransport (validatedInference)
open HEImportedSymbolTypes (Key inquiry callReadings)
open RetainedTypePayloads (ExternalView)

theorem validated_symbolic_reports {Context World Class : Type} [DecidableEq Class] {steps : Nat}
    (policy : Policy) (snapshots : Cut steps → HEImportedSymbolTypes.Snapshot)
    (classify : Key → Class) (version : Cut steps → Class → Nat)
    {earlier later : Cut steps}
    (discipline : IsVersioning (fun time => (snapshots time).read) classify version) (ordered : earlier ≤ later)
    (external : ExternalView) (fresh : String) (alpha : Atom → Atom → Bool) (probes : Nat)
    (env : WorldEnvironment Context World) (label : Context) (site : CallSite)
    (value : Entry.Value) (before after : World) (reports : List Result)
    (ran : WorldRun (fun scope _ => separateReadings policy
      (validatedInference (inquiry external fresh alpha probes scope .operator)
        (fun time => (snapshots time).read) classify version earlier later)
      (validatedInference (inquiry external fresh alpha probes scope .iterator)
        (fun time => (snapshots time).read) classify version earlier later)) env label site value before reports after) :
    WorldRun (fun scope _ => callReadings (snapshots later) policy external fresh alpha probes scope)
      env label site value before reports after :=
  HEApplicabilityReadTransport.reuse_separate_reports
    (fun scope => inquiry external fresh alpha probes scope .operator)
    (fun scope => inquiry external fresh alpha probes scope .iterator)
    (fun time => (snapshots time).read) classify version discipline ordered env label site value before after reports ran

namespace Examples

open HESubtypeDemands.Examples (a b c x subtype world)
open Spec.Match Spec.Match.Merge

def f : Atom := .symbol "f"
def range : Atom := .symbol "Output"
def arrow : SelectedTypePolicy := ⟨.expression [.symbol "->", b, range], [b], range, rfl⟩
def call : Atom := .expression [f, x]
def localSpace := Space.ofList [.expression [.symbol ":", f, arrow.functionType], .expression [.symbol ":", x, a]]
def imported (node : ModId) : Space := Space.ofList (if node = 7 then [subtype a b] else [subtype b c])
def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨localSpace, [7, 9]⟩, imported⟩, 1⟩
def ports := callReadings snapshot Policy.ready world "upper" (· == ·) 3 []
def wronglyEager : Readings Policy.ready := singletonReadings Policy.ready ports.operator
def diagnostic := HESubtypeDemands.depthError x 1
def limitReply := HESubtypeDemands.depthFailure x 1

theorem operator_reply : ports.operator Frame.empty.bindings f Atom.undefinedType [.type arrow.functionType] := by
  cbv

theorem iterator_reply : ports.infer Frame.empty.bindings x b [.type a, .type b, limitReply] := by
  cbv

theorem eager_operand_reply : wronglyEager.infer Frame.empty.bindings x b [limitReply] := by
  cbv

private theorem b_is_not_keeping_kind :
    ∀ kind, MetaTypeRel x kind → ¬ArgumentKindCut b kind := by
  intro _ kind
  cases kind
  exact ArgumentKindCut.not_of_ne (by decide) (by decide)

private theorem distinct_symbol_fails (left right : String) (different : left ≠ right)
    (leftDef : Atom.symbol left ≠ Atom.undefinedType) (leftAtom : Atom.symbol left ≠ Atom.atomType)
    (rightDef : Atom.symbol right ≠ Atom.undefinedType) (rightAtom : Atom.symbol right ≠ Atom.atomType) :
    TypeCheckRel Policy.ready (.symbol left) Frame.empty (.symbol right) (.inl (.symbol right)) := by
  apply TypeCheckRel.rejected
  intro _ matches_
  obtain ⟨_, ordinary, _⟩ := matches_.source.structural_of_nonWildcard
    leftDef leftAtom rightDef rightAtom
  cases ordinary with
  | symSym => exact different rfl

private theorem a_is_rejected : TypeCheckRel Policy.ready b Frame.empty a (.inl a) :=
  distinct_symbol_fails "B" "A" (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem b_is_checked : TypeCheckRel Policy.ready b Frame.empty b (.inr Frame.empty) := by
  have matched : TypeMatchRel b b Bindings.empty Bindings.empty := by
    apply TypeMatchRel.structural (matched := Bindings.empty) (by decide) (by decide) (by decide) (by decide)
    · exact .symSym _ semanticLoopFree_empty
    · exact .mk (by simp [constraints, Bindings.empty]) .nil
  exact .accepted (.unchanged (Frame.empty.preserved_type_match _ matched))

private theorem wildcard_demand_still_checks_range :
    TypeCheckRel Policy.ready range Frame.empty Atom.undefinedType (.inr Frame.empty) :=
  .accepted (.unchanged (Frame.empty.preserved_type_match _ (.undefinedRight _ _)))

theorem checked_call_can_commit_before_its_operand_limit :
    Plan ports call f Atom.undefinedType Frame.empty [.invoke arrow Frame.empty] := by
  have operand : Operand ports call x b 1 Frame.empty
      [.inl (argumentFailure Policy.ready call b a 1 Frame.empty), .inr Frame.empty, .inl (diagnostic, Frame.empty)] := by
    refine Operand.checked b_is_not_keeping_kind iterator_reply ?_
    refine CandidateChecks.typeRejected ⟨.inl a, a_is_rejected, rfl⟩ ?_
    refine CandidateChecks.typeAccepted (first := Frame.empty) (frames := []) ⟨.inr Frame.empty, b_is_checked, rfl⟩ ?_
    exact .inferredFailure .nil
  have returned : Arguments ports call Atom.undefinedType range 2 [] Frame.empty [.inr Frame.empty] :=
    .returnAccepted (first := Frame.empty) (frames := []) ⟨_, wildcard_demand_still_checks_range, rfl⟩
  refine .selected operator_reply (.selected (choices :=
    [.inl (argumentFailure Policy.ready call b a 1 Frame.empty), .inr Frame.empty, .inl (diagnostic, Frame.empty)]) ?_ rfl)
  refine .check (operator := f) (arguments := [x]) rfl rfl ?_
  exact .argument operand (.failure (.reached returned (.failure .nil)))

theorem eager_operand_would_publish_an_error_instead :
    Plan wronglyEager call f Atom.undefinedType Frame.empty [.diagnostic diagnostic Frame.empty] := by
  have operand : Operand wronglyEager call x b 1 Frame.empty [.inl (diagnostic, Frame.empty)] :=
    .checked b_is_not_keeping_kind eager_operand_reply (.inferredFailure .nil)
  have application : Application wronglyEager call Atom.undefinedType arrow Frame.empty
      [.inl (diagnostic, Frame.empty)] :=
    .check (operator := f) (arguments := [x]) rfl rfl (.argument operand (.failure .nil))
  exact Plan.exhausted (reads := wronglyEager) operator_reply rfl (.rejected application rfl .nil)

end Examples

#print axioms validated_symbolic_reports
#print axioms Examples.checked_call_can_commit_before_its_operand_limit
#print axioms Examples.eager_operand_would_publish_an_error_instead

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedSymbolApplicability
