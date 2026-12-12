module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChains
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenOutput

/-! Open guarded occurrences with genuinely shared variables, and a
metatype request whose bound and fresh modes differ. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChainControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named primitiveType)
open MainlineOpenTypeGuard MainlineOpenChains

def slot (value : TypeTerm) : TypeTerm := IndependentTypeOutput.row [named "slot", value]
def token (type : TypeTerm) : TypeTerm := IndependentTypeOutput.row [named "Token", type]
def seven : TypeTerm := .const (.number "7")
def bee : TypeTerm := .const (.string "bee")
def number : TypeTerm := named "Number"
def string : TypeTerm := named "String"

def annotations : List Annotation :=
  [⟨0, slot seven, token number⟩, ⟨1, slot seven, token number⟩, ⟨2, slot bee, token string⟩]

def word : List Bindings → Offers Bool
  | [] => .done
  | head :: tail => .answer head (word tail)

/-- The exercised source clauses are the open annotation relation and the
primitive literal relation. The example does not assume a list of prebuilt
bindings for either guard. -/
def getType : Query Unit Bool := fun _ _ subject expected =>
  match subject with
  | .const scalar =>
    match primitiveType scalar with
    | some actual => word ((unifyTotalStructural [(actual, expected)]).toList)
    | none => word (annotationRefinements annotations subject expected)
  | _ => word (annotationRefinements annotations subject expected)

def getMetatype : Query Unit Bool := MainlineBoundMetatype.query (fun _ name => name == "registered-op")

def entry : Chain := ⟨[.checked (token (.var 4)), .checked (.var 4)], .checked (.var 4)⟩
def firstOffers := (offers getType getMetatype () [] [.var 0] (slot (.var 0)) [entry]).answers
def firstGroups := groups firstOffers
def firstBranches := prepare [.var 0, slot (.var 0)] firstOffers

theorem a_guard_refines_the_previous_argument_and_keeps_later_types_correlated :
    firstGroups.map (fun group => (group.first.seen, group.members.length)) =
      [([seven, slot seven], 2), ([bee, slot bee], 1)] := by decide +kernel

theorem equal_guard_witnesses_are_not_extra_body_calls :
    firstBranches.map (fun branch => (branch.seen, branch.chains.length)) =
      [([seven, slot seven], 1), ([bee, slot bee], 1)] := by decide +kernel

def afterNumber := firstBranches.flatMap fun branch =>
  (offers getType getMetatype () [] branch.seen (.const (.number "9")) branch.chains).answers

theorem later_argument_uses_the_reached_type_not_a_fresh_type :
    afterNumber.map (fun result => (result.seen, specShape result.chain.range)) =
      [([seven, slot seven, .const (.number "9")], specShape (.checked number))] := by decide +kernel

theorem joining_the_representative_refines_the_original_caller :
    ((firstBranches.head?).bind (enter [.var 0, slot (.var 0)])).map
      (fun branch => branch.instantiation.applyTerm (slot (.var 0))) = some (slot seven) := by decide +kernel

def left : Candidate := ⟨[.var 10, .var 10], ⟨[], .checked (.var 10)⟩⟩
def right : Candidate := ⟨[.var 11, .var 11], ⟨[.checked (.var 20)], .checked (.var 11)⟩⟩
def unshared : Candidate := ⟨[.var 11, .var 12], right.chain⟩

theorem transport_moves_the_shared_variable_and_does_not_touch_private_names :
    (align left right).map (fun result => chainShape result.chain) =
      some (chainShape ⟨[.checked (.var 20)], .checked (.var 10)⟩) := by decide +kernel

theorem comparing_each_argument_alone_would_hide_lost_sharing :
    sameSeen left right = true ∧ sameSeen left unshared = false := by decide +kernel

/- A private variable happens to have the representative's variable name
before copying. Distinct occurrence scopes keep these identities separate. -/
def clash : Candidate := ⟨right.seen, ⟨[.checked (.var 10)], .checked (.var 11)⟩⟩

theorem copied_transport_preserves_private_correlation :
    (align (left.copy 1) (clash.copy 2)).map (fun result => chainShape result.chain) =
      some (chainShape ⟨[.checked (.var (Nat.pair 2 10))], .checked (.var (Nat.pair 1 10))⟩) := by decide +kernel

theorem transport_without_apart_copies_can_capture :
    (align left clash).map (fun result => chainShape result.chain) =
      some (chainShape ⟨[.checked (.var 10)], .checked (.var 10)⟩) := by decide +kernel

theorem a_checked_type_refined_to_Atom_does_not_become_held :
    heldAt [entry] 1 = false ∧
      heldAt [entry.map (fun _ => named "Atom")] 1 = false ∧
      heldAt [⟨[.atom, .atom], .atom⟩] 1 = true := by decide +kernel

theorem registered_symbol_infers_grounded_but_accepts_a_bound_symbol_request :
    ((getMetatype () [] (named "registered-op") (.var 3)).answers.map fun frame => frame.applyTerm (.var 3)) =
        [named "Grounded"] ∧
      (valueMatches getType getMetatype () [] (named "registered-op") (.checked (named "Symbol"))).answers.length = 1 := by
  decide +kernel

theorem unfinished_type_query_does_not_publish_a_metatype_result :
    (valueMatches (fun _ _ _ _ => .fault true) getMetatype () [] (named "registered-op")
      (.checked (named "Symbol"))).terminalFault = some true := rfl

def result : MainlineOpenOutput.Reply := ⟨slot (.var 0), [.var 0]⟩
def resultChain : Chain := ⟨[], .checked (token (.var 4))⟩

def twice : Trace (MainlineOpenOutput.Reply × Unit × List Chain) Bool Empty :=
  .answer (result, (), [resultChain]) (.answer (result, (), [resultChain]) .done)

/-- Two query proofs of the same result variant contribute one answer
for each body occurrence, while distinct body occurrences both survive. -/
theorem output_variants_are_grouped_only_within_each_occurrence :
    ((MainlineOpenOutput.publishEach getType getMetatype [resultChain] [] twice).answers.map
      MainlineOpenOutput.Reply.tuple) =
      [[slot seven, seven], [slot bee, bee], [slot seven, seven], [slot bee, bee]] := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenChainControls
