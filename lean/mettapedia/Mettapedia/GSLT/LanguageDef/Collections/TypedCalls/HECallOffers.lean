module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.OrderedHEBoundary
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessRecursiveStrategy

/-!
# Ordered HE expression alternatives

The first successful applicability witness commits the function branch.
Only on exhaustion may a viable tuple type put a tuple fallback ahead of
the application diagnostics. This is the dispatch stage, not a replacement
for the existing argument, body and return judgments.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECallOffers

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.Spec.Eval (SelectedTypePolicy)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (CallOffer)
open Mettapedia.Languages.MeTTa.HE.Spec.Type (FunctionTypeRel)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.OrderedBoundary
open FirstSuccessRecursiveStrategy (Selection readPolicy readPolicy_none_iff select select_success_first)

def tupleAllowed (types : List Atom) : Bool := types.any fun candidate => (readPolicy candidate).isNone

theorem tupleAllowed_iff (types : List Atom) :
    tupleAllowed types = true ↔
      ∃ candidate ∈ types, ¬∃ domains range, FunctionTypeRel candidate domains range := by
  simp only [tupleAllowed, List.any_eq_true, Option.isNone_iff_eq_none, readPolicy_none_iff]

def withTuple {Witness : Type} (types : List Atom) (diagnostics : List (Atom × Witness)) :
    List (CallOffer Witness) :=
  (if tupleAllowed types then [.tuple] else []) ++ diagnostics.map (fun (error, witness) => .diagnostic error witness)

def selectedOrExhausted (types : List Atom) (before : Bindings) : Selection → List (CallOffer Bindings)
  | .selected policy frames => (frames.take 1).map (CallOffer.invoke policy)
  | .exhausted errors _ => withTuple types (errors.map (·, before))

structure Request where
  expression : Atom
  expected : Atom
  bindings : Bindings
  types : List Atom

def sourceOffers (space : Space) (fuel : Nat) (call : Request) : List (CallOffer Bindings) :=
  selectedOrExhausted call.types call.bindings
    (select space call.expression call.expected call.bindings fuel call.types)

/-- A function success commits before tuple fallback is considered. Later
arrow or binding witnesses never duplicate the function offer. -/
theorem first_success_commits (space : Space) (fuel : Nat) (call : Request)
    {candidate : Atom} {later : List Atom} (types : call.types = candidate :: later)
    {policy : SelectedTypePolicy} {first : Bindings} {remainder : List Bindings}
    (parsed : readPolicy candidate = some policy)
    (checked : checkIfFunctionTypeIsApplicable call.expression candidate call.expected space call.bindings fuel =
      .inr (first :: remainder)) :
    sourceOffers space fuel call = [.invoke policy first] := by
  unfold sourceOffers
  rw [types, select_success_first later parsed checked]
  rfl

/-- Publication happens after the ordered alternatives have completed. A
failure in one offer does not veto a success from another. The branch body
retains its actual argument/return protocol. -/
def dispatchBoundary (space : Space) (fuel : Nat) : Boundary Request (CallOffer Bindings) ResultPair ResultPair where
  early := fun _ => []
  enter := sourceOffers space fuel
  leave := fun _ reply => [reply]
  select := HEReturns.keep

theorem exhausted_publication (space : Space) (fuel : Nat) (call : Request)
    (errors : List Atom) (execute : CallOffer Bindings → ResultSet)
    (exhausted : ∃ didSeeType, select space call.expression call.expected call.bindings fuel call.types =
      .exhausted errors didSeeType) (canUseTuple : tupleAllowed call.types = true) :
    (dispatchBoundary space fuel).run execute call =
      HEReturns.keep (execute .tuple ++ errors.flatMap (fun error => execute (.diagnostic error call.bindings))) := by
  obtain ⟨_, exhausted⟩ := exhausted
  simp [Boundary.run, dispatchBoundary, sourceOffers, selectedOrExhausted, withTuple, exhausted, canUseTuple,
    List.flatMap_map, Function.comp_def]

namespace Examples

open Mettapedia.GSLT.LanguageDef.Collections.HECorrespondence.Interpreter (apply arrow symbol typed)
open HEReturns.Controls (num)

inductive Event where
  | tuple
  | invokesAt (range : Atom)
  | reported (fault : Atom)
  deriving DecidableEq

def event : CallOffer Bindings → Event
  | .tuple => .tuple
  | .invoke signature _ => .invokesAt signature.returnType
  | .diagnostic fault _ => .reported fault

def input : Atom := apply "pick" [num 1]
def held : Atom := arrow [symbol "Number", Atom.atomType]
def evaluated : Atom := arrow [symbol "Number", Atom.undefinedType]

def bodyTypes : Space := Space.ofList [typed "pick" held, typed "pick" evaluated, typed "pick" (symbol "Data")]

def request : Request := ⟨input, Atom.undefinedType, Bindings.empty, getAtomTypes bodyTypes (symbol "pick")⟩

theorem a_viable_tuple_does_not_override_the_first_arrow :
    tupleAllowed request.types = true ∧
      (sourceOffers bodyTypes 24 request).map event = [.invokesAt Atom.atomType] := by
  decide +kernel

theorem the_tuple_precedes_diagnostics_only_after_exhaustion :
    let expression := apply "pick" []
    let error := mkError expression .incorrectNumberOfArguments
    (sourceOffers bodyTypes 24 {request with expression}).map event = [.tuple, .reported error, .reported error] := by
  decide +kernel

def everyArrow (space : Space) (fuel : Nat) (call : Request) : List (CallOffer Bindings) :=
  call.types.flatMap fun candidate =>
    match select space call.expression call.expected call.bindings fuel [candidate] with
    | .selected policy frames => frames.map (CallOffer.invoke policy)
    | .exhausted _ _ => []

theorem taking_every_arrow_would_add_an_invocation :
    (everyArrow bodyTypes 24 request).map event = [.invokesAt Atom.atomType, .invokesAt Atom.undefinedType] ∧
      (everyArrow bodyTypes 24 request).map event ≠ (sourceOffers bodyTypes 24 request).map event := by
  decide +kernel

end Examples

#print axioms tupleAllowed_iff
#print axioms first_success_commits
#print axioms exhausted_publication
#print axioms Examples.a_viable_tuple_does_not_override_the_first_arrow
#print axioms Examples.the_tuple_precedes_diagnostics_only_after_exhaustion
#print axioms Examples.taking_every_arrow_would_add_an_invocation

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HECallOffers
