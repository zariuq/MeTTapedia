module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentationPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
# Independent scoped choices from identical incoming frames

Two copies of a closed argument type leave two equal incoming frames.
Each frame asks exactly the same question about the next, open operand.
The choices can be equal or different across these two query occurrences.
Both answers must reach the same authored application rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open CheckedInvocationSelection (Profile)
open ScopedInvocationSupport (boundedLookup)
open HEAtomCatalogue (Catalogue entry)
open HEAtomEntry (Request Reply)
open HECoherentEquationReplay (nameFence)
open HESnapshotExamples (World code)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)

private def arrow (name : String) : Atom :=
  .expression [.symbol "->", .symbol "K", .var name, .symbol "R"]
private def pairType (name : String) : Atom := .expression [.symbol "Pair", .var name, .var name]
private def declared (target : String) (type : Atom) : Atom := .expression [.symbol ":", .symbol target, type]

private def program : World :=
  (fun localSpace => if localSpace then [
    declared "f" (arrow "domain"),
    declared "closed" (.symbol "K"), declared "closed" (.symbol "K"),
    declared "opened" (pairType "element")
  ] else [], [])

private def world : WorldEnvironment Bool World :=
  { HESnapshotExamples.env with arguments := .historical, lookup := scopedLookup }

private def request : Request :=
  ⟨[], [], .expression .active [.symbol "f", .symbol "closed", .symbol "opened"], .symbol "R", Frame.empty⟩

private def scopes := ["domain", "a", "b"]
private def examined (allowance : Nat) :=
  compileOn scopes .historical (world.view program true) .unmarked request allowance

private def finiteExamined (allowance : Nat) :=
  compileOn scopes .historical (world.view program true)
    (InvocationPresentation.finitePolicy .unmarked) request allowance

private def chose (formal first second : String) : Reply → Bool
  | .selected _ _ signature [a, b] =>
    signature.functionType == arrow formal &&
      a.bindings.lookup formal == some (pairType first) &&
      b.bindings.lookup formal == some (pairType second)
  | _ => false

private def fourIndependent
    (catalogue : Catalogue world.arguments (world.view program true) .unmarked request (boundedLookup scopes)) : Bool :=
  [("a", "a"), ("a", "b"), ("b", "a"), ("b", "b")].all (fun keys =>
    catalogue.replies.any (chose "domain" keys.1 keys.2))

#guard (examined 24).map fourIndependent == some true

-- Only the certification policy changed, not the ordered executable replies.
#guard (examined 24).map (fun checked => checked.replies.map (HEAtomOnTransform.replyData .unmarked request)) ==
  (finiteExamined 24).map (fun checked => checked.replies.map (HEAtomOnTransform.replyData .unmarked request))

/- At zero budget the reachable unification is unproved, not rejected. An
alphabet admitting no operator instance is instead a checked empty cover. -/
#guard (examined 0).isNone
#guard (finiteExamined 0).isNone
#guard (compileOn [] .historical (world.view program true) .unmarked request 24).map
  (fun checked => checked.replies.isEmpty) == some true

private def older : List Continuation := [.tupleTail (.var "a")]
private def earlier : Result := (.var "a", Frame.empty)
private def entered := entry program true request older [] [earlier]
private def retained := nameFence entered [[earlier], [earlier]] ["a"]
private def allOffers := compile retained .historical (world.view program true) .unmarked request 24

private def runs (catalogue : Catalogue world.arguments (world.view program true) .unmarked request
    (boundedLookup (invocationAlphabet retained (world.view program true) .unmarked request))) : Bool :=
  match catalogue.replies with
  | [] => false
  | first :: _ =>
    let service := Rows.answers (portPoints (offers code world .historical rfl rfl .unmarked request program true catalogue))
    let initial := HEAtomOnTransform.requestAtom code request program true older [] [earlier]
    let target := HEAtomOnTransform.outcomeAtom code .unmarked request first program true older [] [earlier]
    let packet := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
      512 (fun _ => true) [.publish] (.run 1 (MachineReports.single initial))
    match packet.rest with
    | .run 0 store => packet.todo.isEmpty && store.occurrences.map Prod.snd == [target]
    | _ => false

#guard allOffers.map (fun checked =>
  checked.replies.any (chose "domain" "a" "a") &&
    checked.replies.any (chose "domain" "a" "element")) == some true
#guard allOffers.map runs == some true

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedApplicationPort.Examples
