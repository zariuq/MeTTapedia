module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-! Ordered selection, refusal, and an exact application firing. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open CheckedInvocationSelection (Profile)
open HEAtomCatalogue (Catalogue)
open HEAtomEntry (Request Reply)
open HESnapshotExamples (World env code)
open HEControlOnTransform (rules)
open HEAtomOnTransform (branchOf)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FiringSchedule (follow)
open Rows (answers matcher)
open FinitePortQueries (portPoints)
open MachineReports (single)

private def dataType : Atom := .symbol "D"
private def otherType : Atom := .symbol "Other"
private def resultType : Atom := .symbol "R"
private def f : Atom := .symbol "f"
private def item : Atom := .symbol "item"
private def goodArrow : Atom := .expression [.symbol "->", dataType, resultType]
private def wrongArity : Atom := .expression [.symbol "->", resultType]
private def type (subject signature : Atom) : Atom := .expression [.symbol ":", subject, signature]
private def program (atoms : List Atom) : World := (fun localSpace => if localSpace then atoms else [], [])
private def call (operator operand : Atom) : Request :=
  ⟨[], [], Entry.Value.ofAtom (.expression [operator, operand]), resultType, Frame.empty⟩

private def historical := {env with arguments := Profile.historical.service}
private def request := call f item
private def good := program [type f wrongArity, type f goodArrow, type item dataType, type item dataType]
private def noMatch := program [type f goodArrow, type item otherType, type item otherType]

private def provided (world : World) (r : Request) (profile : Profile) :=
  compile profile (env.view world true) .unmarked r 24

private def fired {world : World} {r : Request}
    (catalogue : Catalogue historical.arguments (env.view world true) .unmarked r) (reply : Reply) : Bool :=
  let offers := catalogue.offersAt code historical .unmarked r world true rfl (branchOf reply)
  let entered := HEAtomOnTransform.requestAtom code r world true [] [] []
  let target := HEAtomOnTransform.outcomeAtom code .unmarked r reply world true [] [] []
  let trace := follow (FiringCursor.ordinary matcher (answers (portPoints offers)) rules) 512 (fun _ => true)
    [.publish] (.run 1 (single entered))
  match trace.rest with
  | .run 0 store => trace.todo.isEmpty && store.occurrences.map Prod.snd == [target]
  | _ => false

private def keepsTwo (catalogue : Catalogue historical.arguments (env.view good true) .unmarked request) : Bool :=
  match catalogue.replies with
  | [reply@(.selected _ _ signature found)] =>
    signature.functionType == goodArrow && found.length == 2 && fired catalogue reply
  | _ => false

#guard ((provided good request .historical).map keepsTwo) == some true

private def keepsFailedCopies
    (catalogue : Catalogue historical.arguments (env.view noMatch true) .unmarked request) : Bool :=
  match catalogue.replies with
  | [reply@(.failed _ _ errors)] =>
    let diagnostic := mkError (.expression [f, item]) (.badArgType 1 dataType otherType)
    errors == [diagnostic, diagnostic] && fired catalogue reply
  | _ => false

#guard ((provided noMatch request .historical).map keepsFailedCopies) == some true

private def heldOperand : Atom := .expression [.symbol "unevaluated"]
private def openType : Atom := .expression [.symbol "List", .var "element"]
private def kindArrow : Atom := .expression [.symbol "->", Atom.expressionType, resultType]
private def holdWorld := program [type f kindArrow, type heldOperand openType]
private def heldRequest := call f heldOperand

/- The structurally admitted operand is passed as syntax. The historical
profile compares the operand's open type with `Expression`; the comparison has
no unifier, so the call fails with a bad argument type. -/
#guard ((provided holdWorld heldRequest .historical).map (fun catalogue =>
  match catalogue.replies with
  | [.failed _ [operand] [.expression [.symbol "Error", _,
      .expression [.symbol "BadArgType", _, formal, actual]]]] =>
    operand.erase == heldOperand && formal == Atom.expressionType && actual == openType
  | _ => false)) == some true
#guard ((provided holdWorld heldRequest .kind).map (fun catalogue =>
  match catalogue.replies with
  | [.selected _ [operand] signature frames] =>
    operand.erase == heldOperand && signature.functionType == kindArrow && frames.length == 1
  | _ => false)) == some true

private def unknown := program []
private def twoControlPaths
    (catalogue : Catalogue historical.arguments (env.view unknown true) .unmarked request) : Bool :=
  match catalogue.replies with
  | [one@(.tuple _ _), two@(.fallback _ _ [])] => fired catalogue one && fired catalogue two
  | _ => false

#guard ((provided unknown request .historical).map twoControlPaths) == some true

/- An unsuccessful computation budget is different from a proved type
mismatch, even when the comparison has already selected a binding. -/
#guard (CheckedTypeChecks.check .unmarked Frame.empty (.var "wanted") openType 0).isNone
#guard ((CheckedTypeChecks.check .unmarked Frame.empty (.var "wanted") openType 12).map (fun point =>
  match point.result with
  | .inr frame => frame.bindings.lookup "wanted" == some openType
  | .inl _ => false)) == some true
#guard ((CheckedTypeChecks.check .unmarked Frame.empty dataType otherType 0).map (fun point =>
  checkedFailures [point.result] == [otherType])) == some true

end Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort.Examples
