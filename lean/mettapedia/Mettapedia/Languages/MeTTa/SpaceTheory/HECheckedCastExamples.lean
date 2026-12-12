module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECertifiedMachineTrace

/-! Run typed casts on the same condition, return and publication rules as other entered
HE requests. Both the type-family order and existing annotation marks are observable. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort.Examples

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval
open Spec.Eval.Completed (Frame Policy Result WorldEnvironment)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Rows (matcher answers)
open HESnapshotExamples (code env World)
open HEAtomEntry (Request)

private def knownType : Atom := .expression [.symbol "List", .symbol "Integer"]
private def parametric : Atom := .expression [.symbol "List", .var "x"]

private def supplied (types : List Atom) : World := (fun present => if present then types.map
    (fun type => .expression [.symbol ":", .symbol "datum", type]) else [], [])

def initialFrame : Frame := Spec.Eval.Completed.Controls.heldFrame
private def valueRequest (expected : Atom) : Request := ⟨[], ["x#0"], .symbol "datum", expected, initialFrame⟩
private def binds := valueRequest (.var "wanted")
private def failure := valueRequest (.symbol "Bool")

private def scopedEnv : WorldEnvironment Bool World := {env with lookup := Spec.Eval.Completed.scopedLookup}

private def literal (world : World) (request : Request) (allowance : Nat) :=
  compile env world true .ready request .literal rfl allowance

private def checkedScoped (world : World) (request : Request) (allowance : Nat) :=
  compile scopedEnv world true .ready request .withScope rfl allowance

private def certificate {service : WorldEnvironment Bool World} {world : World} {request : Request}
    (ready : Compiled service world true .ready request) : Bool :=
  let offered := [ready.offer code]
  let list := answers (FinitePortQueries.distinctPoints offered)
  let residual := SpecializedAsks.compile matcher list (fun _ => false) []
  let here : HEFocused.Focus Bool World := ⟨world, true, .work request.task, [], [], []⟩
  let start : Store Expr := ⟨[(0, HEControlOnTransform.encodeFocus code here)], 1⟩
  let returned := HEFocused.restore ⟨world, true, .returning [], [], [], ready.values⟩
  let quota := ready.values.length + 1
  let verified := HECertifiedMachineTrace.certifyTo service .ready code offered residual quota 64
    (List.replicate quota .publish) (fun _ => true) start (HEFocused.restore here) returned
      (by constructor <;> simp [start]) rfl rfl
  verified.isSome

private def checkedBinding (type : Atom) {service : WorldEnvironment Bool World} {world : World}
    (ready : Compiled service world true .ready binds) : Bool :=
  match ready.values with
  | [result] => result.1.erase == .symbol "datum" &&
      result.2.bindings.lookup "wanted" == some type &&
      (result.2.read .ready (.var "x")).status == .held
  | _ => false

#guard ((literal (supplied [knownType, .symbol "Bool"]) binds 12).map (checkedBinding knownType)) == some true
#guard ((literal (supplied [.symbol "Bool", knownType]) binds 12).map (checkedBinding (.symbol "Bool"))) == some true
#guard ((literal (supplied [knownType]) binds 12).map certificate) == some true
#guard ((literal (supplied [knownType]) binds 0).isNone)

private def expectedPrivate := getAtomTypesScoped (lookupScope .ready binds) (scopedEnv.view (supplied [parametric]) true)
    binds.frame.bindings (binds.read .ready).erase binds.expected

private def scopesPreserved (ready : Compiled scopedEnv (supplied [parametric]) true .ready binds) : Bool :=
  match expectedPrivate with
  | [instantiated] => !(instantiated == parametric) && checkedBinding instantiated ready && certificate ready
  | _ => false

#guard ((checkedScoped (supplied [parametric]) binds 12).map scopesPreserved) == some true

private def twoDiagnostics (ready : Compiled env (supplied [knownType, knownType]) true .ready failure) : Bool :=
  match ready.values with
  | [first, second] =>
    let diagnostic := mkError (.symbol "datum") (.badType (.symbol "Bool") knownType)
    first.1.erase == diagnostic && second.1.erase == diagnostic &&
      first.2.bindings == initialFrame.bindings && second.2.bindings == initialFrame.bindings && certificate ready
  | _ => false

#guard ((literal (supplied [knownType, knownType]) failure 12).map twoDiagnostics) == some true

/- The second candidate would succeed, but the open first comparison was not decided. -/
#guard ((literal (supplied [parametric, knownType]) (valueRequest knownType) 12).isNone)
#guard ((literal (supplied [knownType]) (valueRequest knownType) 12).isSome)

def deliveredByKind : Request := ⟨[], [], .var "x", Atom.expressionType, initialFrame⟩

#guard ((literal (supplied [knownType]) deliveredByKind 12).isNone)

theorem delivery_stays_out_of_cast : ¬ deliveredByKind.action .ready .cast := by
  intro stepped
  have delivery : deliveredByKind.action .ready .deliver := by
    unfold HEAtomEntry.Request.action HEAtomEntry.Request.read deliveredByKind initialFrame
    rw [Spec.Eval.Completed.Controls.held_variable_read]
    by_cases stopped : IsEmptyOrErrorRel Entry.Value.Controls.heldNested.erase
    · exact .stopped stopped
    · have shape : Entry.Value.Controls.heldNested.erase = .expression [.symbol "Outer", .expression [.symbol "Inner"]] := by
        simp [Entry.Value.Controls.heldNested, Entry.Value.erase]
      have metatype : MetaTypeRel Entry.Value.Controls.heldNested.erase Atom.expressionType := by
        rw [shape]
        exact .expression _
      exact .pass stopped metatype (.inr (.inl rfl))
  cases Entry.functional stepped delivery

end Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedCastPort.Examples
