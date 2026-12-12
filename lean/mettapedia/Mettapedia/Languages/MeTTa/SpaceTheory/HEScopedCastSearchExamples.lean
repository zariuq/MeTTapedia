module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedAtomPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECastPresentationPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedAtomPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices

/-!
# Independent cast reads and coherent contextual output

The source can choose a different unused suffix on its renewal query. The
successful raw pair and the actual annotated output still have a common
family witness. The executable catalogue keeps all bounded cast outputs,
including choices sharing a variable with a prior publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.RuntimeRefinement (renameTypeVars applyTypeValuation TypeBindingSatisfied)
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Spec.Type.Presentation.Exact (TypeCandidateAlphaVariantRel)
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Match.Merge (semanticLoopFree_single_assignment)
open RecursiveTasks.Contextual (Continuation)
open HEAtomEntry (Request Reply)
open HEAtomCatalogue (Catalogue entry)
open HECheckedCastPort (lookupScope)
open HECoherentEquationReplay (nameFence)
open HESnapshotExamples (World code)
open ScopedInvocationSupport (boundedLookup)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)

protected def subject : Atom := .symbol "datum"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (subject)
protected def wanted : Atom := .var "wanted"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (wanted)
protected def number : Atom := .symbol "Number"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (number)
protected def pair (name : String) : Atom := .expression [.symbol "Pair", .var name, .var name]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (pair)
protected def declared (type : Atom) : Atom := .expression [.symbol ":", subject, type]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (declared)
protected def rawSpace : Space := ⟨[declared number, declared (pair "template")]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (rawSpace)
protected def original := Entry.Value.ofAtom subject
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (original)
protected def observed := invocationTypeScope [] [] subject wanted Frame.empty.bindings
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (observed)
protected def types (name : String) := [number, pair name]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (types)

section CompoundRecords

open Spec.Match.Merge (MatchRel MergeRel MergeConstraintsRel Constraint equalityGroundedSemantic
  hasLoop_eq_false_iff_semanticLoopFree)

protected def patternType : Atom := .expression [.var "left", .var "right"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (patternType)
protected def concreteType : Atom := .expression [.symbol "A", .symbol "B"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (concreteType)
private def firstRecord := Bindings.empty.assign "left" (.symbol "A")
private def secondRecord := Bindings.empty.assign "right" (.symbol "B")
private def forwardRecord := firstRecord.assign "right" (.symbol "B")
private def reverseRecord := secondRecord.assign "left" (.symbol "A")

private theorem compare_compound : MatchRel equalityGroundedSemantic patternType concreteType forwardRecord := by
  have first : MatchRel equalityGroundedSemantic (.var "left") (.symbol "A") firstRecord :=
    .varNonVar rfl ((hasLoop_eq_false_iff_semanticLoopFree (bindings := firstRecord)).mp (by decide +kernel))
  have second : MatchRel equalityGroundedSemantic (.var "right") (.symbol "B") secondRecord :=
    .varNonVar rfl ((hasLoop_eq_false_iff_semanticLoopFree (bindings := secondRecord)).mp (by decide +kernel))
  have start : MergeRel equalityGroundedSemantic Bindings.empty firstRecord firstRecord :=
    .mk (.refl _) (.value (.fresh rfl) .nil)
  have finish : MergeRel equalityGroundedSemantic firstRecord secondRecord forwardRecord :=
    .mk (.refl _) (.value (.fresh rfl) .nil)
  exact .expression (.cons first start (.cons second finish .nil))
    ((hasLoop_eq_false_iff_semanticLoopFree (bindings := forwardRecord)).mp (by decide +kernel))

private theorem type_comparison_records : TypeMatchRel patternType concreteType Bindings.empty forwardRecord ∧
    TypeMatchRel patternType concreteType Bindings.empty reverseRecord := by
  have forward : MergeRel equalityGroundedSemantic Bindings.empty forwardRecord forwardRecord :=
    .mk (.refl _) (.value (.fresh rfl) (.value (.fresh rfl) .nil))
  have backward : MergeRel equalityGroundedSemantic Bindings.empty forwardRecord reverseRecord :=
    .mk (List.Perm.swap (Constraint.value "left" (.symbol "A")) (Constraint.value "right" (.symbol "B")) [])
      (.value (.fresh rfl) (.value (.fresh rfl) .nil))
  constructor <;> apply TypeMatchRel.structural (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) compare_compound
  · exact forward
  · exact backward

/-- Distinct orderings are real source records, not a proof-irrelevance
artifact. An exact typed catalogue cannot require a unique raw comparison. -/
theorem compound_comparison_is_not_single_valued :
    IsEmpty (CheckedTypeComparison.Decision patternType concreteType Bindings.empty) := by
  have differs : forwardRecord ≠ reverseRecord := by decide +kernel
  refine ⟨fun reported => ?_⟩
  cases reported with
  | mismatch no => exact no _ type_comparison_records.1
  | success _ _ only _ => exact differs ((only _ type_comparison_records.1).trans (only _ type_comparison_records.2).symm)

private def examples : Option (List (Sum Atom Bindings)) :=
  (CheckedTypeChoices.check .unmarked Frame.empty patternType concreteType 24 32).map
    (fun table => table.values.map (Sum.map id Frame.bindings))

#guard examples.map (fun found => found.length == 2 && found.contains (.inr forwardRecord) && found.contains (.inr reverseRecord)) == some true

private def picked (record : Bindings) (depth : Nat := 24) : Option Bindings :=
  (CheckedTypeChoices.select .unmarked Frame.empty patternType concreteType depth 32 record).map (fun frame => frame.val.bindings)

#guard picked forwardRecord == some forwardRecord
#guard picked reverseRecord == some reverseRecord
#guard picked forwardRecord 0 == none
#guard picked (forwardRecord.addEquality "left" "left") == none

private def paired : Option Nat :=
  (CheckedTypeChoices.inferred .unmarked Frame.empty patternType [concreteType, concreteType] 24 32).map (fun ready => ready.values.length)

#guard paired == some 4

private def constructorTerm (symbol name : String) : Atom := .expression [.symbol symbol, .var name]

private def rawNext (policy : Policy) : Option (Nat × Nat × Nat) := do
  let first := Bindings.empty.assign "x" (constructorTerm "F" "y")
  let initial ← CheckedTypeChoices.select policy Frame.empty (.var "x") (constructorTerm "F" "y") 12 32 first
  let next ← CheckedTypeChoices.compare policy.matching initial.val (.var "y") (constructorTerm "G" "x") 12 32
  let frames ← CheckedTypeChoices.check policy initial.val (.var "y") (constructorTerm "G" "x") 12 32
  return (next.permitted.values.length, next.modeled.values.length, frames.values.length)

-- The raw merge can make a cyclic presentation but cannot renew a frame.
-- It has a raw match, so the raw policy cannot emit a mismatch either.
#guard rawNext { Policy.unmarked with matching := .raw } == some (1, 0, 0)
#guard rawNext { Policy.unmarked with matching := .finite } == some (0, 0, 1)

end CompoundRecords

private theorem read_types (name : String) (fresh : name ≠ "wanted") :
    scopedLookup observed rawSpace Frame.empty.bindings subject wanted (types name) := by
  let names := Equiv.swap "template" name
  have move : names "template" = name := Equiv.swap_apply_left _ _
  refine ⟨[number, pair "template"], .symbolKnown (.hit (.hit .nil)) (by simp),
    .cons ⟨id, fun _ _ h => h, by simp only [number, renameTypeVars],
      by simp [number, typeVars]⟩ (.cons ?_ (.nil _))⟩
  refine ⟨names, names.injective, ?_, ?_⟩
  · simp only [pair, renameTypeVars, List.map_cons, List.map_nil, move]
  · intro old used
    have same : old = "template" := by simpa [pair, typeVars, typeVarsList] using used
    simp [same, move, fresh, observed, invocationTypeScope, number, wanted, subject,
      Frame.empty, Bindings.empty, specBindingVars, typeVars, typeVarsList]

protected def learned := Bindings.empty.assign "wanted" number
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples (learned)

private theorem comparison : TypeMatchRel wanted number Frame.empty.bindings learned := by
  apply TypeMatchRel.structural (by intro h; cases h) (by intro h; cases h)
    (by decide) (by decide)
  · exact .varNonVar rfl (semanticLoopFree_single_assignment (by intro seen; cases seen))
  · exact .mk (List.Perm.refl _) (.value (.fresh rfl) .nil)

private theorem modelled : ∃ valuation, TypeBindingSatisfied valuation learned := by
  refine ⟨fun name => if name = "wanted" then number else Atom.var name, ?_, ?_⟩
  · intro key value evidence
    have pairEq := List.mem_singleton.mp (show (key, value) ∈ [("wanted", number)] from evidence)
    cases pairEq
    simp [number, applyTypeValuation]
  · intro _ _ evidence
    cases evidence

/-- The source can really select one type family and renew with another.
The proof recovers the same annotated result via the one-family witness. -/
theorem independent_source_reads :
    ∃ frame, frame.bindings = learned ∧
      TypeCastBatchRel rawSpace subject wanted Frame.empty.bindings [(subject, learned)]
        (lookup := CheckedCastChoices.onlyFamily (scopedLookup observed rawSpace) (types "raw"))
        (matching := Policy.unmarked.matching.Rel) ∧
      CastResultRel .unmarked (CheckedCastChoices.onlyFamily (scopedLookup observed rawSpace) (types "renewed"))
        Frame.empty original wanted (subject, learned) (castResult original subject frame) ∧
      types "raw" ≠ types "renewed" ∧
      ∃ chosen, CheckedCastChoices.Batch rawSpace .unmarked
        (CheckedCastChoices.onlyFamily (scopedLookup observed rawSpace) chosen)
        Frame.empty original wanted [castResult original subject frame] := by
  let lookup := scopedLookup observed rawSpace
  let first := CheckedCastChoices.onlyFamily lookup (types "raw")
  let second := CheckedCastChoices.onlyFamily lookup (types "renewed")
  have rawRead : first Frame.empty.bindings subject wanted (types "raw") :=
    ⟨read_types "raw" (by decide), rfl⟩
  have secondRead : second Frame.empty.bindings subject wanted (types "renewed") :=
    ⟨read_types "renewed" (by decide), rfl⟩
  have raw : TypeCastBatchRel rawSpace subject wanted Frame.empty.bindings [(subject, learned)]
      (lookup := first) (matching := Policy.unmarked.matching.Rel) :=
    .success (earlierTypes := []) rawRead rfl (by simp) comparison
  obtain ⟨frame, binds, returns⟩ :=
    Frame.CastRenewRel.of_modelled_source_match (policy := .unmarked) (earlier := []) (actual := number)
      Frame.empty secondRead rfl (by simp) comparison modelled
  have answer : CastResultRel .unmarked second Frame.empty original wanted (subject, learned)
      (castResult original subject frame) := by
    refine ⟨by rw [raw_castResult, binds], ?_, rfl⟩
    change Frame.CastRenewRel .unmarked second original.erase wanted Frame.empty frame
    simpa only [original, Entry.Value.erase_ofAtom] using returns
  have unboundedRaw : TypeCastBatchRel rawSpace original.erase wanted Frame.empty.bindings [(subject, learned)]
      (lookup := lookup) (matching := Policy.unmarked.matching.Rel) := by
    rw [original, Entry.Value.erase_ofAtom]
    exact raw.change_lookup (fun _ belongs => belongs.1)
  have unboundedAnswer : CastResultRel .unmarked lookup Frame.empty original wanted (subject, learned)
      (castResult original subject frame) := answer.change_lookup (fun _ _ _ _ belongs => belongs.1)
  obtain ⟨chosen, _, selection, exactResult⟩ := CheckedCastChoices.batch_witness unboundedRaw
    (List.Forall₂.cons unboundedAnswer .nil)
  exact ⟨frame, binds, raw, answer, by simp [types, pair], chosen, _, selection, exactResult⟩

private def world (inventory : List Atom) : World := (fun localSpace => if localSpace then inventory else [], [])
private def openWorld := world [declared (pair "schema"), declared (pair "suffix")]
private def failureWorld := world [declared number, declared number]
protected def env : WorldEnvironment Bool World :=
  {HESnapshotExamples.env with arguments := .historical, lookup := scopedLookup}
private def startFrame : Frame := Spec.Eval.Completed.Controls.heldFrame
private def request (expected : Atom) : Request := ⟨[], [], original, expected, startFrame⟩
private def openRequest := request wanted
private def badRequest := request (.symbol "Bool")
private def alphabet := ["parked", "new", "other"]

private def withChoice (name : String) : Reply → Bool
  | .cast [(value, returned)] =>
    value.erase == subject && returned.bindings.lookup "wanted" == some (pair name) &&
      (returned.read .ready (.var "x")).status == .held
  | _ => false

private def bounded := compileOn alphabet Examples.env.arguments (Examples.env.view openWorld true) .ready openRequest 24

#guard bounded.map (fun compiled => compiled.replies.any (withChoice "parked") &&
  compiled.replies.any (withChoice "new")) == some true
#guard (compileOn alphabet Examples.env.arguments (Examples.env.view openWorld true) .ready openRequest 0).isNone
#guard (compileOn [] Examples.env.arguments (Examples.env.view openWorld true) .ready openRequest 24).map
  (fun compiled => compiled.replies.isEmpty) == some true

private def diagnostic := mkError subject (.badType (.symbol "Bool") number)

#guard (compileOn alphabet Examples.env.arguments (Examples.env.view failureWorld true) .ready badRequest 0).map
  (fun compiled => match compiled.replies with
    | [.cast [first, second]] =>
      first.1.erase == diagnostic && second.1.erase == diagnostic &&
      first.2.bindings == startFrame.bindings && second.2.bindings == startFrame.bindings
    | _ => false) == some true

private def older : List Continuation := [.tupleTail (.var "parked")]
private def earlier : Result := (.var "parked", Frame.empty)
private def entered := entry openWorld true openRequest older [] [earlier]
private def retained := nameFence entered [[earlier], [earlier]] ["parked"]
private def allOffers := compile retained Examples.env.arguments (Examples.env.view openWorld true) .ready openRequest 24

private def runs (catalogue : Catalogue Examples.env.arguments (Examples.env.view openWorld true) .ready openRequest
    (boundedLookup (castAlphabet retained (Examples.env.view openWorld true) .ready openRequest)) .cast) : Bool :=
  match catalogue.replies with
  | [] => false
  | first :: _ =>
    let service := Rows.answers (portPoints (offers code Examples.env rfl .ready openRequest openWorld true catalogue))
    let before := HEAtomOnTransform.requestAtom code openRequest openWorld true older [] [earlier]
    let after := HEAtomOnTransform.outcomeAtom code .ready openRequest first openWorld true older [] [earlier]
    let packet := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
      512 (fun _ => true) [.publish] (.run 1 (MachineReports.single before))
    match packet.rest with
    | .run 0 store => packet.todo.isEmpty && store.occurrences.map Prod.snd == [after]
    | _ => false

#guard allOffers.map (fun compiled => compiled.replies.any (withChoice "parked") && runs compiled) == some true

open HEScopedAtomPort (Prepared prepare)
open HEFocused (Parent)

private def syntaxRequest (status : Entry.Status) : Request :=
  ⟨[], [], .expression status [.symbol "unevaluated"], number, Frame.empty⟩

private def action {retained : List String} {profile : CheckedInvocationSelection.Profile} {space : Space}
    {p : Policy} {request : Request} : Prepared retained profile space p request → Entry.Action
  | .delivery _ => .deliver
  | .casting _ => .cast
  | .application _ => .interpret

/- The same stored expression is not readmitted under reuse once held.
The delivered value needs no matching allowance; active syntax still reaches
the ordinary application catalogue. -/
#guard (prepare [] .historical ⟨[]⟩ .ready (syntaxRequest .held) 0).map action == some .deliver
#guard (prepare [] .historical ⟨[]⟩ .ready (syntaxRequest .active) 0).map action == some .interpret
#guard (prepare [] .historical ⟨[]⟩ .unmarked (syntaxRequest .held) 0).map action == some .interpret
#guard (prepare [] .historical ⟨[]⟩ .ready
  ⟨[], [], .var "free", number, Frame.empty⟩ 0).map action == some .deliver

private def parent : List (Parent Bool) := [⟨false, []⟩]
private def start := entry openWorld true openRequest [] parent [earlier]
private def window := nameFence start [[earlier], [earlier]] ["parked"]

private def castsThroughParent
    (compiled : Prepared window .historical (Examples.env.view openWorld true) .ready openRequest) : Bool :=
  match compiled with
  | .casting catalogue =>
    match catalogue.replies with
    | .cast [value] :: _ =>
      let service := Rows.answers (portPoints
        (HEScopedAtomPort.offers code Examples.env .historical rfl rfl .ready openRequest openWorld true compiled))
      let cursor := FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules
      let initial := HEControlOnTransform.encodeFocus code start
      let final := HEControlOnTransform.encodeFocus code ⟨openWorld, false, .returning [], [], [], [earlier, value]⟩
      let run := FiringSchedule.follow cursor 512 (fun _ => true) [.publish, .publish, .publish]
        (.run 3 (MachineReports.single initial))
      match run.rest with
      | .run 0 store =>
        run.todo.isEmpty && run.effects.length == 3 && store.occurrences.map Prod.snd == [final]
      | _ => false
    | _ => false
  | _ => false

#guard (prepare window .historical (Examples.env.view openWorld true) .ready openRequest 24).map castsThroughParent == some true

private def reversed := Spec.Eval.Completed.Controls.representedAliasFrame
private def repeatedEdges : Bindings := ⟨[], [("x", "y"), ("x", "y")]⟩
private theorem repeatedAgrees : BindingSourceAgreement reversed.bindings repeatedEdges := by
  constructor
  · intro model
    simp [reversed, Spec.Eval.Completed.Controls.representedAliasFrame,
      Spec.Eval.Completed.Controls.representedAliasBindings, repeatedEdges, TypeBindingSatisfied, eq_comm]
  · intro name
    simp [reversed, Spec.Eval.Completed.Controls.representedAliasFrame,
      Spec.Eval.Completed.Controls.representedAliasBindings, repeatedEdges, specBindingVars, or_comm]
    tauto

private def repeatedFrame := reversed.represent repeatedEdges repeatedAgrees

/- Both scans use raw matching. The ordered query selects the first Number
occurrence, learns the demand binding, and returns through a saved parent. -/
private def throughRepresentation (activation : Frame) (expected : Atom) (allowance : Nat) : Option (List Result) := do
  let request : Request := ⟨[], [], original, expected, activation⟩
  let source := HEAtomCatalogue.entry failureWorld true request [] parent [earlier]
  let retained := nameFence source [[earlier]] ["parked"]
  let catalogue ← compile retained Examples.env.arguments (Examples.env.view failureWorld true) .ready request allowance
  let [.cast results] := catalogue.replies | none
  let service := Rows.answers (portPoints (offers code Examples.env rfl .ready request failureWorld true catalogue))
  let final := HEControlOnTransform.encodeFocus code ⟨failureWorld, false, .returning [], [], [], earlier :: results⟩
  let steps := 2 + results.length
  let run := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
    1024 (fun _ => true) (List.replicate steps .publish) (.run steps (MachineReports.single (HEControlOnTransform.encodeFocus code source)))
  match run.rest with
  | .run 0 store => if run.todo.isEmpty && store.occurrences.map Prod.snd == [final] then some results else none
  | _ => none

private def compareRepresentations (expected : Atom) (count : Nat) (learned : Bool) : Option Bool := do
  let first ← throughRepresentation reversed expected 24
  let second ← throughRepresentation repeatedFrame expected 24
  let present := fun (result : Result) => ContextualData.resultData (result.1, FramePresentation.canonical result.2)
  return first.length == count && second.length == count && first.map present == second.map present &&
    first.map ContextualData.resultData != second.map ContextualData.resultData &&
    second.all (fun result => (result.2.read .ready (.var "x")).erase == .var "y" &&
      ((result.2.read .ready (.var "wanted")).erase == number) == learned)

#guard compareRepresentations wanted 1 true == some true
#guard compareRepresentations (.symbol "Bool") 2 false == some true
#guard (throughRepresentation repeatedFrame wanted 0).isNone

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedCastPort.Examples
