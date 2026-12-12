module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECheckedApplicationPort
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
# Scoped application with an open declaration and two inferred occurrences

The function's fresh domain variable is shared by its two applicable frames.
Each type occurrence has its own variables inside the operand's query. The
legal first occurrence can share a name with a past publication; the
invocation's type query does not otherwise protect that publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied renameTypeVars applyTypeValuation)
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Spec.Type.Presentation.Exact (TypeCandidateAlphaVariantRel)
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Match.Merge (semanticLoopFree_single_assignment)
open CheckedInvocationSelection (Profile)
open ScopedInvocationSupport (boundedLookup forget_bound)
open ScopedTypeCatalogue (lookup lookup_iff)
open RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace)

protected def resultType : Atom := .symbol "R"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (resultType)
protected def headAtom : Atom := .symbol "apply-type"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (headAtom)
protected def operandAtom : Atom := .symbol "input"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (operandAtom)
protected def form := Atom.expression [headAtom, operandAtom]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (form)
protected def arrow (name : String) : Atom := .expression [.symbol "->", .var name, resultType]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (arrow)
protected def repeated (name : String) : Atom := .expression [.symbol "Pair", .var name, .var name]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (repeated)
protected def writeType (subject type : Atom) : Atom := .expression [.symbol ":", subject, type]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (writeType)

protected def space : Space := ⟨[
  writeType headAtom (arrow "schemaDomain"),
  writeType operandAtom (repeated "schemaElement"),
  writeType operandAtom (repeated "anotherElement")
]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (space)

protected def names := ["domain", "parked", "new"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (names)
protected def homeScope := invocationTypeScope [] [] form resultType Frame.empty.bindings
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (homeScope)
protected def domain := Atom.var "domain"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (domain)
private def types := [repeated "parked", repeated "new"]
private def selected : SelectedTypePolicy := ⟨arrow "domain", [domain], resultType, rfl⟩
private def homeLookup := boundedLookup names homeScope space

private theorem pair_variant (original destination : String) (avoid : List String) (fresh : destination ∉ avoid) :
    TypeCandidateAlphaVariantRel avoid (repeated original) (repeated destination) := by
  let rename := Equiv.swap original destination
  have moved : rename original = destination := Equiv.swap_apply_left _ _
  refine ⟨rename, rename.injective, ?_, ?_⟩
  · simp only [repeated, renameTypeVars, List.map_cons, List.map_nil, moved]
  · intro name member
    have same : name = original := by simpa [repeated, typeVars, typeVarsList] using member
    rwa [same, moved]

private theorem selectedQuery : homeLookup Frame.empty.bindings headAtom Atom.undefinedType [selected.functionType] := by
  let rename := Equiv.swap "schemaDomain" "domain"
  have moved : rename "schemaDomain" = "domain" := Equiv.swap_apply_left _ _
  refine ⟨⟨[arrow "schemaDomain"], .symbolKnown (.hit (.skip (by simp [writeType, operandAtom])
    (.skip (by simp [writeType, operandAtom]) .nil))) (by simp), .cons ?_ (.nil _)⟩, ?_⟩
  · refine ⟨rename, rename.injective, ?_, ?_⟩
    · simp only [selected, arrow, resultType, renameTypeVars, List.map_cons, List.map_nil, moved]
    · intro name appears
      have same : name = "schemaDomain" := by simpa [arrow, resultType, typeVars, typeVarsList] using appears
      simp [same, moved, homeScope, invocationTypeScope, Frame.empty, specBindingVars,
        typeVarsList, typeVars, form, headAtom, operandAtom, resultType, Atom.undefinedType, Bindings.empty]
  · intro name appears
    simp [selected, arrow, resultType, names, typeVarsList, typeVars] at appears ⊢
    exact Or.inl appears

private theorem fresh_parked :
    "parked" ∉ invocationTypeScope homeScope [] operandAtom domain Frame.empty.bindings := by
  simp [homeScope, invocationTypeScope, Frame.empty, specBindingVars, typeVarsList, typeVars,
    form, headAtom, operandAtom, resultType, domain, Bindings.empty]

private theorem fresh_new :
    "new" ∉ invocationTypeScope homeScope [] operandAtom domain Frame.empty.bindings ++ typeVars (repeated "parked") := by
  simp [homeScope, invocationTypeScope, Frame.empty, specBindingVars, typeVarsList, typeVars,
    form, headAtom, operandAtom, resultType, domain, Bindings.empty, repeated]

private theorem inferredQuery : homeLookup Frame.empty.bindings operandAtom domain types := by
  refine ⟨⟨_, .symbolKnown (.skip (by simp [writeType, headAtom]) (.hit (.hit .nil))) (by simp),
    .cons (pair_variant "schemaElement" "parked" _ fresh_parked)
      (.cons (pair_variant "anotherElement" "new" _ fresh_new) (.nil _))⟩, ?_⟩
  intro name appears
  simp [types, repeated, names, typeVarsList, typeVars] at appears ⊢
  exact Or.inr appears

/-- One variable used twice inside the same stored type stays shared, but two
annotation occurrences in the same lookup cannot use the same fresh names. -/
theorem within_one_query_disjoint :
    [repeated "parked", repeated "parked"] ∉ lookup names homeScope space Frame.empty.bindings operandAtom domain := by
  intro found
  obtain ⟨⟨_, _, variants⟩, _⟩ := (lookup_iff ..).mp found
  cases variants with
  | cons _ tail =>
    cases tail with
    | cons duplicate _ =>
      exact duplicate.target_vars_fresh "parked" (by simp [repeated, typeVars, typeVarsList])
        (List.mem_append_right _ (by simp [repeated, typeVars, typeVarsList]))

theorem local_domain_cannot_be_reused :
    [repeated "domain", repeated "new"] ∉ lookup names homeScope space Frame.empty.bindings operandAtom domain := by
  intro found
  obtain ⟨⟨_, _, variants⟩, _⟩ := (lookup_iff ..).mp found
  exact variants.target_vars_fresh "domain" (by simp [repeated, typeVars, typeVarsList])
    (by simp [invocationTypeScope, operandAtom, domain, typeVarsList, typeVars])

#guard (lookup names homeScope space Frame.empty.bindings headAtom Atom.undefinedType).contains [selected.functionType]
#guard (lookup names homeScope space Frame.empty.bindings operandAtom domain).contains types
#guard !(lookup names homeScope space Frame.empty.bindings operandAtom domain).contains [repeated "parked", repeated "parked"]
#guard !(lookup names homeScope space Frame.empty.bindings operandAtom domain).contains [repeated "domain", repeated "new"]

protected abbrev Selection (view : CastLookup) (outcome : InvocationSelection) :=
  Profile.historical.service.selection space view .unmarked [] [] form headAtom resultType Frame.empty outcome
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (Selection)

private theorem selectionOf {checks returned : List (Sum Atom Frame)}
    (operand : List.Forall₂ (TypeCheckRel .unmarked domain Frame.empty) types checks)
    (returns : List.Forall₂ (fun frame check => TypeCheckRel .unmarked resultType frame resultType check)
      (checkedFrames checks) returned)
    (nonempty : checkedFrames returned ≠ []) :
    Selection (boundedLookup names) (.selected selected (checkedFrames returned)) := by
  let errors := (checkedFailures checks).map (fun actual => mkError form (.badArgType 1 domain actual))
  have inferred : ArgumentChecksRel space homeLookup .unmarked form operandAtom domain 1
      [Frame.empty] (checkedFrames checks) errors := by
    simpa only [errors, List.append_nil] using
      ArgumentChecksRel.cons (space := space) (expression := form) (position := 1)
        inferredQuery operand ArgumentChecksRel.nil
  have application : ApplicationChecksRel space homeLookup .unmarked form resultType selected Frame.empty
      (checkedFrames returned)
      (errors ++ (checkedFailures returned).map fun actual => mkError form (.badType resultType actual)) :=
    .checked rfl (by simpa only [List.append_nil, selected] using ApplicabilityArgumentsRel.cons inferred .nil) returns
  exact ⟨[selected.functionType], selectedQuery, .selected application nonempty⟩

/-- Feed two actual finite-query choices to the checked operand and return
comparisons. This fixture supplies its queries explicitly, not a search
over all application choices. -/
private def checked : Option { answer : InvocationSelection // Selection (boundedLookup names) answer } := do
  let compare ← CheckedTypeChecks.inferred .unmarked Frame.empty domain 24 types
  let frames := checkedFrames compare.result
  let returns ← CheckedTypeChecks.returned .unmarked resultType resultType 0 frames
  if produced : checkedFrames returns.result ≠ [] then
    return ⟨.selected selected (checkedFrames returns.result), selectionOf compare.sound returns.sound produced⟩
  else none

private def framesHaveSeparateTypes (answer : InvocationSelection) : Bool :=
  match answer with
  | .selected signature [first, second] =>
    signature.functionType == arrow "domain" &&
      first.bindings.lookup "domain" == some (repeated "parked") &&
      second.bindings.lookup "domain" == some (repeated "new")
  | _ => false

#guard (checked.map (fun selected => framesHaveSeparateTypes selected.val)) == some true

open HESnapshotExamples (World code)
open HECheckedApplicationPort (selectionReply)
open HEAtomOnTransform (branchOf)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints)

private def sender : WorldEnvironment Bool World :=
  { HESnapshotExamples.env with arguments := .historical, lookup := scopedLookup }

private def world : World := (fun present => if present then space.atoms else [], [])
private def headValue := Entry.Value.ofAtom headAtom
private def operands := [Entry.Value.ofAtom operandAtom]
private def request : HEAtomEntry.Request :=
  ⟨[], [], .expression .active (headValue :: operands), resultType, Frame.empty⟩

private theorem readRequest : request.read .unmarked = .expression .active (headValue :: operands) := by
  simp only [request, HEAtomEntry.Request.read, Frame.read_empty]

private theorem requestShape : request.expression .unmarked headValue operands :=
  ⟨.active, readRequest⟩

private theorem erasedRequest : (request.read .unmarked).erase = form := by
  rw [readRequest]
  simp only [Entry.Value.erase, List.map_cons, List.map_nil, operands, headValue, Entry.Value.erase_ofAtom, form]

private theorem activeRequest : request.action .unmarked .interpret := by
  rw [HEAtomEntry.Request.action, erasedRequest, readRequest, Entry.Value.status]
  change Entry.Rel .reinterpret .active form resultType .interpret
  exact .expression (by simp [headAtom, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    (by decide +kernel) (.inl rfl)

private def point (chosen : { answer : InvocationSelection // Selection (boundedLookup names) answer }) :
    Offer (HEControlOnTransform.operations code sender .unmarked) :=
  let reply := selectionReply headValue operands chosen.val
  let branch := branchOf reply
  { port := branch.port
    arguments := HEAtomOnTransform.arguments code branch request world true
    reply := HEAtomOnTransform.replyData .unmarked request reply
    allowed := by
      have source := forget_bound .historical chosen.property
      have here : sender.arguments.selection (sender.view world true) sender.lookup .unmarked
          request.live request.scope (request.read .unmarked).erase headValue.erase request.expected request.frame chosen.val := by
        rw [erasedRequest, headValue, Entry.Value.erase_ofAtom]
        exact source
      have allowed : HEAtomEntry.Licensed sender.arguments (sender.view world true) sender.lookup .unmarked request reply := by
        dsimp only [reply]
        cases chosen with
        | mk outcome checked =>
          cases outcome with
          | selected _ _ => exact ⟨activeRequest, requestShape, here⟩
          | exhausted _ otherwise =>
            cases otherwise <;> exact ⟨activeRequest, requestShape, here⟩
      have operation := (HEAtomOnTransform.operation_exact code sender .unmarked branch request world true _).mpr
        ⟨reply, rfl, allowed, rfl⟩
      generalize branch = actual at operation ⊢
      cases actual <;> exact operation }

private def machineFires (chosen : { answer : InvocationSelection // Selection (boundedLookup names) answer }) : Bool :=
  let stack : List RecursiveTasks.Contextual.Continuation := [.tupleTail (.var "parked")]
  let emitted : List Result := [(.var "parked", Frame.empty)]
  let entered := HEAtomOnTransform.requestAtom code request world true stack [] emitted
  let expected := HEAtomOnTransform.outcomeAtom code .unmarked request
    (selectionReply headValue operands chosen.val) world true stack [] emitted
  let service := Rows.answers (portPoints [point chosen])
  let followed := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
    512 (fun _ => true) [.publish] (.run 1 (MachineReports.single entered))
  match followed.rest with
  | .run 0 next => followed.todo.isEmpty && next.occurrences.map Prod.snd == [expected]
  | _ => false

#guard checked.map machineFires == some true

protected def earlier : Result := (.var "parked", Frame.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (earlier)
protected def history : Trace Result := [[earlier], [earlier]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples (history)
protected def before : WorldConfiguration Unit Unit :=
  ⟨(), (), .work (.atom [] [] (Entry.Value.ofAtom form) resultType Frame.empty),
    [.tupleTail (.var "parked")], [earlier]⟩

private theorem accepts (name : String) (fresh : name ≠ "domain") :
    ∃ frame, TypeCheckRel .unmarked domain Frame.empty (repeated name) (.inr frame) := by
  let output := Bindings.empty.assign "domain" (repeated name)
  have matched : TypeMatchRel domain (repeated name) Frame.empty.bindings output := by
    apply TypeMatchRel.structural (by intro e; cases e) (by intro e; cases e)
      (by intro e; cases e) (by intro e; cases e)
    · refine .varNonVar rfl (semanticLoopFree_single_assignment ?_)
      intro found
      have inside := Spec.Eval.Steps.atomOccurs_mem_typeVars found
      have capture : ("domain" : String) = name := by simpa [repeated, typeVars, typeVarsList] using inside
      exact fresh capture.symm
    · exact .mk (List.Perm.refl _) (.value (.fresh rfl) .nil)
  have model : ∃ valuation, TypeBindingSatisfied valuation output := by
    let valuation := fun key : String => if key = "domain" then repeated name else Atom.var key
    refine ⟨valuation, ?_, ?_⟩
    · intro key value present
      have same := List.mem_singleton.mp
        (show (key, value) ∈ [("domain", repeated name)] from present)
      cases same
      simp [valuation, repeated, applyTypeValuation, fresh]
    · intro key value present
      cases present
  obtain ⟨frame, _, advanced⟩ := Frame.TypeRenewRel.of_modelled_match (policy := .unmarked) Frame.empty matched model
  exact ⟨frame, .accepted advanced⟩

private theorem returnsAt (frame : Frame) : TypeCheckRel .unmarked resultType frame resultType (.inr frame) := by
  apply TypeCheckRel.accepted (Frame.TypeRenewRel.unchanged (frame.preserved_type_match _ ?_))
  exact (FirstSuccessSourceApplicability.closed_type_match_iff resultType resultType frame.bindings frame.bindings
    rfl rfl).mpr ⟨by simp [FirstSuccessSourceApplicability.ClosedTypeFits], rfl⟩

/-- There is a real source selection in this open example. The finite
representation keeps the same parked frame and both prior publications. -/
theorem finite_choices_keep_history :
    ∃ answer, Selection scopedLookup answer ∧ ∃ p : Equiv.Perm String,
      p "parked" = "parked" ∧
      HEWorldStepRenaming.configuration p (Equiv.refl Unit) Examples.before = Examples.before ∧
      HEWorldStepRenaming.renameTrace p history = history ∧
      Selection (boundedLookup (ScopedInvocationSupport.alphabet
        (fixedNames ["parked"] Examples.before history space [] [] headAtom [operandAtom] resultType Frame.empty)
        space headAtom [operandAtom])) (answer.rename p) := by
  obtain ⟨first, hasFirst⟩ := accepts "parked" (by decide)
  obtain ⟨second, hasSecond⟩ := accepts "new" (by decide)
  let comparisons : List (Sum Atom Frame) := [.inr first, .inr second]
  have admitted : List.Forall₂ (TypeCheckRel .unmarked domain Frame.empty) types comparisons :=
    .cons hasFirst (.cons hasSecond .nil)
  have finished : List.Forall₂ (fun frame check => TypeCheckRel .unmarked resultType frame resultType check)
      (checkedFrames comparisons) comparisons := by
    simpa only [comparisons, checkedFrames, List.filterMap_cons, List.filterMap_nil] using
      (show List.Forall₂ (fun frame check => TypeCheckRel .unmarked resultType frame resultType check)
        [first, second] [.inr first, .inr second] from .cons (returnsAt first) (.cons (returnsAt second) .nil))
  have run := selectionOf admitted finished (by simp [comparisons, checkedFrames])
  have source : Selection scopedLookup (.selected selected (checkedFrames comparisons)) := forget_bound .historical run
  obtain ⟨p, fixed, context, prior, runs⟩ := represents .historical space .unmarked [] [] headAtom [operandAtom]
    resultType Frame.empty ["parked"] Examples.before history source
  exact ⟨_, source, p, fixed _ (by simp), context, prior, runs⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEScopedInvocationOrbits.Examples
