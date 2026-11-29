import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison
import Mettapedia.Languages.MeTTa.HE.RawBindingReadout
import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
import Mettapedia.Languages.MeTTa.HE.FirstSuccessRecursiveStrategy

/-!
# A raw HE type cycle reached from an empty call frame

Each operand's type has its own private variable. Each standalone match
is acyclic. After the second merge the two arrow variables would need
to contain one another under constructors. The source still selects the
arrow. Nothing is gained by freshening the operands further.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeCycle

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (BindingFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Frame Policy TypeCheckRel)
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_typeBindingSatisfied)
open Spec.Match.Merge
open Spec.Type
open RuntimeRefinement (TypeBindingSatisfied applyTypeValuation renameTypeVars)

def unary (tag : String) (item : Atom) : Atom := .expression [.symbol tag, item]
def pair (left right : Atom) : Atom := .expression [.symbol "P", left, right]
def firstDomain : Atom := pair (.var "x") (.var "y")
def secondDomain : Atom := pair (.var "y") (.var "x")
def firstType : Atom := pair (unary "F" (.var "u")) (.var "u")
def secondType : Atom := pair (unary "G" (.var "v")) (.var "v")
def arrow : Atom := .expression [.symbol "->", firstDomain, secondDomain, Atom.atomType]
def call : Atom := .expression [.symbol "weave", .symbol "a", .symbol "b"]
def decl (subject : String) (type : Atom) : Atom := .expression [.symbol ":", .symbol subject, type]
def space : Space := Space.ofList [decl "weave" arrow, decl "a" firstType, decl "b" secondType]

private def record (x y privateName : String) (value : Atom) : Bindings :=
  (Bindings.empty.assign x value).addEquality y privateName

def firstRecord : Bindings := record "x" "y" "u" (unary "F" (.var "u"))
private def secondMatch : Bindings := record "y" "x" "v" (unary "G" (.var "v"))
def cyclic : Bindings := (firstRecord.assign "y" (unary "G" (.var "v"))).addEquality "x" "v"

private theorem pair_source (x y privateName tag : String)
    (licensed : let value := unary tag (.var privateName)
     let single := Bindings.empty.assign x value
     SemanticLoopFree single ∧ (single.addEquality y privateName).classValues y = [] ∧
       SemanticLoopFree (record x y privateName value)) :
    MatchRel equalityGroundedSemantic (pair (.var x) (.var y))
      (pair (unary tag (.var privateName)) (.var privateName)) (record x y privateName (unary tag (.var privateName))) := by
  let value := unary tag (.var privateName)
  let single := Bindings.empty.assign x value
  have one : MergeRel equalityGroundedSemantic Bindings.empty single single :=
    .mk (order := [.value x value]) (List.Perm.refl _) (.value (.fresh rfl) .nil)
  have two : MergeRel equalityGroundedSemantic single (Bindings.empty.addEquality y privateName)
      (record x y privateName value) :=
    .mk (order := [.equality y privateName]) (List.Perm.refl _) (.equality (.consistent licensed.2.1 (by simp [ValuesAgree])) .nil)
  exact .expression (.cons (.symSym "P" semanticLoopFree_empty) (.mk (.refl []) .nil)
    (.cons (.varNonVar rfl licensed.1) one
      (.cons (.varVar _ _ (semanticLoopFree_of_assignments_nil rfl)) two .nil))) licensed.2.2

private theorem merge_record (before : Bindings) (x y privateName : String) (value : Atom)
    (fresh : before.classValues x = [])
    (coherent : Bindings.valuesConsistent (((before.assign x value).addEquality y privateName).classValues y) = true) :
    MergeRel equalityGroundedSemantic before (record x y privateName value)
      ((before.assign x value).addEquality y privateName) := by
  have order : ([.value x value, .equality y privateName] : List Constraint).Perm
      (constraints (record x y privateName value)) := .refl _
  exact .mk order (.value (.fresh fresh)
    (.equality (.consistent rfl ((RawMatchingSearch.consistent_iff _).mp coherent)) .nil))

private theorem first_source : TypeMatchRel firstDomain firstType Bindings.empty firstRecord := by
  apply TypeMatchRel.structural (by decide) (by decide) (by decide) (by decide)
    (pair_source "x" "y" "u" "F" ?_) (merge_record _ _ _ _ _ rfl (by decide))
  exact ⟨(hasLoop_eq_false_iff_semanticLoopFree (bindings := _)).mp (by decide), by decide,
    (hasLoop_eq_false_iff_semanticLoopFree (bindings := _)).mp (by decide)⟩

private theorem second_source : TypeMatchRel secondDomain secondType firstRecord cyclic := by
  apply TypeMatchRel.structural (by decide) (by decide) (by decide) (by decide)
    (pair_source "y" "x" "v" "G" ?_) (merge_record _ _ _ _ _ (by decide) (by decide))
  exact ⟨(hasLoop_eq_false_iff_semanticLoopFree (bindings := _)).mp (by decide), by decide,
    (hasLoop_eq_false_iff_semanticLoopFree (bindings := _)).mp (by decide)⟩

theorem operand_source_words :
    TypeMatchRel firstDomain firstType Bindings.empty firstRecord ∧
    TypeMatchRel secondDomain secondType firstRecord cyclic :=
  ⟨first_source, second_source⟩

theorem only_the_merge_introduces_the_loop :
    matchTypes firstDomain firstType Bindings.empty 12 = [firstRecord] ∧
    matchTypes secondDomain secondType Bindings.empty 12 = [secondMatch] ∧
    matchTypes secondDomain secondType firstRecord 12 = [cyclic] ∧
    firstRecord.hasLoop = false ∧ secondMatch.hasLoop = false ∧ cyclic.hasLoop = true := by
  decide +kernel

private theorem first_lookup : TypeAtRel (rawTypeLookupRel space) Bindings.empty (.symbol "a") firstDomain firstType := by
  refine ⟨[firstType], .symbolKnown ?_ (by simp), by simp⟩
  change AnnotationTypesRel (.symbol "a")
    [decl "weave" arrow, decl "a" firstType, decl "b" secondType] [firstType]
  exact AnnotationTypesRel.complete (.symbol "a") _

private theorem second_lookup : TypeAtRel (rawTypeLookupRel space) firstRecord (.symbol "b") secondDomain secondType := by
  refine ⟨[secondType], .symbolKnown ?_ (by simp), by simp⟩
  change AnnotationTypesRel (.symbol "b")
    [decl "weave" arrow, decl "a" firstType, decl "b" secondType] [secondType]
  exact AnnotationTypesRel.complete (.symbol "b") _

private theorem ordinary (domain : Atom) (compound : ∃ items, domain = .expression items) (argument : String) :
    ¬ ArgumentKindCut domain (getMetaType (.symbol argument)) := by
  obtain ⟨_, rfl⟩ := compound
  intro cut
  rcases cut.formal_eq with impossible | impossible <;> cases impossible

/-- An applicability proof from the declarations, the two raw matches and
the wildcard return, starting with no incoming bindings. -/
theorem call_reaches_the_raw_cycle :
    ApplicationSuccessRel space call arrow Atom.undefinedType Bindings.empty cyclic := by
  apply ApplicationSuccessRel.mk (operator := .symbol "weave") (arguments := [.symbol "a", .symbol "b"])
    (argumentTypes := [firstDomain, secondDomain]) (returnType := Atom.atomType)
    (afterArguments := cyclic) rfl rfl
  · exact .cons (ordinary firstDomain ⟨_, rfl⟩ "a") first_lookup first_source
      (.cons (ordinary secondDomain ⟨_, rfl⟩ "b") second_lookup second_source (.nil cyclic))
  · exact .undefinedLeft _ _

/-- The existing executable source's check also selects this arrow. Its
positive word is covered at each comparison, including the cyclic merge. -/
theorem literal_applicability_selects_the_cycle :
    checkIfFunctionTypeIsApplicable call arrow Atom.undefinedType space Bindings.empty 13 = .inr [cyclic] ∧
    matchTypesCovered firstDomain firstType Bindings.empty 12 = true ∧
    matchTypesCovered secondDomain secondType firstRecord 12 = true := by
  decide +kernel

private theorem bigger (tag : String) (item : Atom) : sizeOf item < sizeOf (unary tag item) := by
  simp only [unary, Atom.expression.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
  omega

theorem record_has_no_finite_model : ¬ ∃ v : String → Atom, TypeBindingSatisfied v cyclic := by
  rintro ⟨v, values, aliases⟩
  have x : v "x" = unary "F" (v "u") := by
    simpa [applyTypeValuation, unary] using values "x" (unary "F" (.var "u")) (by decide)
  have y : v "y" = unary "G" (v "v") := by
    simpa [applyTypeValuation, unary] using values "y" (unary "G" (.var "v")) (by decide)
  have uy : v "y" = v "u" := aliases "y" "u" (by decide)
  have vx : v "x" = v "v" := aliases "x" "v" (by decide)
  have smallX := bigger "F" (v "u")
  have smallY := bigger "G" (v "v")
  rw [← x, ← uy] at smallX
  rw [← y, ← vx] at smallY
  exact (Nat.lt_asymm smallX) smallY

theorem consistent_freshening_preserves_the_reached_cycle (names : Equiv.Perm String) :
    ApplicationSuccessRel (Spec.Eval.Renaming.space names space) (renameTypeVars names call)
      (renameTypeVars names arrow) (renameTypeVars names Atom.undefinedType)
      (renameBindings names Bindings.empty) (renameBindings names cyclic) ∧
    ¬ ∃ v : String → Atom, TypeBindingSatisfied v (renameBindings names cyclic) := by
  refine ⟨ApplicationSuccessRel.rename names call_reaches_the_raw_cycle, ?_⟩
  rintro ⟨v, model⟩
  exact record_has_no_finite_model ⟨v ∘ names, (renameBindings_typeBindingSatisfied _ _ _).mp model⟩

private theorem first_record_model : ∃ v : String → Atom, TypeBindingSatisfied v firstRecord := by
  let v := fun name => if name = "x" then unary "F" (.symbol "Base") else .symbol "Base"
  refine ⟨v, ?_, ?_⟩
  · intro name value entry
    have same := List.mem_singleton.mp (show (name, value) ∈ [("x", unary "F" (.var "u"))] from entry)
    cases same
    simp [v, unary, applyTypeValuation]
  · intro left right entry
    have same := List.mem_singleton.mp (show (left, right) ∈ [("y", "u")] from entry)
    cases same
    simp [v]

/-- A fully renewed first frame exists. On that frame the second comparison
has a raw source witness, but neither a finite refinement nor a mismatch. -/
theorem reached_cycle_is_not_a_type_rejection :
    ∃ before : Frame, Frame.TypeRenewRel .ready firstDomain firstType Frame.empty before ∧
      before.bindings = firstRecord ∧
      TypeMatchRel secondDomain secondType before.bindings cyclic ∧
      ¬ ∃ verdict, TypeCheckRel .ready secondDomain before secondType verdict := by
  obtain ⟨before, same, renewed⟩ := Frame.TypeRenewRel.of_modelled_match (policy := .ready)
    Frame.empty first_source first_record_model
  have source : TypeMatchRel secondDomain secondType before.bindings cyclic := same.symm ▸ second_source
  exact ⟨before, renewed, same, source, HEPullRawComparison.no_finite_verdict rfl source record_has_no_finite_model⟩

theorem ordered_raw_checker_keeps_the_cycle :
    ∃ lower, ∀ depth, lower ≤ depth →
      (HEPullRawComparison.compare firstRecord secondDomain secondType 12 depth).map (·.records) = some [cyclic] := by
  have witness := only_the_merge_introduces_the_loop.2.2.1
  have evidence : HEPullRawComparison.Evidence firstRecord secondDomain secondType [cyclic] :=
    ⟨fun _ seen => List.mem_singleton.mp seen ▸ second_source, fun empty => by cases empty⟩
  obtain ⟨lower, realized⟩ := HEPullRawComparison.eventually literal_applicability_selects_the_cycle.2.2
    (witness.symm ▸ evidence)
  refine ⟨lower, fun depth enough => ?_⟩
  obtain ⟨result, done, exactRecords⟩ := realized depth enough
  simp only [done, Option.map_some, exactRecords, witness]

theorem a_true_mismatch_and_an_uncovered_read_are_distinct :
    (HEPullRawComparison.compare Bindings.empty (.symbol "Cold") (.symbol "Warm") 12 12).map (·.records) = some [] ∧
    (HEPullRawComparison.compare firstRecord secondDomain secondType 0 12).map (·.records) = none := by
  cbv

/-- Resolution of a cyclic variable leaves that variable written as-is;
it does not suppress a resolvable sibling of the same expression. -/
theorem raw_readout_is_local_to_the_requested_variable :
    let augmented := cyclic.assign "live" (.symbol "Known")
    augmented.resolveFull "x" 12 = none ∧
      augmented.applyFull (pair (.var "x") (.var "live")) 12 = pair (.var "x") (.symbol "Known") := by
  decide +kernel

theorem raw_readout_is_not_a_cutoff (extra : Nat) :
    (cyclic.assign "live" (.symbol "Known")).applyFull (pair (.var "x") (.var "live")) (12 + extra) =
      pair (.var "x") (.symbol "Known") := by
  exact (Bindings.applyFullCovered_stable _ _ 12 extra (by decide +kernel)).trans
    raw_readout_is_local_to_the_requested_variable.2

/-- Even the existing historical materialization judgment uses a global
finite equation fold. It is not the raw readout on this reached frame. -/
theorem cycle_requires_a_local_source_readout (raw normalized : Atom) :
    ¬ (BindingFrame.historical cyclic).Materialization raw normalized := by
  intro materialized
  exact record_has_no_finite_model materialized.satisfiable

/-- The first-success control carries the actual cyclic record into
function work; no later arrow or tuple can stand in for that selection. -/
theorem first_success_schedules_the_raw_frame (dispatch : GroundedDispatch) (suffix live : List Atom) :
    FirstSuccessRecursiveStrategy.enter space dispatch
      (.functions call Atom.undefinedType Bindings.empty 13 (arrow :: suffix) live) =
      (.work (.bindingAlternatives call arrow Atom.atomType 13 [cyclic] live), []) ∧
    (FirstSuccessRecursiveStrategy.enter space dispatch
      (.bindingAlternatives call arrow Atom.atomType 13 [cyclic] live)).1 =
      .work (.func call arrow cyclic 13 (Atom.atomType :: live)) := by
  obtain ⟨policy, parsed, functionType, _, range⟩ := FirstSuccessRecursiveStrategy.readPolicy_complete
    (show FunctionTypeRel arrow [firstDomain, secondDomain] Atom.atomType from rfl)
  have selected := FirstSuccessRecursiveStrategy.select_success_first suffix parsed
    literal_applicability_selects_the_cycle.1
  constructor
  · (rw [FirstSuccessRecursiveStrategy.selected_enter space dispatch call Atom.undefinedType Bindings.empty
      13 (arrow :: suffix) live policy [cyclic] selected, functionType, range]; rfl)
  · rfl

private def readSite : Value := .expression .held
  [.symbol "P", .var "x", .var "live", .expression .held [.symbol "Untouched"]]
private def readResult : Value := .expression .active
  [.symbol "P", .var "x", .symbol "Known", .expression .held [.symbol "Untouched"]]
private def readGraph (record : Bindings) : RawBindingReadout.Graph :=
  RawBindingReadout.ofRecord (record.assign "live" (.symbol "Known"))

/-- The word that the raw checker actually returned can drive a marked
readout. No finite certificate or guessed replacement record is used. -/
theorem checked_witness_drives_the_local_marked_read :
    RawBindingReadout.Materializes (readGraph cyclic) readSite readResult ∧
      ∃ lower, ∀ depth, lower ≤ depth →
        (HEPullRawComparison.compare firstRecord secondDomain secondType 12 depth).map
          (fun word => word.records.map (fun record => RawBindingReadout.materialize (readGraph record) readSite)) =
          some [readResult] := by
  have computed : RawBindingReadout.materialize (readGraph cyclic) readSite = readResult := by cbv
  refine ⟨(RawBindingReadout.materializes_iff ..).mpr computed, ?_⟩
  obtain ⟨lower, checked⟩ := ordered_raw_checker_keeps_the_cycle
  refine ⟨lower, fun depth enough => ?_⟩
  have observed := congrArg (Option.map (List.map (fun record =>
    RawBindingReadout.materialize (readGraph record) readSite))) (checked depth enough)
  simpa only [Option.map_map, Function.comp_def, Option.map_some, List.map_cons, List.map_nil, computed] using observed

private def xPayload : Value := .ofAtom (unary "F" (.var "u"))
private def yPayload : Value := .ofAtom (unary "G" (.var "v"))
private def escapingFrame : RawBindingScopeExit.Frame :=
  [⟨["x", "v"], "x", some xPayload⟩, ⟨["y", "u"], "y", some yPayload⟩]

private theorem scope_has_the_same_reads (name : String) :
    (RawBindingReadout.ofRecord cyclic).lookup name = (RawBindingScopeExit.graph escapingFrame).lookup name := by
  let x := RawBindingReadout.Slot.assigned xPayload
  let y := RawBindingReadout.Slot.assigned yPayload
  have byRecord : RawBindingReadout.ofRecord cyclic = [("x", x), ("y", y), ("u", y), ("v", x)] := by
    dsimp only [x, y]
    cbv
  have byClass : RawBindingScopeExit.graph escapingFrame = [("x", x), ("v", x), ("y", y), ("u", y)] := by
    dsimp only [x, y]
    cbv
  rw [byRecord, byClass]
  by_cases hx : name = "x"
  · subst name; cbv
  by_cases hy : name = "y"
  · subst name; cbv
  by_cases hu : name = "u"
  · subst name; cbv
  by_cases hv : name = "v"
  · subst name; cbv
  have bx : (name == "x") = false := beq_eq_false_iff_ne.mpr hx
  have by' : (name == "y") = false := beq_eq_false_iff_ne.mpr hy
  have bu : (name == "u") = false := beq_eq_false_iff_ne.mpr hu
  have bv : (name == "v") = false := beq_eq_false_iff_ne.mpr hv
  simp only [List.lookup, bx, by', bu, bv]

private def parentVisibility (name : String) : Bool := name == "x"
private def scopeOrder : RawBindingScopeExit.Schedule :=
  let names := ["x", "v", "y", "u"]
  ⟨names, [⟨"v", names⟩, ⟨"y", names⟩, ⟨"u", names⟩]⟩
private def submitted : Value := .expression .held [.symbol "Return", .var "x", .var "y"]
private def scopedValue : Value := .ofAtom (unary "F" (unary "G" (.var "v")))
private def parentFrame : RawBindingScopeExit.Frame := [⟨["x"], "x", some scopedValue⟩]

/-- A scope exit on the reached constraint graph can break the cycle
without materializing every local occurrence in the returned value. The
source record and the class view agree at every lookup, not by identifying
their different presentation orders. -/
theorem the_reached_cycle_can_break_at_a_parent_boundary :
    RawBindingReadout.Resolves (RawBindingReadout.ofRecord cyclic) ⟨[], "x"⟩ .cycle ∧
    RawBindingScopeExit.Exits escapingFrame parentVisibility scopeOrder submitted submitted parentFrame ∧
    RawBindingReadout.Resolves (RawBindingScopeExit.graph parentFrame) ⟨[], "x"⟩ (.value scopedValue) := by
  refine ⟨(RawBindingReadout.resolves_iff ..).mpr ?_, (RawBindingScopeExit.exit_exact ..).mpr ?_,
    (RawBindingReadout.resolves_iff ..).mpr ?_⟩
  · rw [RawBindingReadout.resolve_eq_of_lookup scope_has_the_same_reads]
    cbv
  · cbv
  · cbv

#print axioms call_reaches_the_raw_cycle
#print axioms literal_applicability_selects_the_cycle
#print axioms record_has_no_finite_model
#print axioms consistent_freshening_preserves_the_reached_cycle
#print axioms reached_cycle_is_not_a_type_rejection
#print axioms ordered_raw_checker_keeps_the_cycle
#print axioms a_true_mismatch_and_an_uncovered_read_are_distinct
#print axioms raw_readout_is_local_to_the_requested_variable
#print axioms raw_readout_is_not_a_cutoff
#print axioms cycle_requires_a_local_source_readout
#print axioms first_success_schedules_the_raw_frame
#print axioms checked_witness_drives_the_local_marked_read
#print axioms the_reached_cycle_can_break_at_a_parent_boundary

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeCycle
