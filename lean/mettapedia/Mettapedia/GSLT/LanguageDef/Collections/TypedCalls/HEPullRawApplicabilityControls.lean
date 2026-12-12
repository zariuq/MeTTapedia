module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeCycle
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.RenameTypeVarsStructural
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Imported raw HE applicability controls

Two operands independently instantiate their schematic types. The second
merge can create a cycle and still commit the function route. A separate
call illustrates a real dependent mismatch in the reached record.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicabilityControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.DepthFirstQuery (First Decision)
open Spec.Eval (SelectedTypePolicy)
open Spec.Type (TypeMatchRel)
open Spec.Type.RuntimeRefinement (renameTypeVars renameTypeVarsStructural_eq TypeBindingSatisfied)
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_typeBindingSatisfied)
open HEImportedPullControls (source thread)
open HEReachedRawTypeCycle (firstType secondType pair unary decl)
open HEPullRawApplicability
open HEPullApplicability (Task Witness inspectOn holdsByKind beginComparison)
open HEImportedPullApplicability (Cursor)
open TypeReadSupply (Supply)

def visible (local_ imported : List Atom) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList local_, [7]⟩, fun _ => Space.ofList imported⟩, 1⟩

def cycleWorld :=
  visible [decl "weave" HEReachedRawTypeCycle.arrow, decl "weave" (.symbol "Other")]
    [decl "a" firstType, decl "b" secondType]

def cycle : Request := ⟨[], [], .symbol "weave", [.symbol "a", .symbol "b"], Atom.undefinedType, Bindings.empty⟩

def firstDomain := pair (.var "x#4") (.var "y#5")
def secondDomain := pair (.var "y#5") (.var "x#4")
def selected : SelectedTypePolicy :=
  ⟨.expression [.symbol "->", firstDomain, secondDomain, Atom.atomType], [firstDomain,secondDomain], Atom.atomType, rfl⟩

def afterFirst : Bindings :=
  (Bindings.empty.assign "x#4" (unary "F" (.var "u#8"))).addEquality "y#5" "u#8"

def closedCycle : Bindings :=
  (afterFirst.assign "y#5" (unary "G" (.var "v#9"))).addEquality "x#4" "v#9"

private def freshFirst := pair (unary "F" (.var "u#8")) (.var "u#8")
private def freshSecond := pair (unary "G" (.var "v#9")) (.var "v#9")

private def rename : Equiv.Perm String :=
  (Equiv.swap "x" "x#4").trans ((Equiv.swap "y" "y#5").trans ((Equiv.swap "u" "u#8").trans (Equiv.swap "v" "v#9")))

private theorem renamed_first_record : renameBindings rename HEReachedRawTypeCycle.firstRecord = afterFirst := by
  change renameBindings rename ⟨[("x",unary "F" (.var "u"))],[("y","u")]⟩ =
    ⟨[("x#4",unary "F" (.var "u#8"))],[("y#5","u#8")]⟩
  simp only [renameBindings, List.map_cons, List.map_nil, ← renameTypeVarsStructural_eq]
  decide +kernel

private theorem renamed_cycle : renameBindings rename HEReachedRawTypeCycle.cyclic = closedCycle := by
  change renameBindings rename ⟨[("x",unary "F" (.var "u")),("y",unary "G" (.var "v"))],[("y","u"),("x","v")]⟩ =
    ⟨[("x#4",unary "F" (.var "u#8")),("y#5",unary "G" (.var "v#9"))],[("y#5","u#8"),("x#4","v#9")]⟩
  simp only [renameBindings, List.map_cons, List.map_nil, ← renameTypeVarsStructural_eq]
  decide +kernel

private theorem first_source : TypeMatchRel firstDomain freshFirst Bindings.empty afterFirst := by
  have checked := TypeMatchRel.rename rename HEReachedRawTypeCycle.operand_source_words.1
  rwa [show renameTypeVars rename HEReachedRawTypeCycle.firstDomain = firstDomain from by
      rw [← renameTypeVarsStructural_eq]; decide +kernel,
    show renameTypeVars rename firstType = freshFirst from by
      rw [← renameTypeVarsStructural_eq]; decide +kernel,
    show renameBindings rename Bindings.empty = Bindings.empty from rfl,
    renamed_first_record] at checked

private theorem second_source : TypeMatchRel secondDomain freshSecond afterFirst closedCycle := by
  have checked := TypeMatchRel.rename rename HEReachedRawTypeCycle.operand_source_words.2
  rwa [show renameTypeVars rename HEReachedRawTypeCycle.secondDomain = secondDomain from by
      rw [← renameTypeVarsStructural_eq]; decide +kernel,
    show renameTypeVars rename secondType = freshSecond from by
      rw [← renameTypeVarsStructural_eq]; decide +kernel,
    renamed_first_record, renamed_cycle] at checked

private theorem singleton_eventually {before after : Bindings} {left right : Atom}
    (covered : matchTypesCovered left right before 12 = true)
    (word : matchTypes left right before 12 = [after]) (checked : TypeMatchRel left right before after) :
    ∃ lower, ∀ depth, lower ≤ depth →
      (HEPullRawComparison.compare before left right 12 depth).map HEPullRawComparison.Word.records = some [after] := by
  have evidence : HEPullRawComparison.Evidence before left right [after] :=
    ⟨fun _ occurs => (List.mem_singleton.mp occurs).symm ▸ checked, fun empty => by cases empty⟩
  obtain ⟨lower, enough⟩ := HEPullRawComparison.eventually covered (word.symm ▸ evidence)
  refine ⟨lower, fun depth ready => ?_⟩
  obtain ⟨found, returned, exactWord⟩ := enough depth ready
  simp only [returned, Option.map_some, exactWord, word]

private def service (depth : Nat) := ports source ⟨12,depth⟩ cycle
private abbrev Job := Task Cursor (List Bindings) Bindings
private def inspect (depth : Nat) (names : Supply) (job : Job) :=
  (run cycleWorld.read (inspectOn argumentFailure cycle.input (service depth) names job)).answer

private def lexicalFamily : List HEOrderedApplicability.Inferred := [.type selected.functionType,.type (.symbol "Other")]
private def entered := (run cycleWorld.read ((service 0).operators thread Bindings.empty cycle.operator.erase)).answer.2

private theorem opened (depth : Nat) :
    (run cycleWorld.read ((service depth).operators thread Bindings.empty cycle.operator.erase)).answer =
      (some lexicalFamily, entered) := by cbv

private structure CursorRead where
  opened : Cursor
  opening : Supply
  later : Cursor
  final : Supply

private def getCursor (before : Bindings) (subject formal : Atom) (names : Supply) : CursorRead :=
  let first := (run cycleWorld.read ((service 0).beginTypes names before subject formal)).answer
  let cursor := first.1.getD (.family [])
  let next := (run cycleWorld.read ((service 0).pullType first.2 cursor)).answer
  let later := match next.1 with | .item _ tail => tail | _ => .family []
  ⟨cursor,first.2,later,next.2⟩

private def aRead := getCursor Bindings.empty (.symbol "a") firstDomain entered
private def bRead := getCursor afterFirst (.symbol "b") secondDomain aRead.final

private theorem one_operand {depth position : Nat} {subject formal actual : Atom} {record after : Bindings}
    {names reached : Supply} {opened : CursorRead} {tail : HEPullApplicability.Parameters} {saved : List Job}
    {decision : Decision (Atom × Bindings) (Witness Bindings)}
    (checkedKind : holdsByKind subject formal = false)
    (began : (run cycleWorld.read ((service depth).beginTypes names record subject formal)).answer =
      (some opened.opened,opened.opening))
    (candidate : (run cycleWorld.read ((service depth).pullType opened.opening opened.opened)).answer =
      (.item (.type actual) opened.later,opened.final))
    (verified : (HEPullRawComparison.compare record formal actual 12 depth).map HEPullRawComparison.Word.records = some [after])
    (remaining : First (inspect depth) opened.final
      (.arguments selected (position + 1) tail after ::
        .matches (.checkArguments selected (position + 1) tail) [] none ::
        .types selected position formal tail record opened.later :: saved) decision reached) :
    First (inspect depth) names (.arguments selected position ((subject,formal) :: tail) record :: saved) decision reached := by
  apply First.branch (new := [.types selected position formal tail record opened.opened]) (reached := opened.opening)
  · simp only [inspect, inspectOn, checkedKind, Bool.false_eq_true, ↓reduceIte, run_map, began]
  apply First.branch (reached := opened.final)
    (new := [.matches (.checkArguments selected (position + 1) tail) [after]
      (some (argumentFailure cycle.input.expression formal actual position record)),
      .types selected position formal tail record opened.later])
  · have comparison :
      (run cycleWorld.read ((service depth).beginMatches opened.final record formal actual)).answer =
        (some [after],opened.final) := by
      change ((HEPullRawComparison.compare record formal actual 12 depth).map HEPullRawComparison.Word.records,
        opened.final) = _
      rw [verified]
    simp only [inspect, inspectOn, run_bind, candidate, beginComparison, run_map, comparison]
  exact .branch rfl remaining

private theorem select_range (depth : Nat) (names : Supply) (saved : List Job)
    (verified : (HEPullRawComparison.compare closedCycle Atom.atomType Atom.undefinedType 12 depth).map
      HEPullRawComparison.Word.records = some [closedCycle]) :
    First (inspect depth) names (.arguments selected 3 [] closedCycle :: saved) (.selected (selected,closedCycle)) names := by
  have comparison :
      (run cycleWorld.read ((service depth).beginMatches names closedCycle Atom.atomType Atom.undefinedType)).answer =
        (some [closedCycle],names) := by
    change ((HEPullRawComparison.compare closedCycle Atom.atomType Atom.undefinedType 12 depth).map
      HEPullRawComparison.Word.records,names) = _
    rw [verified]
  refine .branch (new := [.matches (.publish selected) [closedCycle]
    (some (mkError cycle.input.expression (.badType Atom.undefinedType Atom.atomType),closedCycle))]) (reached := names) ?_
    (.branch (new := [.accepted (selected,closedCycle),.matches (.publish selected) [] none])
      (reached := names) rfl (.accept rfl))
  simp only [inspect, inspectOn, beginComparison, run_map]
  change (match (run cycleWorld.read
    ((service depth).beginMatches names closedCycle Atom.atomType Atom.undefinedType)).answer with
    | (none, reached) => (.unavailable, reached)
    | (some cursor, reached) => (.children [.matches (.publish selected) cursor
        (some (mkError cycle.input.expression (.badType Atom.undefinedType Atom.atomType),closedCycle))], reached)
    : HEPullApplicability.Step Cursor (List Bindings) Bindings × Supply) = _
  rw [comparison]

/-- A non-function declaration is visible too. The selected invocation
is a singleton and the reached cycle is handed over intact. -/
theorem the_imported_first_success_commits_the_cyclic_activation :
    (∃ lower, ∀ depth, lower ≤ depth → ∃ allowance final,
      (run cycleWorld.read (plan source ⟨12,depth⟩ cycle allowance thread)).answer =
        (.decided [.invoke selected closedCycle], final)) ∧ closedCycle.hasLoop = true := by
  refine ⟨?_, by decide +kernel⟩
  obtain ⟨first, one⟩ := singleton_eventually (by decide +kernel) (by decide +kernel) first_source
  obtain ⟨second, two⟩ := singleton_eventually (by decide +kernel) (by decide +kernel) second_source
  obtain ⟨last, range⟩ :=
    singleton_eventually (by decide +kernel) (by decide +kernel) (TypeMatchRel.atomLeft Atom.undefinedType closedCycle)
  refine ⟨max first (max second last), fun depth enough => ?_⟩
  have firstReady := one depth ((Nat.le_max_left ..).trans enough)
  have secondReady := two depth ((Nat.le_max_left ..).trans ((Nat.le_max_right ..).trans enough))
  have rangeReady := range depth ((Nat.le_max_right ..).trans ((Nat.le_max_right ..).trans enough))
  have walked : First (inspect depth) entered [.arrow selected] (.selected (selected,closedCycle)) bRead.final := by
    refine First.branch (new := [.arguments selected 1 [(.symbol "a",firstDomain),(.symbol "b",secondDomain)]
      Bindings.empty]) (reached := entered) ?_ ?_
    · cbv
    apply one_operand (actual := freshFirst) (opened := aRead) (after := afterFirst)
      rfl (by cbv) (by cbv) firstReady
    apply one_operand (actual := freshSecond) (opened := bRead) (after := closedCycle)
      rfl (by cbv) (by cbv) secondReady
    exact select_range depth bRead.final _ rangeReady
  have licensed : Reads cycleWorld.read source ⟨12,depth⟩ cycle thread [.invoke selected closedCycle] bRead.final :=
    .searched (family := lexicalFamily) (reached := entered) (decision := .selected (selected,closedCycle))
      (opened depth) rfl walked
  obtain ⟨allowance, ran⟩ := (read_exact cycleWorld.read source ⟨12,depth⟩ cycle thread bRead.final _).mp licensed
  exact ⟨allowance,bRead.final,ran⟩

theorem the_selected_raw_record_has_no_finite_frame :
    ¬ ∃ valuation, TypeBindingSatisfied valuation closedCycle := by
  rw [← renamed_cycle]
  rintro ⟨valuation, fits⟩
  exact HEReachedRawTypeCycle.record_has_no_finite_model
    ⟨valuation ∘ rename, (renameBindings_typeBindingSatisfied _ _ _).mp fits⟩

def wanted := Atom.var "wanted"
def form := Atom.expression [.symbol "->", wanted, wanted, Atom.atomType]
def a := Atom.symbol "A"
def b := Atom.symbol "B"
def mismatchWorld := visible [decl "compare" form, decl "compare" (.symbol "Other")]
  [decl "a" a, decl "b" b]
def mismatch : Request := ⟨[], [], .symbol "compare", [.symbol "a", .symbol "b"], Atom.undefinedType, Bindings.empty⟩
def known := Bindings.empty.assign "wanted#4" a
def badArgument := mkError mismatch.input.expression (.badArgType 2 a b)

/-- The second argument fails against the type reached by the first. A
separate viable tuple route precedes the diagnostic on actual exhaustion. -/
theorem the_failed_branch_shows_its_reached_formal :
    (run mismatchWorld.read (plan source ⟨12,14⟩ mismatch 36 thread)).answer.1 =
      .decided [.tuple, .diagnostic badArgument known] := by
  cbv

theorem an_unfinished_comparison_is_neither_tuple_nor_bad_argument :
    (run cycleWorld.read (plan source ⟨0,14⟩ cycle 36 thread)).answer.1 = .unavailable := by
  cbv

#print axioms the_imported_first_success_commits_the_cyclic_activation
#print axioms the_selected_raw_record_has_no_finite_frame
#print axioms the_failed_branch_shows_its_reached_formal
#print axioms an_unfinished_comparison_is_neither_tuple_nor_bad_argument

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicabilityControls

end
