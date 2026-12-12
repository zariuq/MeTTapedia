module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullWorld
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastChecked
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Imported first-witness selection in a recursive HE run

The outer untyped expression takes the tuple route. Its child has two
applicable arrows ordered by the local and imported declarations. Both
selections use the real read program and pass the reached supply through the
recursive source evaluator. The selected child and outer call have no
equation, so neither is re-evaluated at the range on return.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERecursivePullControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Eval.Steps (EquationFrontierRel EquationRowResultsRel)
open HEWorldCallModes (Enters)
open HEWorldCallBoundary (recursive_completion_iff)
open HEImportedSymbolTypes (Key Value)
open HEPullApplicability (PlanResult Selection plan_exact)
open TypeReadSupply (Supply)

def worker : Atom := .symbol "worker"
def wrapper : Atom := .symbol "wrapper"
def child : Entry.Value := .expression .active [.symbol "worker"]
def parent : Entry.Value := .expression .active [.symbol "wrapper", child]

def first : SelectedTypePolicy := ⟨.expression [.symbol "->", Atom.atomType], [], Atom.atomType, rfl⟩
def second : SelectedTypePolicy := ⟨.expression [.symbol "->", Atom.undefinedType], [], Atom.undefinedType, rfl⟩
def annotation (signature : SelectedTypePolicy) : Atom := .expression [.symbol ":", worker, signature.functionType]
def space : Space := Space.ofList [annotation first, annotation second]

def snapshot (localArrow importedArrow : SelectedTypePolicy) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList [annotation localArrow], [7]⟩, fun _ => Space.ofList [annotation importedArrow]⟩, 1⟩

def childSite : CallSite := ⟨[wrapper, Atom.undefinedType], [], .symbol "worker", [], Atom.undefinedType, Frame.empty⟩
def parentSite : CallSite := ⟨[], [], .symbol "wrapper", [child], Atom.undefinedType, Frame.empty⟩

def reads : HEPullWorld.Reads Unit Supply HEImportedPullApplicability.Cursor (List Frame) Key Value where
  store := fun _ _ => (snapshot first second).read
  ports := fun policy site => HEImportedPullApplicability.ports HEImportedPullControls.source site
    (HEPullClassComparison.comparison policy)
  castPorts := fun policy site => HEPullCastChecked.ports HEImportedPullControls.source policy site.typeScope
  cast_license := fun _ _ policy site =>
    HEPullCastChecked.licensed HEImportedPullControls.source policy site.typeScope _ site.caller site.expected
  supply := id
  putSupply := fun _ names => names
  reads_supply := fun _ _ => rfl
  keeps_same_supply := fun _ => rfl
  replaces_supply := fun _ _ _ => rfl
  preserves_store := fun _ _ _ => rfl

def environment : WorldEnvironment Unit Supply where
  view := fun _ _ => space
  services := ⟨fun _ => .int 0, fun _ _ _ _ _ _ _ _ => False, none, fun _ _ _ _ _ => False, none⟩
  dispatch := Controls.typedDispatch
  lookup := rawLookup

def planner := HEPullWorld.planner reads

def initial : Supply := ⟨["reserved"], 4⟩

def prepare (reached : Supply) (site : CallSite) (visible : HEImportedSymbolTypes.Snapshot := snapshot first second) :
    PlanResult × Supply :=
  (run visible.read (HEPullApplicability.plan Policy.ready site (reads.ports Policy.ready site) 32 reached)).answer

def prepareCast (reached : Supply) (site : CastSite) : HEPullCast.PlanResult × Supply :=
  (run (reads.store reached ()) (HEPullCast.plan (reads.castPorts Policy.ready site)
    site.caller site.value.erase site.expected 32 reached)).answer

def wrapperCast : CastSite :=
  ⟨[.expression [child.erase], Atom.undefinedType], [], .symbol "wrapper", Atom.undefinedType, Frame.empty⟩

def workerCast : CastSite :=
  ⟨first.functionType :: invocationReturnType first :: childSite.live,
    childSite.scope ++ expectedApplicationScope childSite.expression childSite.expected,
    .symbol "worker", first.functionType, Frame.empty⟩

def afterParent : Supply := (prepare initial parentSite).2
def afterWrapperCast : Supply := (prepareCast afterParent wrapperCast).2
def afterChildPlan : Supply := (prepare afterWrapperCast childSite).2
def afterChild : Supply := (prepareCast afterChildPlan workerCast).2

theorem parent_reads_its_tuple_offer : (prepare initial parentSite).1 = .decided [.tuple] := by cbv

theorem nested_lookup_commits_the_local_arrow :
    (prepare afterWrapperCast childSite).1 = .decided [.invoke first Frame.empty] := by cbv

theorem the_imported_arrow_is_also_viable :
    (prepare afterWrapperCast childSite (snapshot second first)).1 = .decided [.invoke second Frame.empty] := by cbv

theorem nested_reads_advance_the_reached_supply :
    afterParent.next = initial.next ∧ afterWrapperCast.next = afterParent.next ∧
      afterChildPlan.next = afterWrapperCast.next + 4 ∧ afterChild.next = afterChildPlan.next + 2 := by cbv

private theorem protectsSpaces : HEPullWorld.PreservesSpaces environment reads := fun _ _ _ => rfl

private theorem root_selection : Selection (reads.store initial ()) Policy.ready parentSite
    (reads.ports Policy.ready parentSite) initial [.tuple] afterParent :=
  (plan_exact _ _ _ _ _ _ _).mp ⟨32, Prod.ext parent_reads_its_tuple_offer rfl⟩

private theorem child_selection : Selection (reads.store afterWrapperCast ()) Policy.ready childSite
    (reads.ports Policy.ready childSite) afterWrapperCast [.invoke first Frame.empty] afterChildPlan :=
  (plan_exact _ _ _ _ _ _ _).mp ⟨32, Prod.ext nested_lookup_commits_the_local_arrow rfl⟩

private theorem expression_enters (head : String) (tail : List Entry.Value) (clean : head ≠ "Error") :
    Enters Policy.ready Frame.empty (.expression .active (.symbol head :: tail)) Atom.undefinedType .interpret := by
  have entry : Entry.Rel Policy.ready.reentry .active (.expression (.symbol head :: tail.map Entry.Value.erase))
      Atom.undefinedType .interpret := .expression (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, clean])
        (by decide) (Or.inr rfl)
  simpa [Enters, Frame.read_empty, Entry.Value.status, Entry.Value.erase] using entry

private theorem word_cast (names : Supply) (live : List Atom) (scope : List String) (head : String)
    (expected actual : Atom)
    (notAtom : expected ≠ Atom.atomType) (notSymbol : expected ≠ Atom.symbolType)
    (notEmpty : head ≠ "Empty")
    (checked : (prepareCast names ⟨live, scope, .symbol head, expected, Frame.empty⟩).1 =
      .decided (.selected (.matched actual Frame.empty []))) :
    Stateful.AtomRel environment () names live scope (.symbol head) expected Frame.empty
      [(.symbol head, Frame.empty)] (prepareCast names ⟨live, scope, .symbol head, expected, Frame.empty⟩).2
      (policy := Policy.ready) (planning := some planner) := by
  have entry : Enters Policy.ready Frame.empty (.symbol head) expected .cast := by
    have classified : Entry.Rel .reuse .active (.symbol head) expected .cast :=
      .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, notEmpty]) (.symbol head)
        (by
          rintro (atom | symbol | impossible)
          · exact notAtom atom
          · exact notSymbol symbol
          · exact (by decide : Atom.symbolType ≠ Atom.variableType) impossible)
        (Or.inl ⟨head, rfl⟩) (by intro unit; cases unit)
    simpa [Enters, Frame.read_empty, Policy.ready, Entry.Value.erase, Entry.Value.status] using classified
  apply (HEPullWorld.recursive_cast_iff environment reads protectsSpaces () Policy.ready
    live scope (.symbol head) expected Frame.empty names _ _ entry).mpr
  simp only [Frame.read_empty]
  refine ⟨.selected (.matched actual Frame.empty []), _, ?_, rfl, rfl⟩
  exact (HEPullCast.plan_exact _ _ _ _ _ _ _ _).mp ⟨32, Prod.ext checked rfl⟩

private theorem wrapper_cast_selected :
    (prepareCast afterParent wrapperCast).1 = .decided (.selected (.matched Atom.undefinedType Frame.empty [])) := by cbv

private theorem worker_cast_selected :
    (prepareCast afterChildPlan workerCast).1 = .decided (.selected (.matched first.functionType Frame.empty [])) := by cbv

private theorem no_equations (live : List Atom) (query : Atom) :
    EquationFrontierRel space live query Frame.empty.bindings [] := by
  apply EquationFrontierRel.completed (blocks := [[], []])
  refine .cons (.irrelevant _ _ ?_) (.cons (.irrelevant _ _ ?_) .nil)
  all_goals
    intro left right impossible
    have head := (List.cons.inj (Atom.expression.inj impossible)).1
    exact (by decide : Atom.symbol ":" ≠ Atom.symbol "=") head

private theorem run_absent (names : Supply) (live : List Atom) (demand : Atom) (call : Entry.Value)
    (clean : ¬IsErrorRel call.erase) (ordinary : NonGroundedCallRel environment.dispatch call.erase) :
    Stateful.CallsRel environment () names live [] demand [(call, Frame.empty)] [(call, Frame.empty)] names
      (policy := Policy.ready) (planning := some planner) := by
  simpa only [List.append_nil] using Stateful.CallsRel.cons
    (head := (call, Frame.empty)) (.absent clean ordinary (no_equations (demand :: live) call.erase)) .nil

private theorem singleton_success (value : Entry.Value) (success : isErrorAtom value.erase = false) :
    SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase)
      ([(value, Frame.empty)].map (readResult Policy.ready)) [(value, Frame.empty)] := by
  have kept := SuccessPriorityRel.successes
    (isError := fun row : Result => isErrorAtom row.1.erase) (raw := [(value, Frame.empty)])
    ⟨(value, Frame.empty), by simp, success⟩
  simpa [readResult, Frame.read_empty, success] using kept

def childReport : Result := publishResult Policy.ready child.erase (child, Frame.empty)

private theorem child_executes :
    Stateful.AtomRel environment () afterWrapperCast childSite.live childSite.scope child childSite.expected
      childSite.caller [childReport] afterChild (policy := Policy.ready) (planning := some planner) := by
  apply (HEPullWorld.recursive_commitment_iff environment reads protectsSpaces () Policy.ready
    childSite child afterWrapperCast afterChild [childReport] child_selection (expression_enters "worker" [] (by decide))
    ⟨.active, Frame.read_empty _ _⟩).mpr
  have functionRun : Stateful.FunctionRel environment () afterChildPlan (invocationReturnType first :: childSite.live)
      childSite.scope childSite.expected first childSite.operator [] Frame.empty [(child, Frame.empty)] afterChild
      (policy := Policy.ready) (planning := some planner) := by
    apply Stateful.FunctionRel.evaluated (world1 := afterChild) rfl
    · simpa only [afterChild, workerCast, childSite, CallSite.expression,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
        word_cast afterChildPlan workerCast.live workerCast.scope "worker" first.functionType first.functionType
          (by decide) (by decide) (by decide) worker_cast_selected
    · simpa [child, childSite, functionAssemble, Entry.Value.unpackArguments_packet]
        using Stateful.FunctionBranchesRel.continuing (environment := environment)
          (head := (.symbol "worker", Frame.empty)) (policy := Policy.ready)
          (by simp [Entry.Value.erase, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) .nil .nil
  have absent : Stateful.CallsRel environment () afterChild childSite.live [] (invocationReturnType first)
      [(child, Frame.empty)] [(child, Frame.empty)] afterChild (policy := Policy.ready) (planning := some planner) :=
    run_absent _ _ _ _ (by simp [child, Entry.Value.erase, IsErrorRel])
      ⟨by simp [Minimal.HostCall, environment, Controls.typedDispatch], by cbv⟩
  have invoked : Stateful.InvocationsRel environment () afterChildPlan childSite.live childSite.scope childSite.expected
      first childSite.operator [] [Frame.empty] [(child, Frame.empty)] afterChild (policy := Policy.ready)
      (planning := some planner) := by
    simpa only [List.append_nil] using Stateful.InvocationsRel.cons functionRun absent .nil
  refine ⟨[(child, Frame.empty)], [(child, Frame.empty)], invoked, singleton_success child (by cbv), ?_⟩
  simp [childReport, child, childSite, CallSite.expression, Entry.Value.erase]

def parentRaw : Result := tuplePrepend (.symbol "wrapper") (tupleSingleton childReport)
def reported : Result := publishResult Policy.ready parent.erase parentRaw

theorem the_parent_preserves_the_childs_evaluated_mark :
    reported.1 = .expression .held [.symbol "wrapper", .expression .held [.symbol "worker"]] := by cbv

theorem nested_plan_runs_in_the_same_source_evaluator :
    Stateful.AtomRel environment () initial parentSite.live parentSite.scope parent parentSite.expected
      parentSite.caller [reported] afterChild (policy := Policy.ready) (planning := some planner) := by
  apply (HEPullWorld.recursive_interpretation_iff environment reads protectsSpaces () Policy.ready
    parentSite parent initial afterChild [reported] (expression_enters "wrapper" [child] (by decide))
    ⟨.active, Frame.read_empty _ _⟩).mpr
  refine ⟨[.tuple], afterParent, root_selection, ?_⟩
  apply (recursive_completion_iff environment () Policy.ready parentSite _ afterParent afterChild _ (some planner)).mpr
  have head := word_cast afterParent (.expression [child.erase] :: [Atom.undefinedType]) [] "wrapper"
    Atom.undefinedType Atom.undefinedType (by decide) (by decide) (by decide) wrapper_cast_selected
  have tuple : Stateful.TupleRel environment () afterParent [Atom.undefinedType] []
      [.symbol "wrapper", child] Frame.empty [parentRaw] afterChild (policy := Policy.ready)
      (planning := some planner) := by
    apply Stateful.TupleRel.cons (world1 := afterWrapperCast)
    · simpa only [afterWrapperCast, wrapperCast, List.map_cons, List.map_nil] using head
    have tail : Stateful.TupleRel environment () afterWrapperCast [(.symbol "wrapper" : Entry.Value).erase, Atom.undefinedType]
        [] [child] Frame.empty [tupleSingleton childReport] afterChild (policy := Policy.ready)
        (planning := some planner) := by
      apply Stateful.TupleRel.singleton (heads := [childReport])
      simpa only [childSite, wrapper, Entry.Value.erase] using child_executes
    have continued := Stateful.TupleBranchesRel.continuing (environment := environment)
      (head := (.symbol "wrapper", Frame.empty))
      (by simp [Entry.Value.erase, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
      tail .nil
    simpa [parentRaw] using continued
  have rawFrame : parentRaw.2 = Frame.empty := by cbv
  have rawShape : parentRaw.1.erase = parent.erase := by cbv
  have calls : Stateful.CallsRel environment () afterChild [] [] Atom.undefinedType [parentRaw] [parentRaw] afterChild
      (policy := Policy.ready) (planning := some planner) := by
    rw [show parentRaw = (parentRaw.1, Frame.empty) from Prod.ext rfl rawFrame]
    exact run_absent _ _ _ _ (by rw [rawShape]; simp [parent, Entry.Value.erase, IsErrorRel])
      ⟨by simp [Minimal.HostCall, environment, Controls.typedDispatch], by rw [rawShape]; cbv⟩
  have priority : SuccessPriorityRel (fun row : Result => isErrorAtom row.1.erase)
      ([parentRaw].map (readResult Policy.ready)) [parentRaw] := by
    rw [show parentRaw = (parentRaw.1, Frame.empty) from Prod.ext rfl rawFrame]
    exact singleton_success _ (by rw [rawShape]; cbv)
  refine ⟨[parentRaw], [parentRaw], ?_, priority, ?_⟩
  · simpa only [List.append_nil] using Stateful.CallOffersRel.tuple (site := parentSite) tuple calls .nil
  · simp [reported, parent, parentSite, CallSite.expression, Entry.Value.erase]

def missingChildReads : HEPullWorld.Reads Unit Supply HEImportedPullApplicability.Cursor (List Frame) Key Value :=
  {reads with ports := fun policy site =>
    if site.operator.erase = worker then
      {reads.ports policy site with operators := fun thread _ _ => .pure (none, thread)}
    else reads.ports policy site}

/-- At the same occurrence that completed above, a stopped lookup does not
let the tuple continuation use a result from the unplanned evaluator. -/
theorem unavailable_child_cannot_complete_the_tuple_tail :
    ¬ ∃ reports final,
      Stateful.TupleRel environment () afterWrapperCast childSite.live childSite.scope
        [child] childSite.caller reports final (policy := Policy.ready)
        (planning := some (HEPullWorld.planner missingChildReads)) := by
  rintro ⟨_, final, evaluated⟩
  cases evaluated with
  | singleton reached =>
    obtain ⟨_, _, chosen, _⟩ :=
      (HEPullWorld.recursive_interpretation_iff environment missingChildReads (fun _ _ _ => rfl)
        () Policy.ready childSite child afterWrapperCast final _ (expression_enters "worker" [] (by decide))
        ⟨.active, Frame.read_empty _ _⟩).mp reached
    cases chosen with
    | operatorFailure read _ => simp [missingChildReads, childSite, worker, Entry.Value.erase, run] at read
    | searched read _ _ => simp [missingChildReads, childSite, worker, Entry.Value.erase, run] at read

/-- Reading back the new supply alone does not detect a hidden change to
the rest of the world. Updating with the old supply must also be inert. -/
theorem reading_names_alone_does_not_exclude_a_hidden_effect :
    let write := fun (world : Nat × Supply) names => (world.1 + 1, names)
    (write (0, initial) afterChild).2 = afterChild ∧
      write (0, initial) initial ≠ (0, initial) := by
  refine ⟨rfl, ?_⟩
  intro same
  exact (by decide : 1 ≠ 0) (congrArg Prod.fst same)

#print axioms nested_lookup_commits_the_local_arrow
#print axioms the_imported_arrow_is_also_viable
#print axioms nested_reads_advance_the_reached_supply
#print axioms nested_plan_runs_in_the_same_source_evaluator
#print axioms the_parent_preserves_the_childs_evaluated_mark
#print axioms unavailable_child_cannot_complete_the_tuple_tail
#print axioms reading_names_alone_does_not_exclude_a_hidden_effect

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERecursivePullControls

end
