import Mettapedia.Languages.MeTTa.HE.AnnotatedRawMatching
import Mettapedia.Languages.MeTTa.HE.AnnotatedRawFrameReadout

/-!
# Preparing the record word of raw snapshot restoration

This record projection conjoins each loaded snapshot on the left of the
caller. It rejects loops after the merge and leaves the returned atom
unread. Annotated record replay projects to exactly that word and
preserves its complete read certificate. Live dispatch uses classes.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestoreRecords

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)

abbrev Row := Value × Bindings
abbrev RecordOccurrence := Value × Option Bindings

def prepareRecord (caller : Bindings) (row : Row) : MatchDepth.Query (List RecordOccurrence) :=
  if row.2 = Bindings.empty then .pure [(row.1,none)]
  else if caller = Bindings.empty then .pure [(row.1,some row.2)]
  else .read (.merge row.2 caller) fun rows => .pure (rows.map fun record => (row.1,some record))

def prepareRecords (caller : Bindings) (loaded : List Row) : MatchDepth.Query (List RecordOccurrence) :=
  flatTraverse loaded (prepareRecord caller)

def accept (caller : Bindings) (reached : RecordOccurrence) : Option Row :=
  let merged := reached.2.getD caller
  if merged.hasLoop then none else some (reached.1,merged)

theorem accept_exact (caller : Bindings) (reached : RecordOccurrence) (output : Row) :
    accept caller reached = some output ↔
      (reached.2.getD caller).hasLoop = false ∧ output = (reached.1,reached.2.getD caller) := by
  cases loops : (reached.2.getD caller).hasLoop <;> simp [accept,loops,eq_comm]

def restoreRecords (caller : Bindings) (bounds : Nat) (loaded : List Row) : Option (List Row) :=
  let query := prepareRecords caller loaded
  if MatchDepth.queryCovered bounds query then
    some ((run (evalMatch bounds) query).answer.filterMap (accept caller))
  else none

theorem read_exact (caller : Bindings) (bounds : Nat) (loaded emitted : List Row) :
    restoreRecords caller bounds loaded = some emitted ↔
      MatchDepth.queryCovered bounds (prepareRecords caller loaded) = true ∧
      (run (evalMatch bounds) (prepareRecords caller loaded)).answer.filterMap (accept caller) = emitted := by
  cases covered : MatchDepth.queryCovered bounds (prepareRecords caller loaded) <;>
    simp [restoreRecords,covered]

theorem the_returned_atom_has_not_been_read {caller : Bindings} {bounds : Nat}
    {loaded emitted : List Row} (read : restoreRecords caller bounds loaded = some emitted)
    {output : Row} (present : output ∈ emitted) :
    ∃ reached ∈ (run (evalMatch bounds) (prepareRecords caller loaded)).answer,
      output.1 = reached.1 ∧ output.2.hasLoop = false := by
  have word := ((read_exact ..).mp read).2
  rw [← word] at present
  obtain ⟨reached,offered,selected⟩ := List.mem_filterMap.mp present
  obtain ⟨acyclic,rfl⟩ := (accept_exact ..).mp selected
  exact ⟨reached,offered,rfl,acyclic⟩

theorem deeper_reads_preserve_the_word {caller : Bindings} {bounds : Nat} {loaded emitted : List Row}
    (read : restoreRecords caller bounds loaded = some emitted) (extra : Nat) :
    restoreRecords caller (bounds + extra) loaded = some emitted := by
  obtain ⟨covered,observed⟩ := (read_exact ..).mp read
  let query := prepareRecords caller loaded
  have same := MatchDepth.queryCovered_stable bounds extra query covered
  have stillCovered : MatchDepth.queryCovered (bounds + extra) query = true := by
    unfold MatchDepth.queryCovered at covered ⊢
    rw [same]
    exact List.all_eq_true.mpr fun asked present =>
      matchCovered_mono bounds extra asked.1 (List.all_eq_true.mp covered asked present)
  exact (read_exact ..).mpr ⟨stillCovered,by rw [show prepareRecords caller loaded = query from rfl,same]; exact observed⟩

open AnnotatedRawMatching (Record Request evaluate)

abbrev AnnotatedRow := Value × Record
abbrev AnnotatedOccurrence := Value × Option Record

def eraseRow (row : AnnotatedRow) : Row := (row.1,row.2.erase)

def eraseOccurrence (row : AnnotatedOccurrence) : RecordOccurrence := (row.1,row.2.map Record.erase)

def prepareAnnotatedOne (caller : Record) (row : AnnotatedRow) :
    AnnotatedRawMatching.Query (List AnnotatedOccurrence) :=
  if row.2.erase = Bindings.empty then .pure [(row.1,none)]
  else if caller.erase = Bindings.empty then .pure [(row.1,some row.2)]
  else map (fun merged => merged.map fun record => (row.1,some record))
    (.read (.merge row.2 caller) .pure)

def prepareAnnotated (caller : Record) (loaded : List AnnotatedRow) :
    AnnotatedRawMatching.Query (List AnnotatedOccurrence) :=
  flatTraverse loaded (prepareAnnotatedOne caller)

private abbrev Projection (bounds : Nat) :=
  Projects (evaluate bounds) (evalMatch bounds) Request.erase (List.map Record.erase)
    (List.map eraseOccurrence)

private theorem prepare_annotated_one_projects (bounds : Nat) (caller : Record) (row : AnnotatedRow) :
    Projection bounds (prepareAnnotatedOne caller row) (prepareRecord caller.erase (eraseRow row)) := by
  change Projection bounds (prepareAnnotatedOne caller row)
    (if row.2.erase = Bindings.empty then .pure [(row.1,none)]
      else if caller.erase = Bindings.empty then .pure [(row.1,some row.2.erase)]
      else map (fun merged => merged.map fun record => (row.1,some record))
        (.read (.merge row.2.erase caller.erase) .pure))
  unfold prepareAnnotatedOne
  by_cases stored : row.2.erase = Bindings.empty
  · simp only [ite_eq_left stored]
    exact ⟨rfl,rfl⟩
  · simp only [ite_eq_right stored]
    by_cases original : caller.erase = Bindings.empty
    · simp only [ite_eq_left original]
      exact ⟨rfl,rfl⟩
    · simp only [ite_eq_right original]
      have merges := Projects.read (AnnotatedRawMatching.evaluate_erases bounds) (.merge row.2 caller)
      have mapped : Projection bounds
          (map (fun merged => merged.map fun record => (row.1,some record)) (.read (.merge row.2 caller) .pure))
          (map (fun merged => merged.map fun record => (row.1,some record)) (.read (.merge row.2.erase caller.erase) .pure)) :=
        merges.map (fun _ => by
          simp only [List.map_map,Function.comp_def]
          rfl)
      exact mapped

theorem prepare_annotated_projects (bounds : Nat) (caller : Record) (loaded : List AnnotatedRow) :
    Projection bounds (prepareAnnotated caller loaded) (prepareRecords caller.erase (loaded.map eraseRow)) :=
  Projects.traverse loaded eraseRow eraseOccurrence (prepare_annotated_one_projects bounds caller)

def acceptAnnotated (caller : Record) (occurrence : AnnotatedOccurrence) : Option AnnotatedRow :=
  let reached := occurrence.2.getD caller
  if reached.erase.hasLoop then none else some (occurrence.1,reached)

private theorem accept_annotated_erases (caller : Record) (reached : AnnotatedOccurrence) :
    (acceptAnnotated caller reached).map eraseRow = accept caller.erase (eraseOccurrence reached) := by
  rcases reached with ⟨value,state⟩
  have preserves (active : Record) :
      (if active.erase.hasLoop then none else some (value,active)).map eraseRow =
        (if active.erase.hasLoop then none else some (value,active.erase)) := by
    split <;> rfl
  cases state with
  | none => exact preserves caller
  | some active => exact preserves active

private theorem filter_annotated_erases (caller : Record) (word : List AnnotatedOccurrence) :
    (word.filterMap (acceptAnnotated caller)).map eraseRow =
      (word.map eraseOccurrence).filterMap (accept caller.erase) := by
  rw [List.map_filterMap,List.filterMap_map]
  apply List.filterMap_congr
  intro occurrence _
  exact accept_annotated_erases caller occurrence

def restoreAnnotated (caller : Record) (bounds : Nat) (loaded : List AnnotatedRow) : Option (List AnnotatedRow) :=
  if MatchDepth.queryCovered bounds (prepareRecords caller.erase (loaded.map eraseRow)) then
    some ((run (evaluate bounds) (prepareAnnotated caller loaded)).answer.filterMap (acceptAnnotated caller))
  else none

theorem restore_annotated_erases (caller : Record) (bounds : Nat) (loaded : List AnnotatedRow) :
    (restoreAnnotated caller bounds loaded).map (List.map eraseRow) =
      restoreRecords caller.erase bounds (loaded.map eraseRow) := by
  cases covered : MatchDepth.queryCovered bounds (prepareRecords caller.erase (loaded.map eraseRow)) with
  | false => simp [restoreAnnotated,restoreRecords,covered]
  | true =>
    simp only [restoreAnnotated,restoreRecords,covered,ite_true,Option.map_some]
    rw [filter_annotated_erases,(prepare_annotated_projects bounds caller loaded).result]

private theorem annotated_reads_stable (caller : Record) (loaded : List AnnotatedRow) (bounds extra : Nat)
    (licensed : MatchDepth.queryCovered bounds (prepareRecords caller.erase (loaded.map eraseRow)) = true) :
    run (evaluate (bounds + extra)) (prepareAnnotated caller loaded) =
      run (evaluate bounds) (prepareAnnotated caller loaded) := by
  apply run_eq_of_agrees
  intro visited present
  have erased : (visited.1.erase,visited.2.map Record.erase) ∈
      (run (evalMatch bounds) (prepareRecords caller.erase (loaded.map eraseRow))).reads := by
    rw [← (prepare_annotated_projects bounds caller loaded).trace]
    exact List.mem_map.mpr ⟨visited,present,rfl⟩
  have coveredRead := List.all_eq_true.mp licensed _ erased
  exact (AnnotatedRawMatching.covered_replay_stable bounds extra visited.1 coveredRead).trans
    (run_agrees _ _ visited present)

/-- Coverage of the raw reads fixes the exact annotations as well. -/
theorem covered_annotated_restore_stable {caller : Record} {bounds : Nat}
    {loaded word : List AnnotatedRow} (reached : restoreAnnotated caller bounds loaded = some word)
    (extra : Nat) : restoreAnnotated caller (bounds + extra) loaded = some word := by
  have raw : restoreRecords caller.erase bounds (loaded.map eraseRow) = some (word.map eraseRow) := by
    rw [← restore_annotated_erases,reached]
    rfl
  have now := ((read_exact ..).mp raw).1
  have later := ((read_exact ..).mp (deeper_reads_preserve_the_word raw extra)).1
  have same := annotated_reads_stable caller loaded bounds extra now
  simpa only [restoreAnnotated,later,ite_true,same] using
    (show some ((run (evaluate bounds) (prepareAnnotated caller loaded)).answer.filterMap (acceptAnnotated caller)) =
        some word from by simpa only [restoreAnnotated,now,ite_true] using reached)

namespace Controls

private def saved := Bindings.empty.assign "x" (.expression [.symbol "F",.var "y"])
private def caller := Bindings.empty.assign "y" (.expression [.symbol "G",.var "x"])
private def held : Value := .expression .held [.symbol "kept",.var "x"]

theorem a_loop_can_arise_only_after_conjoining_the_frames :
    saved.hasLoop = false ∧ caller.hasLoop = false ∧
      restoreRecords Bindings.empty 0 [(held,saved)] = some [(held,saved)] ∧
      restoreRecords caller 10 [(held,saved)] = some [] := by cbv

theorem budget_cutoff_is_not_an_empty_restore :
    restoreRecords caller 0 [(held,saved)] = none ∧
      restoreRecords caller 0 [] = some [] := by cbv

theorem duplicates_keep_the_unread_marked_atom :
    restoreRecords Bindings.empty 0 [(held,saved),(held,saved)] = some [(held,saved),(held,saved)] := by cbv

private def storedLeaf : Value := .expression .held [.symbol "leaf"]
private def activeLeaf : Value := .expression .active [.symbol "leaf"]
private def storedPair : Value := .expression .held [.symbol "Pair",.var "child",activeLeaf]
private def suppliedPair : Value := .expression .active [.symbol "Pair",storedLeaf,activeLeaf]

/-- Equal erasures of sibling values do not license choosing a mark from
the wrong sibling. The new assignment comes from the actual match site. -/
theorem reconciliation_uses_the_precise_marked_subtree :
    storedLeaf.erase = activeLeaf.erase ∧
      (restoreAnnotated (Record.empty.assign "pair" suppliedPair) 20
          [(held,Record.empty.assign "pair" storedPair)]).map
        (List.map fun row => (row.1,row.2.assignments.lookup "pair",row.2.assignments.lookup "child")) =
        some [(held,some storedPair,some storedLeaf)] := by cbv

theorem equal_merge_keeps_the_saved_mark :
    restoreAnnotated (Record.empty.assign "key" activeLeaf) 4
      [(held,Record.empty.assign "key" storedLeaf)] =
      some [(held,Record.empty.assign "key" storedLeaf)] := by cbv

private def priorMark := Record.empty.assign "key" storedLeaf
private def patchMark := Record.empty.assign "key" activeLeaf

/-- Equality of erased binding records does not license swapping the
operands of a merge when the selected marks are observable. -/
theorem reversing_an_equal_merge_changes_the_mark :
    priorMark.erase = patchMark.erase ∧
      (evaluate 3 (.merge priorMark patchMark)).map (fun record => record.assignments.lookup "key") =
        [some storedLeaf] ∧
      (evaluate 3 (.merge patchMark priorMark)).map (fun record => record.assignments.lookup "key") =
        [some activeLeaf] ∧ storedLeaf ≠ activeLeaf := by
  refine ⟨by cbv,by cbv,by cbv,?_⟩
  intro same
  cases same

private def withAlias : Record :=
  (Record.empty.assign "unrelated" storedLeaf).addEquality "child" "alias"

private def annotatedResult := withAlias.assign "child" storedLeaf
private def restoredFrame := AnnotatedRawFrameReadout.frame annotatedResult

/-- The annotated frame of a reached record fills the existing alias
class. An independent class with the same value does not join it. -/
theorem the_reached_frame_keeps_the_mark_and_not_a_spurious_alias :
    RawBindingReadout.resolve (RawBindingScopeExit.graph restoredFrame) ⟨[],"alias"⟩ = .value storedLeaf ∧
      (∃ group ∈ restoredFrame, "alias" ∈ group.members ∧ "child" ∈ group.members) ∧
      ¬ (∃ group ∈ restoredFrame, "alias" ∈ group.members ∧ "unrelated" ∈ group.members) := by
  constructor
  · change RawBindingReadout.resolve
      (RawBindingScopeExit.graph (AnnotatedRawFrameReadout.frame annotatedResult)) ⟨[],"alias"⟩ = .value storedLeaf
    rw [RawBindingReadout.resolve_eq_of_lookup (AnnotatedRawFrameReadout.frame_graph_reads annotatedResult),
      RawBindingReadout.resolve_unfold]
    cbv
  constructor
  · apply (AnnotatedRawFrameReadout.frame_has_exact_aliases ..).mpr
    constructor
    · cbv
      exact List.Mem.tail "unrelated" (List.Mem.tail "child" (List.Mem.head []))
    · cbv
      exact List.Mem.head ["alias"]
  · intro spurious
    have wrong := ((AnnotatedRawFrameReadout.frame_has_exact_aliases ..).mp spurious).2
    have separated : "unrelated" ∉ annotatedResult.erase.eqClassOrdered "alias" := by
      cbv
      change "unrelated" ∉ (["child","alias"] : List String)
      simp
    exact separated wrong

#print axioms a_loop_can_arise_only_after_conjoining_the_frames
#print axioms budget_cutoff_is_not_an_empty_restore
#print axioms duplicates_keep_the_unread_marked_atom
#print axioms reconciliation_uses_the_precise_marked_subtree
#print axioms equal_merge_keeps_the_saved_mark
#print axioms reversing_an_equal_merge_changes_the_mark
#print axioms the_reached_frame_keeps_the_mark_and_not_a_spurious_alias

end Controls

#print axioms accept_exact
#print axioms read_exact
#print axioms the_returned_atom_has_not_been_read
#print axioms deeper_reads_preserve_the_word
#print axioms prepare_annotated_projects
#print axioms restore_annotated_erases
#print axioms covered_annotated_restore_stable

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestoreRecords
