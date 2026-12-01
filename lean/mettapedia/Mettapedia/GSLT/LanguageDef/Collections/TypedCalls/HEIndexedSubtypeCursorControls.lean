import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeSourceCoordinates

/-!
# Separating examples on a live indexed subtype cursor

The first word is read from the real annotation index. The next
round reads both local and imported subtype occurrences. A new
open variable is carried in the reply without changing the pairing
of an old one.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval.Entry (Value)
open HEImportedPullApplicability
open HEImportedRawTypes (RelatedViews)
open HEOrderedApplicability (Inferred isTypeSearchLimit)
open HEPullApplicability (Pull)
open TypeReadSupply (Supply)
open RawBindingReconciliation (structural structural_renaming)
open OrderedSpaceReads (Reader ReaderRenamingOn editedReader editedReader_renaming supportOrder_renaming)
open RawBindingNarrowing (supportOrder)

private def capabilities : IndexedSpaceEdits.Capabilities :=
  ⟨fun _ => .localEquality,fun a b => some (a.erase == b.erase),fun a b => a.erase == b.erase⟩

private def index (atoms : List Atom) : IndexedSpaceEdits.Snapshot :=
  (IndexedSpaceEdits.replay capabilities (atoms.map (IndexedSpaceEdits.Edit.add ∘ Value.ofAtom)) .empty).getD .empty

private def reader (atoms : List Atom) : Reader :=
  editedReader capabilities (index atoms) supportOrder

private theorem related_reader (atoms : List Atom) (p : Equiv.Perm String) (live : List String) :
    ReaderRenamingOn p live structural structural 24 (reader atoms) (reader atoms) :=
  editedReader_renaming (fun names _ => structural_renaming names) 24 capabilities (index atoms)
    (supportOrder_renaming p live)

private def root (argument : Atom) : Atom := .expression [.symbol "Root",argument]
private def child (head : String) (first next : Atom) : Atom := .expression [.symbol head,first,next]
private def upper (low high : Atom) : Atom := .expression [.symbol ":<",low,high]
private def subject : Atom := .symbol "task"
private def annotation : Atom := .expression [.symbol ":",subject,root (.var "seed")]
private def own := [annotation,upper (root (.var "x")) (child "Local" (.var "x") (.var "extra"))]
private def imported := [upper (root (.var "y")) (child "Imported" (.var "y") (.var "else"))]
private def view : HEImportedRawTypes.Snapshot := ⟨reader own,fun _ => reader imported,[9],2,structural,24⟩
private def blocked : HEImportedRawTypes.Snapshot := {view with imports := fun _ _ _ _ => none}
private def stable : HEImportedRawTypes.Snapshot := {view with own := reader [annotation], imports := fun _ => reader []}
private def base := "result-type"
private def ground : AtomComparison.GroundEquality := (· == ·)
private def external : RetainedTypePayloads.ExternalView := fun kind key => .grounded (.custom kind key)
private def source := HERawInferenceFamilies.indexedAt view ⟨"type-match"⟩ external base ground 6
private def p : Equiv.Perm String := Equiv.swap "old" "moved-old"
private def live : List String := ["authored","old"]
private def first : Supply := ⟨live,0⟩
private def second : Supply := ⟨["authored","moved-old"],11⟩

private theorem keep_first : live ⊆ first.used := fun _ member => member
private theorem keep_second : live.map p ⊆ second.used := by
  have shape : live.map p = second.used := by cbv
  rw [shape]
  exact fun _ member => member

private theorem views : RelatedViews view view :=
  ⟨rfl,rfl,related_reader own,fun names keeping => .cons (related_reader imported names keeping) .nil⟩

theorem the_real_annotation_opens_related_symbolic_cursors :
    GrowingOpen p live (run view.read (beginTypes source first subject)).answer
      (run view.read (beginTypes source second subject)).answer := by
  exact HERawInferenceFamilies.indexed_symbol_opening views ⟨"type-match"⟩ external base base ground 6
    p live "task" first second keep_first keep_second

/-- This is the reached cursor after the seed occurrence has already
been delivered. No new spelling is fixed for the next discovered type. -/
private def cursor : ScopedSubtypeSearch.Cursor :=
  {ScopedSubtypeSearch.start [root (.var "old")] first with pending := []}

private def firstPull := (run view.read (step source first (.symbolic subject 2 cursor))).answer
private def secondPull :=
  (run view.read (step source second ((Cursor.symbolic subject 2 cursor).renameAt p second))).answer

theorem a_real_frontier_extends_the_nonidentity_map :
    GrowingPull p live firstPull secondPull := by
  apply HERawInferenceFamilies.indexed_cursor_pull views ⟨"type-match"⟩ external base base ground 6
    p live (.symbolic subject 2 cursor) first second
  · have support : (Cursor.symbolic subject 2 cursor).names = ["old"] := by cbv
    rw [support]
    intro name member
    exact List.mem_cons_of_mem _ member
  · exact keep_first
  · exact keep_second

private def selected (reply : Pull Inferred Cursor × Supply) : Option (String × List String) :=
  match reply.1 with
  | .item (.type (.expression (.symbol head :: args))) _ => some (head,atomListVariables args)
  | _ => none

theorem the_local_open_occurrence_precedes_the_import :
    (selected firstPull).map Prod.fst = some "Local" ∧
      (selected secondPull).map Prod.fst = some "Local" ∧
      (selected firstPull).map (fun item => item.2.head?) = some (some "old") ∧
      (selected secondPull).map (fun item => item.2.head?) = some (some "moved-old") := by
  exact ⟨by cbv,by cbv,by cbv,by cbv⟩

theorem the_new_spelling_requires_extending_the_old_map :
    ((selected secondPull).map Prod.snd == (selected firstPull).map (fun item => item.2.map p)) = false := by cbv

private def pendingImport (reply : Pull Inferred Cursor × Supply) : Bool :=
  match reply.1 with
  | .item _ later =>
    let observed := run view.read (step source reply.2 later)
    observed.reads.isEmpty && ((selected observed.answer).map Prod.fst == some "Imported")
  | _ => false

theorem taking_the_waiting_import_reads_no_new_frontier :
    pendingImport firstPull = true ∧ pendingImport secondPull = true :=
  ⟨by cbv,by cbv⟩

theorem an_unavailable_import_does_not_publish_a_local_frontier_prefix :
    ((run blocked.read (step source first (.symbolic subject 2 cursor))).answer).1 = .unavailable := by cbv

private def atLimit := {cursor with depth := 2}

private def limitTag (reply : Pull Inferred Cursor × Supply) : Bool :=
  match reply.1 with
  | .item (.failure _ diagnostic) _ => isTypeSearchLimit diagnostic
  | _ => false

theorem empty_frontier_at_the_limit_completes_but_a_new_round_reports_the_limit :
    ((run stable.read (step source first (.symbolic subject 2 atLimit))).answer).1 = .endOfStream ∧
      limitTag (run view.read (step source first (.symbolic subject 2 atLimit))).answer = true :=
  ⟨by cbv,by cbv⟩

#print axioms the_real_annotation_opens_related_symbolic_cursors
#print axioms a_real_frontier_extends_the_nonidentity_map
#print axioms the_local_open_occurrence_precedes_the_import
#print axioms the_new_spelling_requires_extending_the_old_map
#print axioms taking_the_waiting_import_reads_no_new_frontier
#print axioms an_unavailable_import_does_not_publish_a_local_frontier_prefix
#print axioms empty_frontier_at_the_limit_completes_but_a_new_round_reports_the_limit

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls
