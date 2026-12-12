module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeResumptionRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEQueryScanTransport
public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExitRenaming

/-!
# Freshening the checked child and reading back the actual range word

The checked child extends the existing map once. The return through
the native and saved scopes uses that same map for every exposure,
every private fill, and the final marked pair of value and frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates (extend_fresh_name)
open IndexedSpaceQuery (NameExtension)
open RawBindingScopeExit (Frame renameFrame renameVisibility renameVisibility_at contains_renamed renameFrame_cancel)
open Spec.Eval.Entry (Value)

theorem allocateCheck_related (p : Equiv.Perm String) (live : List String) (first second : Supply)
    (leftLayout rightLayout : ReturnLayout) (leftFrame rightFrame : Frame)
    (left : live ⊆ checkProtectedNames first leftLayout leftFrame)
    (right : live.map p ⊆ checkProtectedNames second rightLayout rightFrame) :
    let a := allocateCheck first leftLayout leftFrame
    let b := allocateCheck second rightLayout rightFrame
    ∃ next, NameExtension p live next (a.binder :: live) ∧ next a.binder = b.binder ∧
      a.binder :: live ⊆ a.supply.used ∧ (a.binder :: live).map next ⊆ b.supply.used := by
  let a := allocateCheck first leftLayout leftFrame
  let b := allocateCheck second rightLayout rightFrame
  have localFresh := allocated_check_is_private first leftLayout leftFrame
  have importFresh := allocated_check_is_private second rightLayout rightFrame
  obtain ⟨next,stable,paired⟩ := extend_fresh_name p live a.binder b.binder
    (fun present => localFresh.1 (left present)) (fun present => importFresh.1 (right present))
  refine ⟨next,⟨fun _ member => List.mem_cons_of_mem _ member,stable⟩,paired,?_,?_⟩
  · rw [localFresh.2.1]
    intro name member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (left earlier)
  · rw [List.map_cons,paired,List.map_congr_left stable,importFresh.2.1]
    intro name member
    rcases List.mem_cons.mp member with rfl | earlier
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (right earlier)

def renameReturned (p : Equiv.Perm String) (reply : Reply) : Reply :=
  (reply.1.rename p,renameFrame p reply.2)

theorem scope_contains_renamed (p : Equiv.Perm String) (scope : List String) :
    (scope.map p).contains = renameVisibility p scope.contains := by
  funext name
  obtain ⟨prior,rfl⟩ := p.surjective name
  simp only [contains_renamed, renameVisibility_at]

theorem Readback.renamed (p : Equiv.Perm String) {word : List ReturnAction} {source result : Reply}
    (read : Readback word source result) :
    Readback (word.map (ReturnAction.rename p)) (renameReturned p source) (renameReturned p result) := by
  induction read with
  | done result => exact .done _
  | @expose scope rest frame value projected kept target schedule exit _ ih =>
    change Readback (.expose (scope.map p) :: rest.map (ReturnAction.rename p)) (value.rename p,renameFrame p frame)
      (renameReturned p target)
    refine .expose (schedule := schedule.rename p) ?_ ih
    rw [scope_contains_renamed]
    exact exit.renamed p
  | @fill name rest value frame target _ ih =>
    change Readback (.fillPrivate (p name) :: rest.map (ReturnAction.rename p)) (value.rename p,renameFrame p frame)
      (renameReturned p target)
    refine .fill ?_
    rw [resultSlot_renamed]
    exact ih

private theorem renameReturned_cancel (p : Equiv.Perm String) (reply : Reply) :
    renameReturned p.symm (renameReturned p reply) = reply := by
  cases reply
  simp only [renameReturned, Value.rename_cancel, renameFrame_cancel]

private theorem returnWord_cancel (p : Equiv.Perm String) (word : List ReturnAction) :
    (word.map (ReturnAction.rename p)).map (ReturnAction.rename p.symm) = word := by
  induction word with
  | nil => rfl
  | cons first rest ih =>
    cases first <;> simp [ReturnAction.rename, List.map_map, Function.comp_def, ih]

theorem readback_renamed_iff (p : Equiv.Perm String) (word : List ReturnAction) (source result : Reply) :
    Readback (word.map (ReturnAction.rename p)) (renameReturned p source) (renameReturned p result) ↔
      Readback word source result := by
  constructor
  · intro read
    simpa only [renameReturned_cancel, returnWord_cancel] using read.renamed p.symm
  · exact Readback.renamed p

#print axioms allocateCheck_related
#print axioms Readback.renamed
#print axioms readback_renamed_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation
