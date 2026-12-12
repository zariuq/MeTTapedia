module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering

/-!
# A move beneath a binder is not an edit of the shared value

Two equal children contain the same bound index. The checked reorder
changes the tracked path, not the index or the value of the enclosing
atom. A later write at the obsolete path must not retire the moved child.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt childAt children)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Focus (extendFields)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication OccurrenceRetention

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

def elem : Pattern := .apply "port" [.bvar 0]
def copies := [elem,elem]
def inside := Pattern.mkBag copies
def bound := Pattern.lambda none inside
def swap : Equiv.Perm (Fin copies.length) := Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩
def initial : Store Nat := ⟨{0},fun _ => wire bound⟩
def atBag : Address Nat := (0,(CollectionWire.resolve bound [0]).getD [])
def fromChild := (CollectionWire.resolve inside [0,0]).getD []
def toChild :=
  (CollectionWire.resolve (Pattern.mkBag (reordered copies swap)) [extendFields swap 0,0]).getD []
def fromAddr : Address Nat := (0,atBag.2++fromChild)
def toAddr : Address Nat := (0,atBag.2++toChild)
def published := (publish? initial atBag copies none swap (fun _ => true)).getD initial

private theorem applied : publish? initial atBag copies none swap (fun _ => true) = some published := rfl

theorem equal_binder_children_move_without_changing_their_value :
    fromAddr ≠ toAddr ∧ published.read (0,[]) = initial.read (0,[]) ∧
      initial.read fromAddr = some (wire (.bvar 0)) ∧ published.read toAddr = some (wire (.bvar 0)) ∧
      retained fromAddr [edit atBag copies none swap] = false := by
  have seen : subtermAt inside [0,0] = some (.bvar 0) := rfl
  obtain ⟨src,dst,first,second,oldHit,newHit⟩ := published_child applied seen
  have sameFrom : fromChild = src := by simp [fromChild,inside,first]
  have sameTo : toChild = dst := by simp [toChild,second]
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · simpa only [fromAddr,sameFrom,atBag] using oldHit
  · simpa only [toAddr,sameTo,atBag] using newHit

def editOld : Write Nat := .put fromAddr (wire (.fvar "changed"))
def afterOld := (stage (fun _ => true) published [editOld]).getD published
private theorem editedOld : Batch (fun _ => true) published [editOld] afterOld :=
  (batch_exact ..).mp (by rfl)

theorem editing_the_old_slot_keeps_the_moved_child :
    afterOld.read fromAddr = some (wire (.fvar "changed")) ∧ (afterOld.read toAddr).isSome := by
  refine ⟨by decide +kernel,?_⟩
  exact published_child_then_retained applied (by rfl : subtermAt inside [0,0] = some (.bvar 0))
    (dst := toChild) rfl editedOld
    (show retained toAddr ([editOld]++[]) = true by decide +kernel)

def left : Pattern := .apply "left" []
def right : Pattern := .apply "right" []
def distinct := [left,right]
def exchange : Equiv.Perm (Fin distinct.length) := Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩
def fresh : Store Nat := ⟨{0},fun _ => wire (Pattern.mkBag distinct)⟩
def moved : Store Nat := ⟨{0},fun _ => wire (Pattern.mkBag [right,left])⟩
def ordered : Store Nat := ⟨{0},fun _ => wire (.collection .vec distinct none)⟩

theorem stale_order_ordered_fields_and_denial_are_not_reorders :
    Same (Pattern.mkBag distinct) (Pattern.mkBag [right,left]) ∧
    publish? moved (0,[]) distinct none exchange (fun _ => true) = none ∧
    publish? ordered (0,[]) distinct none exchange (fun _ => true) = none ∧
    publish? fresh (0,[]) distinct none exchange (fun _ => false) = none := by
  exact ⟨(reorders_in_context .hole distinct none exchange).canon_eq,rfl,rfl,rfl⟩

theorem duplicate_search_preserves_choices_not_first_origin :
    let query : List CollectionRoutes.Selector := [.member elem]
    let after := Pattern.mkBag (reordered copies swap)
    let moved := (CollectionRoutes.scan inside query).map (moveChild (extendFields swap))
    moved.Perm (CollectionRoutes.scan after query) ∧
      moved.head? = some [1] ∧ (CollectionRoutes.scan after query).head? = some [0] := by
  intro query after moved
  have hit : CollectionRoutes.scan inside query = [[0],[1]] := by
    rw [CollectionRoutes.scan]
    change (List.range 2).flatMap (fun i => _) = _
    rw [show List.range 2 = [0,1] by rfl]
    simp [inside,copies,Pattern.mkBag,childAt,children,CollectionRoutes.permitted,
      CollectionRoutes.scan]
  have same : after = inside := rfl
  refine ⟨scan_reordered copies none swap (.member elem) [],?_,?_⟩
  · change ((CollectionRoutes.scan inside query).map (moveChild (extendFields swap))).head? = _
    rw [hit]
    rfl
  · rw [same,hit]
    rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering.Controls
