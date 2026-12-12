module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryReadback

/-!
# Round trip of one among equal root values

One parcel crosses into a nested shelf, then crosses out under a new
outer ID. The other equal root and the equal part elsewhere in the
room retain their positions. The outer bag comes back; the old
occurrence does not.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryControls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange
open RuleDomains.ClosedValues (ground)
open OuterCollectionMovement CollectionBoundaryReadback
open CollectionMovement.Addressing (Site)

def item := Pattern.apply "parcel" [Pattern.apply "credit" []]
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def room (xs : List Pattern) := Pattern.apply "room" [Pattern.apply "shelf" [bag xs],item]

def entry : Store Nat := ⟨{0,1,2},fun id => if id = 2 then wire (room []) else wire item⟩
def shelf := (CollectionWire.resolve (room []) [0,0]).getD []
def addr : Address Nat := (2,shelf)
def allowBoth : Write Nat → Bool := fun _ => true
def portable (p : Pattern) := some p
def permit (_ _ _ : Pattern) := true

def received : Arrival := ⟨item,bag [item]⟩

def into : List (Write Nat) := [.erase 0,.put addr (wire received.destination)]
def mid := (stage allowBoth entry into).getD entry

private def entrySite : Site anywhere entry (bag []) :=
  ⟨addr,by decide +kernel,rfl⟩
private def midSite : Site anywhere mid (bag [item]) :=
  ⟨addr,by decide +kernel,rfl⟩

def departed : Departure := ⟨⟨.slot 0,item,bag []⟩,item⟩
def outof : List (Write Nat) :=
  [.put addr (wire departed.selected.remaining),.insert 3 (wire departed.delivered)]
def final := (stage allowBoth mid outof).getD mid

def firstKnowledge := [(wire item,wire item),(wire (bag []),wire (bag []))]
def finalKnowledge := firstKnowledge ++ [(wire (bag [item]),wire (bag [item]))]

private theorem mayIn : receive item portable permit item (bag []) .member = some received := by decide_cbv
private theorem mayOut : departed ∈ depart portable permit (bag [item]) (.member item) := by decide_cbv

private theorem round_trip_firings :
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (receivingRules item portable permit .member)) ground
      (state () [] entry) (state () firstKnowledge mid) allowBoth ∧
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (departingRules portable permit (.member item))) ground
      (state () firstKnowledge mid) (state () finalKnowledge final) allowBoth := by
  have inserted : Batch allowBoth entry into mid := (batch_exact ..).mp (by rfl)
  have exported : Batch allowBoth mid outof final := (batch_exact ..).mp (by rfl)
  have first : ground.Models (a:=()) (b:=()) () firstKnowledge := by
    intro eq mem
    simp only [firstKnowledge,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  exact ⟨publish_in 0 entrySite (by decide +kernel) rfl (by decide +kernel)
    item portable permit .member mayIn [] (by intro eq mem; cases mem) allowBoth inserted,
    publish_out midSite 3 (by decide +kernel) portable permit (.member item) mayOut firstKnowledge first allowBoth exported⟩

/-- Neither the equal root at 1 nor the equal payload in the other
port needs to be removed or reinserted to implement the move. -/
theorem round_trip_preserves_other_occurrences :
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (receivingRules item portable permit .member)) ground
      (state () [] entry) (state () firstKnowledge mid) allowBoth ∧
    Fires (E:=LiteralTakePlan.E) (.parts anywhere (departingRules portable permit (.member item))) ground
      (state () firstKnowledge mid) (state () finalKnowledge final) allowBoth ∧
    mid.label 2 = wire (room [item]) ∧ final.label 2 = entry.label 2 ∧
    mid.read (1,[]) = some (wire item) ∧ final.read (1,[]) = some (wire item) :=
  ⟨round_trip_firings.1,round_trip_firings.2,rfl,rfl,rfl,rfl⟩

theorem counted_contents_survive_both_crossings :
    combinedBag mid addr = combinedBag entry addr ∧ combinedBag final addr = combinedBag mid addr := by
  have inserted : Batch allowBoth entry into mid := (batch_exact ..).mp (by rfl)
  have exported : Batch allowBoth mid outof final := (batch_exact ..).mp (by rfl)
  have selected : departed.selected ∈ CollectionMovement.take (bag [item]) (.member item) :=
    ((depart_exact ..).mp mayOut).1
  exact ⟨(observed_inward item [] rfl rfl inserted).2,
    (observed_outward item item [item] [] (.slot 0) selected rfl exported).2⟩

theorem set_destination_can_absorb_the_moved_class :
    let inside := Pattern.collection .hashSet [item] none
    receive item portable permit item inside .member = some ⟨item,inside⟩ := by decide_cbv

theorem same_outer_bag_different_live_receipt :
    outside final 2 = outside entry 2 ∧
    entry.read (0,[]) = some (wire item) ∧ final.read (0,[]) = none ∧
    final.read (3,[]) = some (wire item) := by
  have inserted : Batch allowBoth entry into mid := (batch_exact ..).mp (by rfl)
  have exported : Batch allowBoth mid outof final := (batch_exact ..).mp (by rfl)
  refine ⟨?_,rfl,rfl,rfl⟩
  exact ((outward_readback exported).2.2.trans ((inward_readback inserted).2.2).symm)

/-- Allocation checks the live space, not the history of the numeric
slot. A client promising historical freshness needs a birth identity. -/
theorem current_freshness_is_not_historical_freshness :
    entry.read (0,[]) = some (wire item) ∧ mid.read (0,[]) = none ∧
    (stage allowBoth mid [.put addr (wire (bag [])),.insert 0 (wire item)]).map
      (fun store => store.read (0,[])) = some (some (wire item)) :=
  ⟨rfl,rfl,rfl⟩

def allowErase : Write Nat → Bool
  | .erase _ => true
  | _ => false

def allowPut : Write Nat → Bool
  | .put .. => true
  | _ => false

theorem no_partial_publication :
    stage allowErase entry into = none ∧
    stage allowPut mid outof = none ∧
    stage allowBoth entry [.erase 2,.put addr (wire (bag [item]))] = none ∧
    stage allowBoth mid [.put addr (wire (bag [])),.insert 1 (wire item)] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A variable beneath the collection's binder cannot be published
as a root as-is. Supplying an explicit closed value is different. -/
theorem bound_member_needs_transport :
    depart portable permit (bag [.bvar 0]) (.member (.bvar 0)) = [] ∧
    (depart (fun _ => some item) permit (bag [.bvar 0]) (.member (.bvar 0))).map Departure.delivered =
      [item] := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryControls
