module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSnapshotEquality

@[expose] public section

/-!
# The snapshot reads of a recursive payload comparison

The handles read by comparison need not be the handles in its arguments.
An assigned value can name a nested snapshot. Agreement on the complete
reached read word, not just on the two outer handles, preserves the
comparison. This is a logical retention condition, not a heap layout.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots.Footprint

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame)
open Equality (GroundDecision Request body evaluate compare)

def direct : Request → List GroundedValue
  | .snapshots left right => [left,right]
  | _ => []

def visited (ordinary : GroundDecision) (store : Store) : Nat → Request → List GroundedValue
  | 0,_ => []
  | depth + 1,request => direct request ++
    (run (evaluate ordinary store depth) (body ordinary store request)).reads.flatMap fun read =>
      visited ordinary store depth read.1

private theorem body_agrees_on_direct (ordinary : GroundDecision) (before after : Store) (request : Request)
    (preserved : ∀ token ∈ direct request, load? after token = load? before token) :
    body ordinary after request = body ordinary before request := by
  cases request with
  | values => rfl
  | children left right => cases left <;> cases right <;> rfl
  | fields left right keys => cases keys <;> simp only [body]
  | snapshots left right =>
    have leftRead := preserved left (by simp [direct])
    have rightRead := preserved right (by simp [direct])
    simp only [body,leftRead,rightRead]

/-- Retaining the reads of the first computation suffices for exact
replay. The comparison neither follows a new path nor overlooks a
missing answer along the old one. -/
theorem retained_footprint_replays (ordinary : GroundDecision) (before after : Store)
    (depth : Nat) (request : Request)
    (preserved : ∀ token ∈ visited ordinary before depth request, load? after token = load? before token) :
    evaluate ordinary after depth request = evaluate ordinary before depth request := by
  induction depth generalizing request with
  | zero => rfl
  | succ depth ih =>
    rw [evaluate,evaluate]
    rw [body_agrees_on_direct ordinary before after request (fun token present =>
      preserved token (List.mem_append_left _ present))]
    apply congrArg Observation.answer
    apply run_eq_of_agrees
    intro read member
    refine (ih read.1 ?_).trans (run_agrees _ _ read member)
    intro token found
    exact preserved token (List.mem_append_right _ (List.mem_flatMap.mpr ⟨read,member,found⟩))

theorem retained_payloads_compare (ordinary : GroundDecision) (before after : Store) (depth : Nat)
    (left right : Value) (preserved : ∀ token ∈ visited ordinary before depth (.values left right),
      load? after token = load? before token) : compare ordinary after depth left right = compare ordinary before depth left right :=
  retained_footprint_replays ordinary before after depth _ preserved

def pairHandle : Value → Option GroundedValue
  | .expression _ [_,.grounded token] => some token
  | _ => none

def packetHandles : Value → List GroundedValue
  | .expression _ pairs => pairs.filterMap pairHandle
  | _ => []

private theorem read_pair_agrees (before after : Store) (pair : Value)
    (preserved : ∀ token, pairHandle pair = some token → load? after token = load? before token) :
    readPair after pair = readPair before pair := by
  cases pair with
  | symbol _ | var _ | grounded _ => rfl
  | expression status values =>
    rcases values with _ | ⟨first,_ | ⟨second,_ | ⟨third,rest⟩⟩⟩
    · rfl
    · rfl
    · cases second with
      | symbol _ | var _ | expression _ _ => rfl
      | grounded token =>
        simp only [readPair,preserved token rfl]
    · cases second <;> rfl

private theorem read_pairs_agree (before after : Store) (pairs : List Value)
    (preserved : ∀ token ∈ pairs.filterMap pairHandle, load? after token = load? before token) :
    readPairs after pairs = readPairs before pairs := by
  induction pairs with
  | nil => rfl
  | cons first later ih =>
    have head : readPair after first = readPair before first := read_pair_agrees before after first (fun token read =>
      preserved token (List.mem_filterMap.mpr ⟨first,List.mem_cons_self,read⟩))
    have tail : readPairs after later = readPairs before later := by
      apply ih
      intro token present
      obtain ⟨pair,listed,names⟩ := List.mem_filterMap.mp present
      exact preserved token (List.mem_filterMap.mpr ⟨pair,List.mem_cons_of_mem _ listed,names⟩)
    simp only [readPairs,head,tail]

/-- Decoding needs the bindings behind the pair tokens. Later uses of the
values in the decoded word may read more handles; decoding alone is not
a sufficient lifetime test for an enclosing held answer. -/
theorem retained_packet_decodes (before after : Store) (packet : Value)
    (preserved : ∀ token ∈ packetHandles packet, load? after token = load? before token) :
    readPacket after packet = readPacket before packet := by
  cases packet with
  | symbol _ | var _ | grounded _ => rfl
  | expression _ pairs => exact read_pairs_agree before after pairs preserved

namespace Controls

attribute [local cbv_opaque] handle
attribute [local cbv_eval] Equality.load_issued_handle Equality.handle_has_snapshot_tag

def ordinary : GroundDecision := fun l r => some ((Value.grounded l).erase == (Value.grounded r).erase)
def single (name : String) (value : Value) : Frame := [⟨[name],name,some value⟩]
def oldLeaf : Frame := single "x" (.symbol "A")
def otherLeaf : Frame := single "x" (.symbol "B")
def nested (index : Nat) : Frame := single "inside" (.expression .held [.grounded (handle index)])
def first : Value := .grounded (handle 2)
def second : Value := .grounded (handle 3)
def full : Store := [oldLeaf,oldLeaf,nested 0,nested 1,single "unused" (.symbol "old")]
def elsewhere : Store := [oldLeaf,oldLeaf,nested 0,nested 1,[]]
def damaged : Store := [oldLeaf,otherLeaf,nested 0,nested 1,[]]

theorem reads_include_nested_occurrences_but_not_the_unused_slot :
    visited ordinary full 24 (.values first second) =
      [handle 2,handle 3,handle 0,handle 1,handle 0,handle 1] := by cbv

theorem released_unread_payload_does_not_change_the_decision :
    compare ordinary full 24 first second = some true ∧
      compare ordinary elsewhere 24 first second = some true := by
  have kept : ∀ token ∈ visited ordinary full 24 (.values first second), load? elsewhere token = load? full token := by
    intro token read
    rw [reads_include_nested_occurrences_but_not_the_unused_slot] at read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at read
    rcases read with rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
  exact ⟨by cbv,(retained_payloads_compare ordinary full elsewhere 24 first second kept).trans (by cbv)⟩

theorem keeping_the_outer_handles_does_not_keep_the_nested_decision :
    load? full (handle 2) = load? damaged (handle 2) ∧
      load? full (handle 3) = load? damaged (handle 3) ∧
      compare ordinary full 24 first second = some true ∧
      compare ordinary damaged 24 first second = some false := by cbv

def heldPacket : Value := .expression .active [pair (.symbol "kept") (handle 2)]

theorem a_decodable_packet_can_still_lose_a_nested_dependency :
    readPacket damaged heldPacket = some [(.symbol "kept",nested 0)] ∧
      compare ordinary damaged 24 first second ≠ compare ordinary full 24 first second := by
  have retained : ∀ token ∈ packetHandles heldPacket, load? damaged token = load? full token := by
    intro token inside
    have keys : packetHandles heldPacket = [handle 2] := rfl
    rw [keys] at inside
    obtain rfl := List.mem_singleton.mp inside
    exact keeping_the_outer_handles_does_not_keep_the_nested_decision.1.symm
  refine ⟨(retained_packet_decodes full damaged heldPacket retained).trans (by cbv),?_⟩
  obtain ⟨_,_,equal,different⟩ := keeping_the_outer_handles_does_not_keep_the_nested_decision
  rw [equal,different]
  decide

#print axioms reads_include_nested_occurrences_but_not_the_unused_slot
#print axioms released_unread_payload_does_not_change_the_decision
#print axioms keeping_the_outer_handles_does_not_keep_the_nested_decision
#print axioms a_decodable_packet_can_still_lose_a_nested_dependency

end Controls

#print axioms retained_footprint_replays
#print axioms retained_payloads_compare
#print axioms retained_packet_decodes

end Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots.Footprint
