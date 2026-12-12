module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement

import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.Repr
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# Moving between a collection and one of its members

The destination lies below the source collection, so two writes to
the original paths are not a separated batch. Select the receiver in
the entry collection, rebuild that member, then replace it at its
surviving key. Publish the enclosing collection once.

A slot names a physical bag/sequence member. A set key names its
canonical class; taking that class also consumes any receiver of the
same class. A set replacement updates the class, not one spelling of it.
For outward movement, first rebuild the departing member's container,
then place the selected value into the privately rebuilt parent.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedCollectionMovement

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
  (canon canon_idempotent canon_collection arrange Presents presents_of_arrange_eq)
open Mettapedia.OSLF.Framework.RedexPosition (Position childAt children withChildAt plug subtermAt)
open CollectionRoutes (Selector)
open CollectionMovement (MemberId Move Pick moves take place)
open CollectionGradeGeometry (afterTake memberAt)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)

def replaceMember : Pattern → MemberId → Pattern → Option Pattern
  | .collection .hashSet xs none, .memberClass key, value =>
    (SetMemberEdits.edit xs key value).map fun ys => .collection .hashSet ys none
  | .collection k xs none, .slot i, value =>
    if k ≠ .hashSet ∧ i < xs.length then some (.collection k (xs.set i value) none)
    else none
  | _, _, _ => none

theorem replaceMember_defined {parent member_ : Pattern} {key : MemberId}
    (found : memberAt parent key = some member_) (replacement : Pattern) :
    ∃ next, replaceMember parent key replacement = some next := by
  cases parent <;> try cases found
  case collection k xs tail =>
    cases tail with
    | some _ => cases key <;> simp [memberAt] at found
    | none =>
      cases key with
      | slot i =>
        have notSet : k ≠ .hashSet := by
          intro same
          subst k
          simp [memberAt] at found
        have lookup : xs[i]? = some member_ := by simpa [memberAt, notSet] using found
        have bound := (List.getElem?_eq_some_iff.mp lookup).choose
        exact ⟨.collection k (xs.set i replacement) none, by simp [replaceMember, notSet, bound]⟩
      | memberClass key =>
        cases k <;> simp only [memberAt] at found <;> try contradiction
        case hashSet =>
          by_cases present : key ∈ xs.map canon
          · obtain ⟨object, _, same⟩ := List.mem_map.mp present
            have canonical : canon key = key := by rw [← same, canon_idempotent]
            have avail : (SetMemberEdits.edit xs key replacement).isSome :=
              (SetMemberEdits.present_iff ..).mpr (by simpa [SetMemberEdits.has, canonical] using present)
            obtain ⟨changed, installed⟩ := Option.isSome_iff_exists.mp avail
            exact ⟨.collection .hashSet changed none, by simp [replaceMember, installed]⟩
          · simp [present] at found

structure Entry where
  move : Move
  receiver : Pattern
  oldDestination : Pattern
  next : Pattern
  deriving DecidableEq

def enter (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement) (receiver : MemberId) (inside : Position)
    (parent : Pattern) : List Entry :=
  ((memberAt parent receiver).bind fun member_ =>
    (subtermAt member_ inside).map fun destination => (member_,destination)).toList.flatMap
    fun (member_,destination) =>
      (moves carry grant parent destination choose where_).filterMap fun move => do
        if move.origin = receiver then none else
          let replaced ← plug member_ inside move.destination
          let next ← replaceMember move.remaining (afterTake move.origin receiver) replaced
          return ⟨move,member_,destination,next⟩

theorem enter_exact (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector) (where_ : CollectionMovement.Placement)
    (receiver : MemberId) (inside : Position) (parent : Pattern) (e : Entry) :
    e ∈ enter carry grant choose where_ receiver inside parent ↔
      memberAt parent receiver = some e.receiver ∧
      subtermAt e.receiver inside = some e.oldDestination ∧
      e.move ∈ moves carry grant parent e.oldDestination choose where_ ∧
      e.move.origin ≠ receiver ∧
      ∃ rebuilt, plug e.receiver inside e.move.destination = some rebuilt ∧
        replaceMember e.move.remaining (afterTake e.move.origin receiver) rebuilt = some e.next := by
  simp only [enter, List.mem_flatMap, Option.mem_toList, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.exists, List.mem_filterMap]
  constructor
  · rintro ⟨member_,destination,⟨found, memberAt_, actual, part, eq⟩,move,legal,finished⟩
    have sameMember : found = member_ := congrArg Prod.fst eq
    have sameDestination : actual = destination := congrArg Prod.snd eq
    subst found
    subst actual
    by_cases same : move.origin = receiver
    · simp [same] at finished
    · obtain ⟨rebuilt, plugged, successor, installed, rfl⟩ :
          ∃ rebuilt, plug member_ inside move.destination = some rebuilt ∧
            ∃ successor, replaceMember move.remaining (afterTake move.origin receiver)
              rebuilt = some successor ∧ ⟨move,member_,destination,successor⟩ = e :=
        by simpa [same, Option.bind_eq_some_iff] using finished
      exact ⟨memberAt_,part,legal,same,rebuilt,plugged,installed⟩
  · rintro ⟨memberAt_,part,legal,different,rebuilt,plugged,installed⟩
    exact ⟨e.receiver,e.oldDestination,⟨e.receiver,memberAt_,e.oldDestination,part,rfl⟩,
      e.move,legal,by simp [different,plugged,installed]⟩

/-- In the private residue the receiver still denotes the actual member
read on entry. In particular this is not lookup at its old slot after
the take, and it is not finding another equal sibling by value. -/
theorem receiver_survives (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector) (where_ : CollectionMovement.Placement)
    (receiver : MemberId) (inside : Position) (parent : Pattern) (e : Entry)
    (admitted : e ∈ enter carry grant choose where_ receiver inside parent) :
    memberAt e.move.remaining (afterTake e.move.origin receiver) = some e.receiver := by
  obtain ⟨original,_,moved,apart,_⟩ := (enter_exact ..).mp admitted
  have picked := (CollectionMovement.moves_exact ..).mp moved
  have shape := CollectionMovement.take_taken picked.1
  have good : (memberAt parent receiver).isSome = true := by simp [original]
  exact (CollectionGradeGeometry.taken_survivor shape receiver (Ne.symm apart) good).trans original

theorem not_into_consumed (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector) (where_ : CollectionMovement.Placement)
    (inside : Position) (parent : Pattern) (e : Entry) :
    e ∉ enter carry grant choose where_ e.move.origin inside parent :=
  fun seen => ((enter_exact ..).mp seen).2.2.2.1 rfl

/-- Every checked take and placement into a surviving member gives an
enclosing replacement. The compound edit has no extra shape refusal
after the already validated path and receiver have been recovered. -/
theorem exists_entry (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) (receiver : MemberId) (inside : Position)
    (parent receiverValue before : Pattern) (m : Move)
    (reached : memberAt parent receiver = some receiverValue)
    (path : subtermAt receiverValue inside = some before)
    (allowed : m ∈ moves carry grant parent before choose where_)
    (apart : m.origin ≠ receiver) :
    ∃ e ∈ enter carry grant choose where_ receiver inside parent, e.move = m := by
  have picked := (CollectionMovement.moves_exact ..).mp allowed
  have alive : (memberAt parent receiver).isSome = true := by simp [reached]
  have rest := (CollectionGradeGeometry.taken_survivor (CollectionMovement.take_taken picked.1)
    receiver apart.symm alive).trans reached
  obtain ⟨rebuilt, plugged⟩ := GuardedCollectionPublication.can_rebuild inside path m.destination
  obtain ⟨next, installed⟩ := replaceMember_defined rest rebuilt
  exact ⟨⟨m,receiverValue,before,next⟩,
    (enter_exact ..).mpr ⟨reached,path,allowed,apart,rebuilt,plugged,installed⟩, rfl⟩

def localRule (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector) (where_ : CollectionMovement.Placement)
    (receiver : MemberId) (inside : Position) (parent : Pattern) : List Pattern :=
  (enter carry grant choose where_ receiver inside parent).map Entry.next

/-- The semantic movement grant has already been checked on the actual
source and receiver. The physical publisher authorizes one replacement
of the enclosing part; neither private edit becomes a store state. -/
theorem publish {O : Type} [DecidableEq O] (s : Store O) (mode : Policy)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement) (receiver : MemberId) (inside : Position)
    (parent : Pattern) (e : Entry) (admitted : e ∈ enter carry grant choose where_ receiver inside parent)
    (port : CollectionMovement.Addressing.Site mode s parent) (result : Tree)
    (physical : Edit (s.label port.address.1) port.address.2 (wire e.next) result)
    (can : Write O → Bool) (authority : can (.put port.address (wire e.next)) = true) :
    Fires (E := CollectionPublication.E) (.parts mode
        (CollectionPublication.program (localRule carry grant choose where_ receiver inside))) ground
      ⟨(),k,s.live,s.label⟩ ⟨(),k ++ [(wire parent,wire parent)],s.live,Function.update s.label port.address.1 result⟩ can := by
  exact CollectionPublication.putLiteral s k can mode
    (CollectionPublication.program (localRule carry grant choose where_ receiver inside)) (wire parent) (wire e.next)
    ⟨parent,e.next,List.mem_map_of_mem admitted,rfl⟩ port.address result valid port.live port.read physical authority

structure Departure where
  pick : Pick
  carried : Pattern
  container : Pattern
  source : Pattern
  residue : Pattern
  next : Pattern
  deriving DecidableEq

/-- The grant is on the entry source and destination, not on the
residue. The insertion uses the already rebuilt parent. -/
def exit (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement)
    (holder : MemberId) (inside : Position) (parent : Pattern) : List Departure :=
  ((memberAt parent holder).bind fun member_ =>
    (subtermAt member_ inside).map fun source => (member_,source)).toList.flatMap
    fun (member_,source) =>
      (take source choose).filterMap fun pick => do
        let carried ← carry pick.value
        if !grant source parent pick.value carried then none else
          let replaced ← plug member_ inside pick.remaining
          let residue ← replaceMember parent holder replaced
          let next ← place residue where_ carried
          return ⟨pick,carried,member_,source,residue,next⟩

theorem exit_exact (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) (holder : MemberId) (inside : Position)
    (parent : Pattern) (e : Departure) :
    e ∈ exit carry grant choose where_ holder inside parent ↔
      memberAt parent holder = some e.container ∧
      subtermAt e.container inside = some e.source ∧
      e.pick ∈ take e.source choose ∧
      carry e.pick.value = some e.carried ∧
      grant e.source parent e.pick.value e.carried = true ∧
      (∃ rebuilt, plug e.container inside e.pick.remaining = some rebuilt ∧
        replaceMember parent holder rebuilt = some e.residue) ∧
      place e.residue where_ e.carried = some e.next := by
  simp only [exit, List.mem_flatMap, Option.mem_toList, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.exists, List.mem_filterMap, Option.bind_eq_bind]
  constructor
  · rintro ⟨member_,source,⟨found, memberAt_, actual, part, eq⟩,pick,taken,done_⟩
    have sameMember : found = member_ := congrArg Prod.fst eq
    have sameSource : actual = source := congrArg Prod.snd eq
    subst found
    subst actual
    obtain ⟨carried, produced, finished⟩ := done_
    cases decision : grant source parent pick.value carried
    · simp [decision] at finished
    · obtain ⟨rebuilt, plugged, residue, installed, next, placed, rfl⟩ :
          ∃ rebuilt, plug member_ inside pick.remaining = some rebuilt ∧
            ∃ residue, replaceMember parent holder rebuilt = some residue ∧
              ∃ next, place residue where_ carried = some next ∧
                ⟨pick,carried,member_,source,residue,next⟩ = e :=
        by simpa [decision, Option.bind_eq_some_iff] using finished
      exact ⟨memberAt_,part,taken,produced,decision,⟨rebuilt,plugged,installed⟩,placed⟩
  · rintro ⟨memberAt_,part,taken,produced,yes,⟨rebuilt,plugged,installed⟩,placed⟩
    exact ⟨e.container,e.source,⟨e.container,memberAt_,e.source,part,rfl⟩,
      e.pick,taken,by simp [produced,yes,plugged,installed,placed]⟩

/-- Rebuilding a member preserves the parent's insertion interface.
In particular, it does not change any available sequence gap. -/
theorem placement_availability {parent residue rebuilt value : Pattern} {holder : MemberId}
    {where_ : CollectionMovement.Placement}
    (changed : replaceMember parent holder rebuilt = some residue) :
    (place residue where_ value).isSome = (place parent where_ value).isSome := by
  cases parent <;> try cases changed
  case collection kind xs tail =>
    cases tail with
    | some _ => cases holder <;> simp [replaceMember] at changed
    | none =>
      cases holder with
      | slot i =>
        by_cases ok : kind ≠ .hashSet ∧ i < xs.length
        · have same : .collection kind (xs.set i rebuilt) none = residue :=
            by simpa [replaceMember, ok] using changed
          subst residue
          cases kind <;> cases where_ <;> simp [place]
          split <;> rfl
        · simp [replaceMember, ok] at changed
      | memberClass key =>
        cases kind <;> try cases changed
        case hashSet =>
          obtain ⟨ys, _, rfl⟩ := Option.map_eq_some_iff.mp changed
          cases where_ <;> simp [place]

theorem exists_departure (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) (holder : MemberId) (inside : Position)
    (parent container source carried : Pattern) (pick : Pick)
    (reached : memberAt parent holder = some container)
    (path : subtermAt container inside = some source) (taken : pick ∈ take source choose)
    (delivered : carry pick.value = some carried) (permitted : grant source parent pick.value carried = true)
    (gap : (place parent where_ carried).isSome = true) :
    ∃ e ∈ exit carry grant choose where_ holder inside parent, e.pick = pick := by
  obtain ⟨rebuilt, plugged⟩ := GuardedCollectionPublication.can_rebuild inside path pick.remaining
  obtain ⟨residue, installed⟩ := replaceMember_defined reached rebuilt
  obtain ⟨next, placed⟩ := Option.isSome_iff_exists.mp ((placement_availability installed).trans gap)
  exact ⟨⟨pick,carried,container,source,residue,next⟩,
    (exit_exact ..).mpr ⟨reached,path,taken,delivered,permitted,⟨rebuilt,plugged,installed⟩,placed⟩, rfl⟩

theorem received_member (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) (holder : MemberId) (inside : Position)
    (parent : Pattern) (e : Departure) (admitted : e ∈ exit carry grant choose where_ holder inside parent) :
    memberAt e.next (CollectionGradeGeometry.incoming e.residue where_ e.carried) =
      some (CollectionGradeGeometry.incomingValue e.residue where_ e.carried) := by
  have placed := (exit_exact ..).mp admitted
  exact CollectionGradeGeometry.incoming_read (CollectionGradeGeometry.placed_shape placed.2.2.2.2.2.2)

def exitRule (carry : Pattern → Option Pattern)
    (grant : Pattern → Pattern → Pattern → Pattern → Bool) (choose : Selector)
    (where_ : CollectionMovement.Placement) (holder : MemberId) (inside : Position)
    (parent : Pattern) : List Pattern :=
  (exit carry grant choose where_ holder inside parent).map Departure.next

theorem publish_exit {O : Type} [DecidableEq O] (s : Store O) (mode : Policy)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (where_ : CollectionMovement.Placement) (holder : MemberId) (inside : Position)
    (parent : Pattern) (e : Departure) (admitted : e ∈ exit carry grant choose where_ holder inside parent)
    (port : CollectionMovement.Addressing.Site mode s parent) (result : Tree)
    (physical : Edit (s.label port.address.1) port.address.2 (wire e.next) result)
    (can : Write O → Bool) (authority : can (.put port.address (wire e.next)) = true) :
    Fires (E := CollectionPublication.E) (.parts mode
        (CollectionPublication.program (exitRule carry grant choose where_ holder inside))) ground
      ⟨(),k,s.live,s.label⟩ ⟨(),k ++ [(wire parent,wire parent)],s.live,Function.update s.label port.address.1 result⟩ can := by
  exact CollectionPublication.putLiteral s k can mode
    (CollectionPublication.program (exitRule carry grant choose where_ holder inside)) (wire parent) (wire e.next)
    ⟨parent,e.next,List.mem_map_of_mem admitted,rfl⟩ port.address result valid port.live port.read physical authority

namespace OrderedRoundTrip

def vector (xs : List Pattern) : Pattern := .collection .vec xs none
def permit (_ _ _ _ : Pattern) := true

/-- In the same scope, leaving the sequence at the inserted slot and
returning to the original parent gap restores even its physical order.
The theorem selects both real proposals; it is not just list equality
between two precomputed answers. -/
theorem exact (xs ys : List Pattern) (i j k : Nat) (source : i < xs.length)
    (receiver : j < xs.length) (apart : i ≠ j) (gap : k ≤ ys.length)
    (shape : xs[j] = .collection .vec ys none) :
    ∃ entered ∈ enter some (fun _ _ _ _ => true) (.field i) (.gap k) (.slot j) [] (.collection .vec xs none),
      ∃ departed ∈ exit some (fun _ _ _ _ => true) (.field k) (.gap i)
        (afterTake (.slot i) (.slot j)) [] entered.next, departed.next = .collection .vec xs none := by
  let value := xs[i]
  let kept := xs.eraseIdx i
  let slot := if j < i then j else j - 1
  let filled := ys.insertIdx k value
  let updated := kept.set slot (vector filled)
  have size : kept.length = xs.length - 1 := List.length_eraseIdx_of_lt source
  have bound : slot < kept.length := by
    rw [size]
    dsimp [slot]
    split <;> omega
  have there : kept[slot]? = some (vector ys) := by
    change (xs.eraseIdx i)[if j < i then j else j-1]? = some (vector ys)
    by_cases earlier : j < i
    · rw [ite_eq_left earlier, List.getElem?_eraseIdx_of_lt earlier, List.getElem?_eq_getElem receiver, shape]
      rfl
    · have ge : i ≤ j - 1 := by omega
      rw [ite_eq_right earlier, List.getElem?_eraseIdx_of_ge ge, show j - 1 + 1 = j by omega,
        List.getElem?_eq_getElem receiver, shape]
      rfl
  have held : kept[slot] = vector ys :=
    Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans there)
  have restored : updated.set slot (vector ys) = kept := by
    dsimp [updated]
    rw [List.set_set, ← held, List.set_getElem_self]
  have stable : slot < updated.length := by simpa [updated] using bound
  have atInner : (ys.insertIdx k value)[k]? = some value := by rw [List.getElem?_insertIdx_self, ite_eq_left gap]
  obtain ⟨innerSlot, innerValue⟩ := List.getElem?_eq_some_iff.mp atInner
  have removedInner :
      ⟨.slot k,value,vector ys⟩ ∈ take (vector filled) (.field k) := by
    have found := CollectionMovement.take_vector_at (ys.insertIdx k value) k innerSlot
    rw [innerValue, List.eraseIdx_insertIdx_self] at found
    exact found
  let inward : Move := ⟨.slot i,value,value,vector kept,vector filled⟩
  let entered : Entry := ⟨inward,vector ys,vector ys,vector updated⟩
  let departed : Departure :=
    ⟨⟨.slot k,value,vector ys⟩,value,vector filled,vector filled,vector kept,vector xs⟩
  have move : inward ∈ moves some permit (vector xs) (vector ys) (.field i) (.gap k) :=
    (CollectionMovement.moves_exact ..).mpr ⟨CollectionMovement.take_vector_at xs i source,
      rfl,rfl,CollectionGradeGeometry.place_vector_at ys k value gap⟩
  have staged : entered ∈ enter some permit (.field i) (.gap k) (.slot j) [] (vector xs) := by
    apply (enter_exact ..).mpr
    refine ⟨?_,rfl,move,?_,vector filled,rfl,?_⟩
    · simp [entered, vector, memberAt, List.getElem?_eq_getElem receiver, shape]
    · simpa [entered,inward] using apart
    · change replaceMember (vector kept) (.slot slot) (vector filled) = some (vector updated)
      simp [vector,replaceMember,bound,updated]
  have allowedGap : i ≤ kept.length := by omega
  have restoredParent :
      place (vector kept) (.gap i) value = some (vector xs) := by
    change place (.collection .vec kept none) (.gap i) value = some (vector xs)
    rw [CollectionGradeGeometry.place_vector_at kept i value allowedGap]
    exact congrArg (fun terms => some (vector terms)) (List.insertIdx_eraseIdx_getElem source)
  have exported : departed ∈ exit some permit (.field k) (.gap i)
      (afterTake (.slot i) (.slot j)) [] entered.next := by
    apply (exit_exact ..).mpr
    refine ⟨?_,rfl,removedInner,rfl,rfl,⟨vector ys,rfl,?_⟩,restoredParent⟩
    · change memberAt (vector updated) (.slot slot) = some (vector filled)
      exact List.getElem?_set_self (a := vector filled) bound
    · change replaceMember (vector updated) (.slot slot) (vector ys) = some (vector kept)
      have replacing : replaceMember (vector updated) (.slot slot) (vector ys) =
          some (vector (updated.set slot (vector ys))) := by simp [vector,replaceMember,stable]
      exact replacing.trans (congrArg (fun terms => some (vector terms)) restored)
  exact ⟨entered,staged,departed,exported,rfl⟩

end OrderedRoundTrip

namespace Controls

def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def vec (xs : List Pattern) : Pattern := .collection .vec xs none
def set (xs : List Pattern) : Pattern := .collection .hashSet xs none
def cargo : Pattern := .apply "named-world" [.fvar "a",bag [.fvar "message"]]
def harbor (contents : Pattern) : Pattern := .apply "named-world" [.fvar "b",contents]
def emptyHarbor := harbor (bag [])
def loaded := harbor (bag [cargo])
def permit (_ _ _ _ : Pattern) := true
def deny (_ _ _ _ : Pattern) := false
def parent := bag [cargo,emptyHarbor,emptyHarbor,cargo]
def movesIn := enter some permit (.member cargo) .member (.slot 1) [1] parent

/-- In the first proposal the receiver shifts left; in the second it
does not. The equal harbor in the next slot stays empty in both. -/
theorem equal_siblings_are_not_the_same_receiver :
    movesIn.map (fun entry => (entry.move.origin,entry.next)) =
      [(.slot 0,bag [loaded,emptyHarbor,cargo]),(.slot 3,bag [cargo,loaded,emptyHarbor])] := by
  decide_cbv

theorem ordered_receiver_and_gap :
    (enter some permit (.field 0) (.gap 1) (.slot 2) [1]
      (vec [cargo,.fvar "other",harbor (vec [.fvar "left",.fvar "right"])])).map Entry.next =
    [vec [.fvar "other",harbor (vec [.fvar "left",cargo,.fvar "right"])]] := by
  decide +kernel

/-- The old receiver class has two physical representatives; updating
only one would leave a spurious empty harbor in the set. -/
theorem set_receiver_updates_the_whole_class :
    (enter some permit (.member cargo) .member (.memberClass (canon emptyHarbor)) [1]
      (set [cargo,emptyHarbor,.fvar "other",emptyHarbor])).map Entry.next =
    [set [loaded,.fvar "other"]] := by
  have c : canon cargo = cargo := by decide_cbv
  have m : canon emptyHarbor = emptyHarbor := by decide_cbv
  have no : cargo ≠ emptyHarbor := by simp [cargo, emptyHarbor, harbor]
  have otherC : Pattern.fvar "other" ≠ cargo := by simp [cargo]
  have otherM : Pattern.fvar "other" ≠ emptyHarbor := by simp [emptyHarbor, harbor]
  have erase : SetMemberEdits.eraseClass [cargo,emptyHarbor,.fvar "other",emptyHarbor] cargo =
      some [emptyHarbor,.fvar "other",emptyHarbor] :=
    by simp [SetMemberEdits.eraseClass, SetMemberEdits.has, c, m, no.symm, otherC, canon]
  have change_ : SetMemberEdits.edit [emptyHarbor,.fvar "other",emptyHarbor] emptyHarbor loaded =
      some [loaded,.fvar "other"] :=
    by simp [SetMemberEdits.edit, m, otherM, canon]
  have took : CollectionMovement.take (set [cargo,emptyHarbor,.fvar "other",emptyHarbor])
      (.member cargo) = [⟨.memberClass cargo,cargo,set [emptyHarbor,.fvar "other",emptyHarbor]⟩] := by
    change ((SetMemberEdits.eraseClass [cargo,emptyHarbor,.fvar "other",emptyHarbor] cargo).toList.map
        (.memberClass (canon cargo),canon cargo,·)).map
      (fun (key,value,rest) => (⟨key,value,set rest⟩ : CollectionMovement.Pick)) = _
    rw [erase,c]
    rfl
  have picked : moves some permit (set [cargo,emptyHarbor,.fvar "other",emptyHarbor])
      (bag []) (.member cargo) .member =
      [⟨.memberClass cargo,cargo,cargo,set [emptyHarbor,.fvar "other",emptyHarbor],bag [cargo]⟩] := by
    rw [moves,took]
    rfl
  have start : memberAt (set [cargo,emptyHarbor,.fvar "other",emptyHarbor])
      (.memberClass emptyHarbor) = some emptyHarbor := by simp [memberAt, set, m]
  have reached : subtermAt emptyHarbor [1] = some (bag []) := rfl
  have rebuilt : plug emptyHarbor [1] (bag [cargo]) = some loaded := rfl
  have written : replaceMember (set [emptyHarbor,.fvar "other",emptyHarbor])
      (.memberClass emptyHarbor) loaded = some (set [loaded,.fvar "other"]) := by
    change (SetMemberEdits.edit [emptyHarbor,.fvar "other",emptyHarbor] emptyHarbor loaded).map set = _
    rw [change_]
    rfl
  simp [enter, start, reached, picked, m, no, rebuilt, afterTake, written]

theorem missing_authority_or_consumed_receiver_refuses :
    enter some deny (.member cargo) .member (.slot 1) [1] parent = [] ∧
      enter some permit (.member cargo) .member (.slot 0) [1] (bag [cargo]) = [] ∧
      enter some permit (.member cargo) .member (.memberClass (canon cargo)) [1] (set [cargo,cargo]) = [] := by
  decide_cbv

/-- Insertion into an occupied set class forgets whether the outer
occurrence contributed that class. A subsequent exit takes the one
class; it does not restore the formerly occupied destination. -/
theorem set_absorption_prevents_a_round_trip :
    let before := bag [cargo,harbor (set [cargo])]
    let afterIn := bag [harbor (set [cargo])]
    let afterOut := bag [cargo,harbor (set [])]
    localRule some permit (.member cargo) .member (.slot 1) [1] before = [afterIn] ∧
      exitRule some permit (.member cargo) .member (.slot 0) [1] afterIn = [afterOut] ∧
      canon before ≠ canon afterOut := by
  refine ⟨by decide_cbv, by decide_cbv, ?_⟩
  intro same
  change canon (.collection .hashBag [cargo,harbor (set [cargo])] none) =
    canon (.collection .hashBag [cargo,harbor (set [])] none) at same
  rw [canon_collection, canon_collection] at same
  have equivalent : ([cargo,harbor (set [cargo])].map canon).Perm
      ([cargo,harbor (set [])].map canon) :=
    presents_of_arrange_eq (kind := .hashBag) (Pattern.collection.inj same).2.1
  have present : canon (harbor (set [cargo])) ∈ [cargo,harbor (set [cargo])].map canon :=
    List.mem_map.mpr ⟨_, by simp, rfl⟩
  rcases List.mem_cons.mp (equivalent.mem_iff.mp present) with sameCargo | other
  · simp [canon, harbor, cargo] at sameCargo
  · obtain sameHarbor := List.mem_singleton.mp other
    simp [canon, harbor, set, arrange, Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex] at sameHarbor

def moved : Entry :=
  ⟨⟨.slot 0,cargo,cargo,bag [emptyHarbor,emptyHarbor,cargo],bag [cargo]⟩,
    emptyHarbor,bag [],bag [loaded,emptyHarbor,cargo]⟩
def wrap (p : Pattern) := Pattern.apply "building" [p,emptyHarbor]
def layout : Store Nat := ⟨{0,1},fun root => if root = 0 then wire (wrap parent) else wire emptyHarbor⟩
def parentPath := (CollectionWire.resolve (wrap parent) [0]).getD []
def childPath := (CollectionWire.resolve (wrap parent) [0,1,1]).getD []
def atParent : CollectionMovement.Addressing.Site anywhere layout parent :=
  ⟨(0,parentPath),by simp [layout],rfl⟩

/-- The two original collection paths are not separated. This is one
ordinary firing at their enclosing part, preserving both the sibling
outside that part and the separate equal root. -/
theorem nested_publication :
    separated (0,parentPath) (0,childPath) = false ∧
      ∃ (out : State ClosedValues.T Nat),
        Fires (E := CollectionPublication.E) (.parts anywhere
          (CollectionPublication.program (localRule some permit (.member cargo) .member (.slot 1) [1])))
          ground ⟨(),[],layout.live,layout.label⟩ out (fun _ => true) ∧
        out.label 0 = wire (wrap moved.next) ∧ out.label 1 = wire emptyHarbor := by
  have legal : moved ∈ movesIn := by decide_cbv
  have physical : Edit (layout.label 0) parentPath (wire moved.next) (wire (wrap moved.next)) := by
    exact CollectionWire.put_exact [0] moved.next rfl rfl
  refine ⟨rfl, ⟨(),[(wire parent,wire parent)],layout.live,
    Function.update layout.label 0 (wire (wrap moved.next))⟩, ?_, rfl, rfl⟩
  exact publish layout anywhere [] (by intro _ h; cases h)
    some permit (.member cargo) .member (.slot 1) [1] parent moved legal atParent
    (wire (wrap moved.next)) physical (fun _ => true) rfl

def arrived : Store Nat :=
  {layout with label := Function.update layout.label 0 (wire (wrap moved.next))}
def atArrived : CollectionMovement.Addressing.Site anywhere arrived moved.next :=
  ⟨(0,parentPath),by simp [arrived,layout],rfl⟩
def returned : Departure :=
  ⟨⟨.slot 0,cargo,bag []⟩,cargo,loaded,bag [cargo],bag [emptyHarbor,emptyHarbor,cargo],parent⟩
def permitArrived (_ entry _ _ : Pattern) := decide (entry = moved.next)

/-- In both directions one enclosing part is replaced. The outward
grant checks the reached parent containing the loaded receiver; it
would refuse the private parent after rebuilding that receiver. -/
theorem publish_round_trip :
    permitArrived returned.source returned.residue cargo cargo = false ∧
      ∃ (middle final : State ClosedValues.T Nat),
        Fires (E := CollectionPublication.E) (.parts anywhere
          (CollectionPublication.program (localRule some permit (.member cargo) .member (.slot 1) [1])))
          ground ⟨(),[],layout.live,layout.label⟩ middle (fun _ => true) ∧
        Fires (E := CollectionPublication.E) (.parts anywhere
          (CollectionPublication.program (exitRule some permitArrived (.member cargo) .member (.slot 0) [1])))
          ground middle final (fun _ => true) ∧
        final.present = layout.live ∧ final.label = layout.label := by
  have positionIn : Edit (layout.label 0) parentPath (wire moved.next) (wire (wrap moved.next)) :=
    CollectionWire.put_exact [0] moved.next rfl rfl
  have positionOut : Edit (arrived.label 0) parentPath (wire parent) (wire (wrap parent)) :=
    CollectionWire.put_exact [0] parent rfl rfl
  have moveIn : moved ∈ movesIn := by decide_cbv
  have moveOut : returned ∈ exit some permitArrived (.member cargo) .member (.slot 0) [1] moved.next := by
    decide_cbv
  let k := [(wire parent,wire parent)]
  have known : ground.Models (a := ()) (b := ()) () k := by
    intro p member_
    obtain rfl := List.mem_singleton.mp member_
    rfl
  refine ⟨by decide_cbv, ⟨(),k,arrived.live,arrived.label⟩,
    ⟨(),k++[(wire moved.next,wire moved.next)],arrived.live,
      Function.update arrived.label 0 (wire (wrap parent))⟩, ?_, ?_, rfl, ?_⟩
  · exact publish layout anywhere [] (by intro _ h; cases h)
      some permit (.member cargo) .member (.slot 1) [1] parent moved moveIn atParent
      (wire (wrap moved.next)) positionIn (fun _ => true) rfl
  · exact publish_exit arrived anywhere k known
      some permitArrived (.member cargo) .member (.slot 0) [1] moved.next returned moveOut atArrived
      (wire (wrap parent)) positionOut (fun _ => true) rfl
  · funext i
    by_cases same : i = 0
    · subst i
      rfl
    · change Function.update (Function.update layout.label 0 (wire (wrap moved.next)))
        0 (wire (wrap parent)) i = layout.label i
      rw [Function.update_of_ne same, Function.update_of_ne same]

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainedCollectionMovement

end
