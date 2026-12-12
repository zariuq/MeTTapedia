module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCollectionMovement

/-!
# A class moves between two nested, equally named compartments

The source has two physical representatives of a set member. A move
to the middle of a sequence consumes that one logical class, inserts
one value and leaves the sibling outside both compartments untouched.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication RuleDomains.Interchange RuleDomains.ClosedValues
open CollectionMovement

def atom (key : String) : Pattern := .apply key []
def credit :=
  Pattern.apply "world" [atom "parcel",.collection .hashBag [atom "credit",atom "credit"] none]
def marker := atom "keep"
def left := atom "first"
def right := atom "last"
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def set (xs : List Pattern) : Pattern := .collection .hashSet xs none
def vector (xs : List Pattern) : Pattern := .collection .vec xs none
def carry (v : Pattern) : Option Pattern := some v
def permit (_ _ _ _ : Pattern) := true

def source := set [credit,credit,marker]
def target := vector [left,right]
def move : Move := ⟨.memberClass (canon credit),canon credit,canon credit,
  set [marker],vector [left,canon credit,right]⟩

theorem one_class_to_one_sequence_entry :
    moves carry permit source target (.member credit) (.gap 1) = [move] := by
  have apart : canon marker ≠ canon credit := by
    simp [marker,credit,atom,canon]
  have erased : SetMemberEdits.eraseClass [credit,credit,marker] credit = some [marker] := by
    simp [SetMemberEdits.eraseClass,SetMemberEdits.has,apart]
  have chosen : take source (.member credit) =
      [⟨.memberClass (canon credit),canon credit,set [marker]⟩] := by
    change ((SetMemberEdits.eraseClass [credit,credit,marker] credit).toList.map
      (fun ys => (MemberId.memberClass (canon credit),canon credit,ys))).map
      (fun (o,v,ys) => (⟨o,v,set ys⟩ : Pick)) = _
    rw [erased]
    rfl
  rw [moves,chosen]
  rfl

/-- Two bag occurrences can enable equal changes. An observer can
still distinguish the two selected positions. Inserting into the
already populated set leaves that set's representation unchanged. -/
theorem equal_bag_members_are_two_choices :
    (moves carry permit (bag [credit,credit]) (set [credit]) (.member credit) .member).map
      (fun x => (x.origin,x.remaining,x.destination)) =
    [(.slot 0,bag [credit],set [credit]),(.slot 1,bag [credit],set [credit])] := by
  decide_cbv

theorem inappropriate_placements_and_scope_refuse :
    moves carry permit source target (.member credit) .member = [] ∧
    moves carry permit source target (.member credit) (.gap 3) = [] ∧
    moves (fun _ => none) permit source target (.member credit) (.gap 1) = [] ∧
    moves carry (fun _ _ _ _ => false) source target (.member credit) (.gap 1) = [] := by
  decide_cbv

def root (src dst : Pattern) : Pattern :=
  .apply "building"
    [.apply "world" [atom "same",src],.apply "world" [atom "same",dst],credit]

def entry : Store Nat := ⟨{0},fun _ => wire (root source target)⟩
def lpath := (CollectionWire.resolve (root source target) [0,1]).getD []
def rpath := (CollectionWire.resolve (root source target) [1,1]).getD []

private theorem from_route :
    CollectionRoutes.Selects (root source target) [.field 0,.field 1] [0,1] source :=
  .descend rfl rfl (.descend rfl rfl .here)

private theorem to_route :
    CollectionRoutes.Selects (root source target) [.field 1,.field 1] [1,1] target :=
  .descend rfl rfl (.descend rfl rfl .here)

def fromSite : Site anywhere entry source :=
  ⟨(0,lpath),Finset.mem_singleton_self _,rfl⟩

def toSite : Site anywhere entry target :=
  ⟨(0,rpath),Finset.mem_singleton_self _,rfl⟩

/-- The selected ports are reached through field positions, not by
assuming that the two worlds have globally distinct names. -/
theorem reaches_both_nested_collections :
    CollectionRoutes.Selects (root source target) [.field 0,.field 1] [0,1] source ∧
    CollectionRoutes.Selects (root source target) [.field 1,.field 1] [1,1] target ∧
    separated fromSite.address toSite.address = true :=
  ⟨from_route,to_route,rfl⟩

def edits : List (Write Nat) :=
  [.put fromSite.address (wire move.remaining), .put toSite.address (wire move.destination)]

def after := (stage (fun _ => true) entry edits).getD entry

def remembered := [(wire source,wire source),(wire target,wire target)]

theorem one_firing_at_the_two_positions :
    Fires (E:=PairPublication.E) (.parts anywhere (program carry permit (.member credit) (.gap 1)))
      ground (state () [] entry) (state () remembered after) (fun _ => true) ∧
    after.live = entry.live ∧ after.label 0 = wire (root move.remaining move.destination) := by
  have allowed : move ∈ moves carry permit source target (.member credit) (.gap 1) := by
    rw [one_class_to_one_sequence_entry]
    exact .head _
  exact ⟨publish allowed fromSite toSite rfl [] (by intro a h; cases h) (fun _ => true)
      ((batch_exact ..).mp (by rfl)), rfl, rfl⟩

def onlySource (w : Write Nat) : Bool := w.address == fromSite.address

/-- A grant to shorten the source alone is not a grant to move. The
staged operation returns no successor, not a shortened source. -/
theorem refused_second_write :
    onlySource (.put fromSite.address (wire move.remaining)) = true ∧
    onlySource (.put toSite.address (wire move.destination)) = false ∧
    stage onlySource entry edits = none :=
  ⟨rfl,rfl,rfl⟩

/-- An equal proposal from the entry store is not an independent
move when both selected the same source class. -/
theorem source_overlap_disables_another_move :
    separated fromSite.address fromSite.address = false ∧
    moves carry permit move.remaining target (.member credit) (.gap 1) = [] :=
  ⟨rfl,by decide_cbv⟩

def dropMiddle (p : Pattern) := (take p (.field 1)).map Pick.remaining

/-- A whole world is an ordinary member value. Consuming it from
the sequence removes that local occurrence and its contents, not
the equal world at the outside sibling. -/
theorem move_then_drop_a_world :
    let gone := vector [left,right]
    ∃ final,
      Fires (E:=PairPublication.E) (.parts anywhere (program carry permit (.member credit) (.gap 1)))
        ground (state () [] entry) (state () remembered after) (fun _ => true) ∧
      Fires (E:=CollectionPublication.E) (.parts anywhere (CollectionPublication.program dropMiddle))
        ground (state () remembered after) final (fun _ => true) ∧
      final.label 0 = wire (root move.remaining gone) := by
  intro gone
  have reached : after.label 0 = wire (root move.remaining move.destination) := one_firing_at_the_two_positions.2.2
  have alive : 0 ∈ after.live := by
    rw [one_firing_at_the_two_positions.2.1]
    exact Finset.mem_singleton_self _
  have site : CollectionRoutes.Selects (root move.remaining move.destination)
      [.field 1,.field 1] [1,1] move.destination :=
    .descend rfl rfl (.descend rfl rfl .here)
  have drops : gone ∈ dropMiddle move.destination := by decide +kernel
  have valid : ground.Models (a:=()) (b:=()) () remembered := by
    intro equation member
    simp only [remembered,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl <;> rfl
  obtain ⟨_,_,fire⟩ := CollectionPublication.issue after remembered valid dropMiddle 0 alive
    reached site drops (show _ = some (root move.remaining gone) from rfl) (fun _ => true)
  exact ⟨_,one_firing_at_the_two_positions.1,fire rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMovement.Addressing.Controls
