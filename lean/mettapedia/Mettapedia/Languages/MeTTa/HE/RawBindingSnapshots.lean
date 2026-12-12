module

public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit

/-!
# Immutable snapshots of raw HE binding classes

Each non-Empty occurrence contributes its original value and a handle
for its full frame. The snapshot history stores neither a program world
nor a finite-tree solution. Reading a pair does not apply its bindings.
The handle representation below is internal to one evaluation session.
It is not a source-level test for equality of binding payloads.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value Status)
open RawBindingScopeExit (Frame)

abbrev Result := Value × Frame
abbrev Store := List Frame

def handle (position : Nat) : GroundedValue := .custom "BindingSnapshot" position.repr

theorem handle_injective : Function.Injective handle := by
  intro left right same
  exact Nat.repr_injective (GroundedValue.custom.inj same).2

def Loads (store : Store) (token : GroundedValue) (frame : Frame) : Prop :=
  ∃ position, token = handle position ∧ store[position]? = some frame

theorem Loads.functional {store : Store} {token : GroundedValue} {first second : Frame}
    (left : Loads store token first) (right : Loads store token second) : first = second := by
  obtain ⟨leftAt,leftToken,leftRead⟩ := left
  obtain ⟨rightAt,rightToken,rightRead⟩ := right
  have same := handle_injective (leftToken.symm.trans rightToken)
  subst rightAt
  exact Option.some.inj (leftRead.symm.trans rightRead)

theorem Loads.append {store : Store} {token : GroundedValue} {frame : Frame}
    (loaded : Loads store token frame) (suffix : Store) : Loads (store ++ suffix) token frame := by
  obtain ⟨position,issued,found⟩ := loaded
  have inPrefix := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨position,issued,by rwa [List.getElem?_append_left inPrefix]⟩

theorem load_latest (store : Store) (frame : Frame) :
    Loads (store ++ [frame]) (handle store.length) frame := by
  refine ⟨store.length,rfl,?_⟩
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

def pair (value : Value) (token : GroundedValue) : Value :=
  .expression .active [value,.grounded token]

def ReadsPair (store : Store) (packed : Value) (result : Result) : Prop :=
  ∃ status token, packed = .expression status [result.1,.grounded token] ∧ Loads store token result.2

theorem ReadsPair.functional {store : Store} {packed : Value} {first second : Result}
    (left : ReadsPair store packed first) (right : ReadsPair store packed second) : first = second := by
  obtain ⟨_,firstToken,firstShape,firstRead⟩ := left
  obtain ⟨_,secondToken,secondShape,secondRead⟩ := right
  have shape := (Value.expression.inj (firstShape.symm.trans secondShape)).2
  obtain ⟨values,tokens⟩ := List.cons.inj shape
  have same := Value.grounded.inj (List.cons.inj tokens).1
  exact Prod.ext values (firstRead.functional (same.symm ▸ secondRead))

abbrev ReadsWord (store : Store) (pairs : List Value) (rows : List Result) : Prop :=
  List.Forall₂ (ReadsPair store) pairs rows

theorem ReadsWord.functional {store : Store} {pairs : List Value} {first second : List Result}
    (left : ReadsWord store pairs first) (right : ReadsWord store pairs second) : first = second := by
  induction left generalizing second with
  | nil => cases right; rfl
  | cons first _ ih =>
    cases right with
    | cons next later =>
      exact congrArg₂ List.cons (first.functional next) (ih later)

def load? (store : Store) (token : GroundedValue) : Option Frame :=
  store.zipIdx.findSome? fun entry => if token = handle entry.2 then some entry.1 else none

private theorem load_sound {store : Store} {token : GroundedValue} {frame : Frame}
    (read : load? store token = some frame) : Loads store token frame := by
  obtain ⟨earlier,⟨found,position⟩,_,indices,selected,_⟩ := List.findSome?_eq_some_iff.mp read
  have present : (found,position) ∈ store.zipIdx := by rw [indices]; simp
  have address := List.mem_zipIdx_iff_getElem?.mp present
  by_cases equal : token = handle position
  · have same : found = frame := by simpa [equal] using selected
    exact ⟨position,equal,same ▸ address⟩
  · simp [equal] at selected

theorem load_iff (store : Store) (token : GroundedValue) (frame : Frame) :
    load? store token = some frame ↔ Loads store token frame := by
  refine ⟨load_sound,?_⟩
  rintro known
  have found : (load? store token).isSome := by
    obtain ⟨position,rfl,address⟩ := known
    rw [load?,List.findSome?_isSome_iff]
    exact ⟨(frame,position),List.mem_zipIdx_iff_getElem?.mpr address,by simp⟩
  cases result : load? store token with
  | none => simp [result] at found
  | some other => exact congrArg some ((load_sound result).functional known)

def readPair (store : Store) (packed : Value) : Option Result :=
  match packed with
  | .expression _ [value,.grounded token] => (load? store token).map (value, ·)
  | _ => none

theorem read_pair_iff (store : Store) (packed : Value) (result : Result) :
    readPair store packed = some result ↔ ReadsPair store packed result := by
  constructor
  · intro decoded
    cases packed with
    | grounded _ | var _ | symbol _ => cases decoded
    | expression status pairs =>
      rcases pairs with _ | ⟨value,_ | ⟨second,_ | ⟨extra,later⟩⟩⟩
      · cases decoded
      · cases decoded
      · cases second with
        | expression _ _ | var _ | symbol _ => cases decoded
        | grounded token =>
          change (load? store token).map (value, ·) = some result at decoded
          obtain ⟨frame,read,rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact ⟨status,token,rfl,(load_iff ..).mp read⟩
      · cases second <;> cases decoded
  · rintro ⟨status,token,rfl,read⟩
    rw [readPair,(load_iff ..).mpr read]
    cases result
    rfl

/-- Packet validation is complete before any frame is offered to a
continuation. A malformed suffix cannot turn into a successful prefix. -/
def readPairs (store : Store) : List Value → Option (List Result)
  | [] => some []
  | first :: later => (readPair store first).bind fun row =>
    (readPairs store later).map (row :: ·)

theorem read_pairs_iff (store : Store) (pairs : List Value) (rows : List Result) :
    readPairs store pairs = some rows ↔ ReadsWord store pairs rows := by
  induction pairs generalizing rows with
  | nil => cases rows <;> simp [readPairs,ReadsWord]
  | cons first later ih =>
    change (readPair store first).bind (fun row => (readPairs store later).map (row :: ·)) =
      some rows ↔ ReadsWord store (first :: later) rows
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨value,head,decoded⟩
      obtain ⟨rest,tail,rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact .cons ((read_pair_iff ..).mp head) ((ih _).mp tail)
    · intro read
      cases read with
      | cons head tail =>
        exact ⟨_,(read_pair_iff ..).mpr head,Option.map_eq_some_iff.mpr ⟨_,(ih _).mpr tail,rfl⟩⟩

def ReadsPacket (store : Store) (packed : Value) (rows : List Result) : Prop :=
  ∃ status pairs, packed = .expression status pairs ∧ ReadsWord store pairs rows

def readPacket (store : Store) (packed : Value) : Option (List Result) :=
  match packed with
  | .expression _ pairs => readPairs store pairs
  | _ => none

theorem read_packet_iff (store : Store) (packed : Value) (rows : List Result) :
    readPacket store packed = some rows ↔ ReadsPacket store packed rows := by
  constructor
  · intro accepted
    cases packed with
    | expression status pairs => exact ⟨status,pairs,rfl,(read_pairs_iff ..).mp accepted⟩
    | grounded _ | var _ | symbol _ => cases accepted
  · rintro ⟨status,pairs,rfl,reads⟩
    exact (read_pairs_iff ..).mpr reads

def survivors (word : List Result) : List Result := word.filter (fun row => row.1.erase != Atom.empty)

def packWord (store : Store) : List Result → List Value × Store
  | [] => ([],store)
  | first :: remaining =>
    let rest := packWord (store ++ [first.2]) remaining
    (pair first.1 (handle store.length) :: rest.1, rest.2)

def capture (store : Store) (word : List Result) : Value × Store :=
  let packed := packWord store (survivors word)
  (.expression .active packed.1, packed.2)

theorem pack_store (store : Store) (word : List Result) :
    (packWord store word).2 = store ++ word.map Prod.snd := by
  induction word generalizing store with
  | nil => simp [packWord]
  | cons first remaining ih => simp [packWord,ih,List.append_assoc]

theorem capture_store (store : Store) (word : List Result) :
    (capture store word).2 = store ++ (survivors word).map Prod.snd :=
  pack_store store (survivors word)

theorem pack_reads_exact (store : Store) (word : List Result) :
    ReadsWord (packWord store word).2 (packWord store word).1 word := by
  induction word generalizing store with
  | nil => exact .nil
  | cons first remaining ih =>
    change ReadsWord (packWord (store ++ [first.2]) remaining).2
      (pair first.1 (handle store.length) :: (packWord (store ++ [first.2]) remaining).1) (first :: remaining)
    refine .cons ⟨.active,handle store.length,rfl,?_⟩ (ih (store ++ [first.2]))
    rw [pack_store]
    exact (load_latest store first.2).append _

/-- Every non-Empty occurrence can be read with its full frame, at its
original position. Error occurrences and equal-looking rows are retained. -/
theorem capture_reads_exact (store : Store) (word : List Result) :
    ∃ pairs, (capture store word).1 = .expression .active pairs ∧
      ReadsWord (capture store word).2 pairs (survivors word) :=
  ⟨_,rfl,pack_reads_exact store (survivors word)⟩

theorem read_capture (store : Store) (word : List Result) :
    readPacket (capture store word).2 (capture store word).1 = some (survivors word) := by
  obtain ⟨pairs,packet,reads⟩ := capture_reads_exact store word
  exact (read_packet_iff ..).mpr ⟨.active,pairs,packet,reads⟩

theorem capture_preserves_old_reads {store : Store} {token : GroundedValue} {frame : Frame}
    (was : Loads store token frame) (word : List Result) : Loads (capture store word).2 token frame := by
  rw [capture_store]
  exact was.append _

/-- The saved atom of a live capture includes its current packet and the
binding frame taken at entry. Snapshot handles name these payloads in the
reached history. This is only needed when a child reads its parent atom. -/
def captureParent (status : Status) (store : Store) (caller : Frame) (word : List Result)
    (surplus : List Value := []) : Value × Store :=
  let packed := capture store word
  (.expression status (.symbol "collapse-bind" :: packed.1 :: (surplus ++ [.grounded (handle packed.2.length)])),
    packed.2 ++ [caller])

theorem ReadsPacket.append {store : Store} {packet : Value} {word : List Result}
    (reads : ReadsPacket store packet word) (suffix : Store) : ReadsPacket (store ++ suffix) packet word := by
  obtain ⟨status,pairs,shape,reads⟩ := reads
  refine ⟨status,pairs,shape,?_⟩
  clear shape
  induction reads with
  | nil => exact .nil
  | cons read _ more =>
    obtain ⟨status,token,shape,loaded⟩ := read
    exact .cons ⟨status,token,shape,loaded.append suffix⟩ more

theorem capture_parent_exact (status : Status) (store : Store) (caller : Frame) (word : List Result)
    (surplus : List Value := []) :
    let parent := captureParent status store caller word surplus
    ∃ packet token, parent.1 = .expression status (.symbol "collapse-bind" :: packet :: (surplus ++ [.grounded token])) ∧
      ReadsPacket parent.2 packet (survivors word) ∧ Loads parent.2 token caller := by
  obtain ⟨pairs,shape,reads⟩ := capture_reads_exact store word
  have packed : ReadsPacket (capture store word).2 (capture store word).1 (survivors word) :=
    ⟨.active,pairs,shape,reads⟩
  exact ⟨_,_,rfl,packed.append [caller],load_latest _ caller⟩

theorem capture_parent_preserves_old_reads {store : Store} {token : GroundedValue} {frame : Frame}
    (loaded : Loads store token frame) (status : Status) (caller : Frame) (word : List Result)
    (surplus : List Value := []) :
    Loads (captureParent status store caller word surplus).2 token frame :=
  (capture_preserves_old_reads loaded word).append [caller]

#print axioms capture_parent_exact
#print axioms capture_parent_preserves_old_reads

theorem integer_is_not_a_snapshot (store : Store) (index : Int) (frame : Frame) :
    ¬ Loads store (.int index) frame := by
  rintro ⟨_,shaped,_⟩
  cases shaped

/-- HE's binding-payload comparison observes whether a name belongs to
the frame and its optional stored atom. It does not read through the
binding, compare container addresses, or observe the representative. -/
def equalityView (frame : Frame) (name : String) : Option (Option Atom) :=
  ((RawBindingScopeExit.graph frame).lookup name).map fun
    | .representative _ => none
    | .assigned value => some value.erase

def EqualPayloads (store : Store) (left right : GroundedValue) : Prop :=
  ∃ first second, Loads store left first ∧ Loads store right second ∧ equalityView first = equalityView second

theorem distinct_handles_can_compare_as_equal_payloads (frame : Frame) :
    handle 0 ≠ handle 1 ∧ EqualPayloads [frame,frame] (handle 0) (handle 1) := by
  exact ⟨fun same => Nat.zero_ne_one (handle_injective same),
    frame,frame,⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩,rfl⟩

def shared : Frame := [⟨["x","y"],"x",none⟩]
def independent : Frame := [⟨["x"],"x",none⟩,⟨["y"],"y",none⟩]

/-- Equal payloads need not restore the same variable classes. The
snapshot read keeps more than the source equality test observes. -/
theorem equal_payloads_can_restore_different_classes :
    EqualPayloads [shared,independent] (handle 0) (handle 1) ∧
      RawBindingReadout.resolve (RawBindingScopeExit.graph shared) ⟨[],"y"⟩ = .value (.var "x") ∧
      RawBindingReadout.resolve (RawBindingScopeExit.graph independent) ⟨[],"y"⟩ = .value (.var "y") := by
  refine ⟨⟨shared,independent,⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩,?_⟩,by cbv,by cbv⟩
  funext name
  simp [equalityView,RawBindingScopeExit.graph,shared,independent,List.lookup]
  cases (name == "x") <;> cases (name == "y") <;> rfl

#print axioms handle_injective
#print axioms Loads.functional
#print axioms ReadsPair.functional
#print axioms ReadsWord.functional
#print axioms load_iff
#print axioms read_pair_iff
#print axioms read_pairs_iff
#print axioms read_packet_iff
#print axioms capture_reads_exact
#print axioms read_capture
#print axioms capture_preserves_old_reads
#print axioms integer_is_not_a_snapshot
#print axioms distinct_handles_can_compare_as_equal_payloads
#print axioms equal_payloads_can_restore_different_classes

end Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots
