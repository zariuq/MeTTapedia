module

public import Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots
public import Mettapedia.Machines.ReadOnlyQuery

@[expose] public section

/-!
# Equality of raw HE snapshot payloads

Comparison observes the domain and the optional stored atom at each name.
It never resolves a variable, looks at its representative, or compares
expression marks. In particular a nested snapshot compares by its own
payload, not by its handle. The ordinary grounded comparison is an input
of the language profile; it need not be propositional equality.

A successful decision carries enough information to replay at greater
depth or after appending snapshots. A missing read is not a negative
equality answer. Restoration still uses the original captured classes.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots.Equality

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame names graph)

abbrev GroundDecision := GroundedValue → GroundedValue → Option Bool

def field (frame : Frame) (name : String) : Option (Option Value) :=
  ((graph frame).lookup name).map fun
    | .representative _ => none
    | .assigned value => some value

def snapshotTag : GroundedValue → Bool
  | .custom tag _ => tag == "BindingSnapshot"
  | _ => false

theorem handle_has_snapshot_tag (position : Nat) : snapshotTag (handle position) = true := by
  simp [snapshotTag,handle]

inductive Request where
  | values (left right : Value)
  | children (left right : List Value)
  | snapshots (left right : GroundedValue)
  | fields (left right : Frame) (keys : List String)

abbrev Query := Program Request (Option Bool) (Option Bool)

def ask (request : Request) : Query := .read request .pure

def thenCheck (first rest : Request) : Query :=
  .read first fun
    | none => .pure none
    | some false => .pure (some false)
    | some true => ask rest

def valuesBody (ordinary : GroundDecision) : Value → Value → Query
  | .symbol l,.symbol r | .var l,.var r => .pure (some (l == r))
  | .grounded l,.grounded r =>
    if snapshotTag l then
      if snapshotTag r then ask (.snapshots l r) else .pure (some false)
    else if snapshotTag r then .pure (some false) else .pure (ordinary l r)
  | .expression _ left,.expression _ right => ask (.children left right)
  | _,_ => .pure (some false)

def body (ordinary : GroundDecision) (store : Store) : Request → Query
  | .values l r => valuesBody ordinary l r
  | .children [] [] => .pure (some true)
  | .children (l :: ls) (r :: rs) => thenCheck (.values l r) (.children ls rs)
  | .children _ _ => .pure (some false)
  | .snapshots l r =>
    match load? store l,load? store r with
    | some l,some r => ask (.fields l r (names l ++ names r))
    | _,_ => .pure none
  | .fields _ _ [] => .pure (some true)
  | .fields l r (key :: tail) =>
    match field l key, field r key with
    | none,none | some none,some none => ask (.fields l r tail)
    | some (some lv),some (some rv) => thenCheck (.values lv rv) (.fields l r tail)
    | _,_ => .pure (some false)

def evaluate (ordinary : GroundDecision) (store : Store) : Nat → Request → Option Bool
  | 0,_ => none
  | depth + 1,request => (run (evaluate ordinary store depth) (body ordinary store request)).answer

def compare (ordinary : GroundDecision) (store : Store) (depth : Nat) (left right : Value) : Option Bool :=
  evaluate ordinary store depth (.values left right)

private theorem ask_reads_decided (read : Request → Option Bool) (key : Request) {answer : Bool}
    (ready : (run read (ask key)).answer = some answer) :
    ∀ seen ∈ (run read (ask key)).reads, ∃ bit, seen.2 = some bit := by
  intro item seen
  simp only [ask,run,List.mem_singleton] at seen
  subst item
  exact ⟨answer,ready⟩

private theorem then_check_reads_decided (read : Request → Option Bool) (first rest : Request) {answer : Bool}
    (ready : (run read (thenCheck first rest)).answer = some answer) :
    ∀ seen ∈ (run read (thenCheck first rest)).reads, ∃ bit, seen.2 = some bit := by
  cases got : read first with
  | none => simp [thenCheck,run,got] at ready
  | some bit =>
    cases bit with
    | false => simp [thenCheck,run,got]
    | true =>
      have later : (run read (ask rest)).answer = some answer := by simpa only [thenCheck,run,got] using ready
      intro seen occurs
      simp only [thenCheck,run,got,List.mem_cons] at occurs
      rcases occurs with rfl | tail
      · exact ⟨true,rfl⟩
      · exact ask_reads_decided read rest later _ tail

private theorem body_reads_decided (ordinary : GroundDecision) (store : Store) (read : Request → Option Bool)
    (request : Request) {answer : Bool} (ready : (run read (body ordinary store request)).answer = some answer) :
    ∀ seen ∈ (run read (body ordinary store request)).reads, ∃ bit, seen.2 = some bit := by
  cases request with
  | values left right =>
    cases left <;> cases right <;> simp only [body,valuesBody] at ready ⊢
    all_goals try solve | simp [run] | exact ask_reads_decided read _ ready
    rename_i a b
    by_cases leftTag : snapshotTag a = true
    · rw [ite_eq_left leftTag] at ready ⊢
      by_cases rightTag : snapshotTag b = true
      · rw [ite_eq_left rightTag] at ready ⊢
        exact ask_reads_decided read _ ready
      · rw [ite_eq_right rightTag]
        simp [run]
    · rw [ite_eq_right leftTag]
      split <;> simp [run]
  | children left right =>
    cases left <;> cases right <;> simp only [body] at ready ⊢
    all_goals first | exact then_check_reads_decided read _ _ ready | simp [run]
  | snapshots left right =>
    cases l : load? store left <;> cases r : load? store right <;> simp only [body,l,r] at ready ⊢
    all_goals first | exact ask_reads_decided read _ ready | simp [run]
  | fields left right keys =>
    cases keys with
    | nil => simp [body,run]
    | cons key tail =>
      cases l : field left key <;> cases r : field right key
      all_goals simp only [body,l,r] at ready ⊢
      all_goals try solve | exact ask_reads_decided read _ ready | simp [run]
      rename_i lv rv
      cases lv <;> cases rv <;> simp only at ready ⊢
      all_goals first | exact ask_reads_decided read _ ready | exact then_check_reads_decided read _ _ ready | simp [run]

private theorem body_stable_after_append (ordinary : GroundDecision) (store suffix : Store)
    (read : Request → Option Bool) (request : Request) {answer : Bool}
    (ready : (run read (body ordinary store request)).answer = some answer) :
    body ordinary (store ++ suffix) request = body ordinary store request := by
  cases request with
  | values => rfl
  | children left right => cases left <;> cases right <;> rfl
  | fields left right keys => cases keys <;> simp only [body]
  | snapshots left right =>
    cases first : load? store left with
    | none => simp [body,first,run] at ready
    | some l =>
      cases second : load? store right with
      | none => simp [body,first,second,run] at ready
      | some r =>
        have leftKept := (load_iff _ _ _).mpr (((load_iff _ _ _).mp first).append suffix)
        have rightKept := (load_iff _ _ _).mpr (((load_iff _ _ _).mp second).append suffix)
        simp [body,first,second,leftKept,rightKept]

theorem ready_reads_covered (ordinary : GroundDecision) (store : Store) (depth : Nat) (request : Request)
    {answer : Bool} (ready : evaluate ordinary store depth request = some answer) :
    depthCovered (body ordinary store) (evaluate ordinary store) depth request = true := by
  induction depth generalizing request answer with
  | zero => cases ready
  | succ depth ih =>
    change ((run (evaluate ordinary store depth) (body ordinary store request)).reads.all _) = true
    apply List.all_eq_true.mpr
    intro seen occurs
    obtain ⟨bit,decided⟩ := body_reads_decided ordinary store _ request ready seen occurs
    exact ih seen.1 ((run_agrees _ _ seen occurs).trans decided)

/-- Appending the immutable store and increasing the bound preserve both
positive and negative completed answers. Unfinished reads need not be stable. -/
theorem finished_decision_stable (ordinary : GroundDecision) (store suffix : Store) (depth extra : Nat)
    (request : Request) {answer : Bool} (ready : evaluate ordinary store depth request = some answer) :
    evaluate ordinary (store ++ suffix) (depth + extra) request = some answer := by
  induction depth generalizing request answer with
  | zero => cases ready
  | succ depth ih =>
    rw [Nat.succ_add,evaluate,body_stable_after_append ordinary store suffix _ request ready]
    have same : run (evaluate ordinary (store ++ suffix) (depth + extra)) (body ordinary store request) =
        run (evaluate ordinary store depth) (body ordinary store request) := by
      apply run_eq_of_agrees
      intro seen occurs
      obtain ⟨bit,decided⟩ := body_reads_decided ordinary store _ request ready seen occurs
      exact (ih seen.1 ((run_agrees _ _ seen occurs).trans decided)).trans decided.symm
    rw [same]
    exact ready

def AgreesAt (ordinary : GroundDecision) (store : Store) (depth : Nat) (left right : Frame) (name : String) : Prop :=
  match field left name,field right name with
  | none,none | some none,some none => True
  | some (some l),some (some r) => evaluate ordinary store depth (.values l r) = some true
  | _,_ => False

private theorem agrees_at_later {ordinary : GroundDecision} {store : Store} {depth : Nat}
    {left right : Frame} {name : String} (known : AgreesAt ordinary store depth left right name) (extra : Nat) :
    AgreesAt ordinary store (depth + extra) left right name := by
  unfold AgreesAt at known ⊢
  split
  · trivial
  · trivial
  · rename_i l r leftRead rightRead
    have matched : evaluate ordinary store depth (.values l r) = some true := by simpa [leftRead,rightRead] using known
    simpa using finished_decision_stable ordinary store [] depth extra (.values l r) matched
  · rename_i different
    split at known <;> simp_all

private theorem fields_cons_true (ordinary : GroundDecision) (store : Store) (depth : Nat)
    (left right : Frame) (key : String) (tail : List String) :
    evaluate ordinary store (depth + 1) (.fields left right (key :: tail)) = some true ↔
      AgreesAt ordinary store depth left right key ∧ evaluate ordinary store depth (.fields left right tail) = some true := by
  cases l : field left key <;> cases r : field right key
  all_goals try solve | simp [evaluate,body,AgreesAt,l,r,ask,run]
  rename_i lv rv
  cases lv <;> cases rv
  all_goals try solve | simp [evaluate,body,AgreesAt,l,r,ask,run]
  rename_i a b
  cases h : evaluate ordinary store depth (.values a b) with
  | none => simp [evaluate,body,AgreesAt,l,r,thenCheck,run,h]
  | some bit => cases bit <;> simp [evaluate,body,AgreesAt,l,r,thenCheck,ask,run,h]

theorem fields_equal_of_both_known (ordinary : GroundDecision) (store : Store) (depth : Nat)
    (left right : Frame) (keys : List String) (agree : ∀ key ∈ keys, AgreesAt ordinary store depth left right key) :
    evaluate ordinary store (depth + keys.length + 1) (.fields left right keys) = some true := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    simp only [List.length_cons,← Nat.add_assoc]
    exact (fields_cons_true ..).mpr ⟨by
      simpa only [← Nat.add_assoc] using agrees_at_later (agree key List.mem_cons_self) (keys.length + 1),
      ih (fun name seen => agree name (List.mem_cons_of_mem _ seen))⟩

theorem completed_equality_checks_every_key {ordinary : GroundDecision} {store : Store} {depth : Nat}
    {left right : Frame} {keys : List String}
    (equal : evaluate ordinary store depth (.fields left right keys) = some true) :
    ∀ key ∈ keys, AgreesAt ordinary store depth left right key := by
  induction keys generalizing depth with
  | nil => simp
  | cons head tail ih =>
    cases depth with
    | zero => cases equal
    | succ depth =>
      have reached := (fields_cons_true ..).mp equal
      intro key member
      rcases List.mem_cons.mp member with rfl | later
      · exact agrees_at_later reached.1 1
      · exact agrees_at_later (ih reached.2 key later) 1

private theorem common_field_bound (ordinary : GroundDecision) (store : Store) (left right : Frame)
    (keys : List String) (pointwise : ∀ key ∈ keys, ∃ depth, AgreesAt ordinary store depth left right key) :
    ∃ depth, ∀ key ∈ keys, AgreesAt ordinary store depth left right key := by
  induction keys with
  | nil => exact ⟨0,by simp⟩
  | cons key tail ih =>
    obtain ⟨head,first⟩ := pointwise key List.mem_cons_self
    obtain ⟨rest,remaining⟩ := ih (fun name seen => pointwise name (List.mem_cons_of_mem _ seen))
    refine ⟨head + rest,?_⟩
    intro name member
    rcases List.mem_cons.mp member with rfl | later
    · exact agrees_at_later first rest
    · simpa only [Nat.add_comm rest head] using agrees_at_later (remaining name later) head

private theorem compare_two_loaded (ordinary : GroundDecision) (store : Store) (depth : Nat)
    (left right : Nat) (first second : Frame) (readLeft : load? store (handle left) = some first)
    (readRight : load? store (handle right) = some second) :
    compare ordinary store (depth + 2) (.grounded (handle left)) (.grounded (handle right)) =
      evaluate ordinary store depth (.fields first second (names first ++ names second)) := by
  simp [compare,evaluate,body,valuesBody,handle_has_snapshot_tag,readLeft,readRight,ask,run]

/-- On loaded handles, equality is exactly the pointwise agreement of
all stored fields, where a valued field can itself contain handles. A
per-name proof can choose its own depth; a finite domain makes a common
bound possible. Ordering the variables differently does not add a condition. -/
theorem loaded_payloads_equal_iff (ordinary : GroundDecision) (store : Store) (left right : Nat)
    {first second : Frame} (leftRead : Loads store (handle left) first) (rightRead : Loads store (handle right) second) :
    (∃ depth, compare ordinary store depth (.grounded (handle left)) (.grounded (handle right)) = some true) ↔
      ∀ key ∈ names first ++ names second, ∃ depth, AgreesAt ordinary store depth first second key := by
  have l := (load_iff ..).mpr leftRead
  have r := (load_iff ..).mpr rightRead
  constructor
  · rintro ⟨_ | (_ | depth),same⟩
    · cases same
    · simp [compare,evaluate,body,valuesBody,handle_has_snapshot_tag,ask,run] at same
    · have observed := (compare_two_loaded ordinary store depth left right first second l r).symm.trans same
      exact fun _ member => ⟨depth,completed_equality_checks_every_key observed _ member⟩
  · intro pointwise
    obtain ⟨depth,allKnown⟩ := common_field_bound ordinary store first second _ pointwise
    refine ⟨depth + (names first ++ names second).length + 1 + 2,?_⟩
    rw [compare_two_loaded ordinary store _ left right first second l r]
    exact fields_equal_of_both_known ordinary store depth first second _ allKnown

#print axioms handle_has_snapshot_tag
#print axioms ready_reads_covered
#print axioms finished_decision_stable
#print axioms fields_equal_of_both_known
#print axioms completed_equality_checks_every_key
#print axioms loaded_payloads_equal_iff

/-- An issued handle reads its original index without rechecking the encoding
against every entry in the store. -/
theorem load_issued_handle (store : Store) (i : Nat) :
    load? store (handle i) = store[i]? := by
  cases hit : store[i]? with
  | some frame => exact (load_iff store (handle i) frame).2 ⟨i, rfl, hit⟩
  | none =>
    cases read : load? store (handle i) with
    | none => rfl
    | some frame =>
      obtain ⟨j, hj, address⟩ := (load_iff store (handle i) frame).1 read
      rw [← handle_injective hj, hit] at address
      contradiction

namespace Controls

attribute [local cbv_opaque] handle
attribute [local cbv_eval] load_issued_handle handle_has_snapshot_tag

def ordinary : GroundDecision := fun l r => some ((Value.grounded l).erase == (Value.grounded r).erase)

def shared : Frame := [⟨["x","y"],"x",none⟩]
def separate : Frame := [⟨["y"],"y",none⟩,⟨["x"],"x",none⟩]
def heldRef : Value := .expression .held [.grounded (handle 0)]
def liveRef : Value := .expression .active [.grounded (handle 1)]
def store : Store :=
  [shared,separate,[⟨["ref"],"ref",some heldRef⟩],[⟨["ref"],"ref",some liveRef⟩]]

theorem nested_payloads_compare_across_handles_marks_and_class_orders :
    compare ordinary store 24 (.grounded (handle 2)) (.grounded (handle 3)) = some true ∧
    RawBindingReadout.resolve (graph shared) ⟨[],"y"⟩ = .value (.var "x") ∧
    RawBindingReadout.resolve (graph separate) ⟨[],"y"⟩ = .value (.var "y") := by cbv

theorem a_present_unvalued_name_is_not_absence :
    compare ordinary [shared,[]] 12 (.grounded (handle 0)) (.grounded (handle 1)) = some false := by cbv

theorem completion_of_equal_looking_handles_requires_a_nested_read :
    compare ordinary store 24 (.grounded (handle 77)) (.grounded (handle 77)) = none ∧
    compare ordinary store 2 (.grounded (handle 2)) (.grounded (handle 3)) = none := by cbv

theorem a_known_negative_is_not_a_missing_ground_decision :
    compare ordinary [] 1 (.grounded (.int 1)) (.grounded (.int 2)) = some false ∧
    compare (fun _ _ => none) [] 1 (.grounded (.int 1)) (.grounded (.int 2)) = none := by cbv

#print axioms nested_payloads_compare_across_handles_marks_and_class_orders
#print axioms a_present_unvalued_name_is_not_absence
#print axioms completion_of_equal_looking_handles_requires_a_nested_read
#print axioms a_known_negative_is_not_a_missing_ground_decision

end Controls

end Mettapedia.Languages.MeTTa.HE.RawBindingSnapshots.Equality
