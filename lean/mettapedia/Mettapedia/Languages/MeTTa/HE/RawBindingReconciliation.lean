module

public import Mettapedia.Languages.MeTTa.HE.AnnotatedRawMatching
public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
public import Mettapedia.Languages.MeTTa.HE.RawBindingSnapshotEquality

@[expose] public section

/-!
# Reconciliation of annotated HE binding classes

An existing class can receive a value, gain a name, or be joined with
another class. Two incompatible valued classes are not joined first:
their values are matched recursively and each resulting frame is merged
on the left of the original frame. Equality of the stored atoms ignores
expression marks, but choosing a surviving payload retains its marks.

The traversal of the right frame is an input of the binding semantics.
It visits each name once for disjoint classes. It need not visit all names
of a class together. The first visit contributes the class's optional
value; subsequent visits add equality with its previous visit. These
orders are distinct from the order of result occurrences.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Class Frame graph names)
open Mettapedia.Machines.ReadOnlyQuery

def classOf (frame : Frame) (name : String) : Option Class :=
  frame.find? (fun group => group.members.contains name)

/-- Inspect cycles through the reached classes, including compound
payloads. Each operation decides at which boundary to use this check. -/
def looping (frame : Frame) : Bool :=
  (names frame).any fun name => match RawBindingReadout.resolve (graph frame) ⟨[],name⟩ with
    | .cycle => true
    | _ => false

theorem looping_iff (frame : Frame) : looping frame = true ↔
    ∃ name ∈ names frame, RawBindingReadout.Resolves (graph frame) ⟨[],name⟩ .cycle := by
  rw [looping,List.any_eq_true]
  apply exists_congr
  intro name
  apply and_congr_right
  intro _
  rw [RawBindingReadout.resolves_iff]
  cases RawBindingReadout.resolve (graph frame) ⟨[],name⟩ <;> simp

def nonLooping (word : List Frame) : List Frame := word.filter fun frame => !looping frame

theorem mem_nonLooping (frame : Frame) (word : List Frame) :
    frame ∈ nonLooping word ↔ frame ∈ word ∧ looping frame = false := by simp [nonLooping]

/-- A constructed frame is a partition of its known names; each class
has a survivor among its own members. No condition on term cycles. -/
def Partition (frame : Frame) : Prop :=
  (names frame).Nodup ∧ ∀ group ∈ frame, group.representative ∈ group.members

structure Profile where
  scan : Frame → List String
  scan_complete : ∀ frame, (scan frame).Perm (names frame)
  sameAtom : Value → Value → Option Bool
  matchGrounded : GroundedValue → Value → Option (List Frame)

/-- For structural syntax and grounded values with only structural
equality. An opaque grounded payload can supply its own comparison and
matching evidence in a profile. -/
def structural : Profile := ⟨names,fun _ => .refl _,fun left right => some (left.erase == right.erase),fun _ _ => none⟩

def Profile.atSnapshots (profile : Profile) (compareGround : RawBindingSnapshots.Equality.GroundDecision)
    (store : RawBindingSnapshots.Store) (depth : Nat) : Profile :=
  { profile with
    sameAtom := RawBindingSnapshots.Equality.compare compareGround store depth
    matchGrounded := fun token other =>
      if RawBindingSnapshots.Equality.snapshotTag token then none else profile.matchGrounded token other }

/-- A captured binding value has payload comparison, not a custom
grounded matching hook. Other grounded values retain their own hook. -/
theorem captured_snapshot_has_no_matching_hook (profile : Profile)
    (compareGround : RawBindingSnapshots.Equality.GroundDecision) (store : RawBindingSnapshots.Store)
    (depth index : Nat) (other : Value) :
    (profile.atSnapshots compareGround store depth).matchGrounded (RawBindingSnapshots.handle index) other = none := by
  simp [Profile.atSnapshots,RawBindingSnapshots.Equality.handle_has_snapshot_tag]

def newlyAssigned (name : String) (value : Value) : Class :=
  ⟨[name],name,some value⟩

def newlyEqual (first second : String) : Class :=
  ⟨if first == second then [first] else [first,second],first,none⟩

def updateAt (frame : Frame) (name : String) (changeClass : Class → Class) : Frame :=
  match frame with
  | [] => []
  | group :: remaining =>
    if group.members.contains name then changeClass group :: remaining
    else group :: updateAt remaining name changeClass

def putValue (frame : Frame) (member : String) (value : Value) : Frame :=
  updateAt frame member (fun group => {group with payload := some value})

def attach (frame : Frame) (member newName : String) : Frame :=
  updateAt frame member (fun group => {group with members := group.members ++ [newName]})

/-- Join two distinct classes, retaining the chosen representative and
its optional value. The selector below decides which class survives. -/
def join (frame : Frame) (keep discard : String) (transferred : Class) : Frame :=
  (updateAt frame keep (fun group => {group with members := group.members ++ transferred.members}))
    |>.filter (fun group => group.representative != discard)

inductive Edit where
  | binding (name : String) (value : Value)
  | equality (first second : String)

def schedule (right : Frame) (seen : List (String × String)) : List String → List Edit
  | [] => []
  | name :: rest => match classOf right name with
    | none => schedule right seen rest
    | some group =>
      let later := schedule right ((group.representative,name) :: seen) rest
      match seen.lookup group.representative with
      | some prior => .equality prior name :: later
      | none => (group.payload.map (.binding name ·)).toList ++ later

def mergeEdits (profile : Profile) (right : Frame) : List Edit :=
  schedule right [] (profile.scan right)

theorem scan_visits_each_name (profile : Profile) {frame : Frame} (partition : Partition frame) :
    (profile.scan frame).Nodup ∧ ∀ name, name ∈ profile.scan frame ↔ name ∈ names frame :=
  ⟨(profile.scan_complete frame).nodup_iff.mpr partition.1,fun _ => (profile.scan_complete frame).mem_iff⟩

inductive Request where
  | atoms (left right : Value)
  | lists (left right : List Value) (seeds : List Frame)
  | merge (left right : Frame)
  | edit (frame : Frame) (changeBinding : Edit)

abbrev Reply := Option (List Frame)
abbrev Query := Program Request Reply

def ask (request : Request) : Query Reply := .read request .pure

def continueWith {A B : Type} (producer : Query (Option A))
    (next : A → Query (Option B)) : Query (Option B) :=
  bind producer fun reply => match reply with
  | none => .pure none
  | some value => next value

def traverseWord {A B : Type} (items : List A) (next : A → Query (Option (List B))) : Query (Option (List B)) :=
  match items with
  | [] => .pure (some [])
  | first :: rest => continueWith (next first) fun word =>
    map (Option.map (word ++ ·)) (traverseWord rest next)

def foldWord {A B : Type} (items : List A) (state : B) (next : B → A → Query (Option B)) : Query (Option B) :=
  match items with
  | [] => .pure (some state)
  | first :: rest => continueWith (next state first) fun after => foldWord rest after next

def collectWords {A B : Type} (items : List A) (fetch : A → Option (List B)) : Option (List B) :=
  match items with
  | [] => some []
  | first :: rest => (fetch first).bind fun word => (collectWords rest fetch).map (word ++ ·)

theorem run_traverse_word {A B : Type} (lookup : Request → Reply) (items : List A)
    (next : A → Query (Option (List B))) :
    (run lookup (traverseWord items next)).answer = collectWords items (fun item => (run lookup (next item)).answer) := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    rw [traverseWord,continueWith,run_bind]
    cases firstWord : (run lookup (next first)).answer with
    | none => simp [collectWords,firstWord,run]
    | some word =>
      simp only [firstWord,run_map,ih,collectWords,Option.bind_some]

theorem collected_word_occurs {A B : Type} {items : List A} {fetch : A → Option (List B)}
    {word : List B} (completed : collectWords items fetch = some word) {answer : B} (seen : answer ∈ word) :
    ∃ item ∈ items, ∃ results, fetch item = some results ∧ answer ∈ results := by
  induction items generalizing word with
  | nil =>
    have same : word = [] := by simpa [collectWords] using completed.symm
    subst word
    cases seen
  | cons item rest ih =>
    obtain ⟨first,read,tail⟩ := Option.bind_eq_some_iff.mp completed
    obtain ⟨later,reads,rfl⟩ := Option.map_eq_some_iff.mp tail
    rcases List.mem_append.mp seen with here | there
    · exact ⟨item,List.mem_cons_self,first,read,here⟩
    · obtain ⟨other,inside,results,known,seen⟩ := ih reads there
      exact ⟨other,List.mem_cons_of_mem _ inside,results,known,seen⟩

theorem every_collected_word_completed {A B : Type} {items : List A} {fetch : A → Option (List B)}
    {word : List B} (completed : collectWords items fetch = some word) :
    ∀ item ∈ items, ∃ results, fetch item = some results := by
  induction items generalizing word with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨initial,read,remainder⟩ := Option.bind_eq_some_iff.mp completed
    obtain ⟨_,reached,_⟩ := Option.map_eq_some_iff.mp remainder
    intro item member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨initial,read⟩
    · exact ih reached item later

/-- A standalone match checks loops before merging its occurrences on
the left of the reached caller. The requesting operation decides what
to retain from each finished merge. -/
def matchAndMerge (caller : Frame) (left right : Value) (afterMerge : List Frame → List Frame) : Query Reply :=
  continueWith (ask (.atoms left right)) fun candidates =>
    traverseWord (nonLooping candidates) fun matched => map (Option.map afterMerge) (ask (.merge matched caller))

theorem run_matchAndMerge (read : Request → Reply) (caller : Frame) (left right : Value)
    (afterMerge : List Frame → List Frame) :
    (run read (matchAndMerge caller left right afterMerge)).answer = (read (.atoms left right)).bind fun candidates =>
      collectWords (nonLooping candidates) fun matched => (read (.merge matched caller)).map afterMerge := by
  rw [matchAndMerge,continueWith,run_bind]
  cases got : read (.atoms left right) with
  | none => simp [ask,run,got]
  | some candidates =>
    have reached := run_traverse_word read (nonLooping candidates)
      (fun matched => map (Option.map afterMerge) (ask (.merge matched caller)))
    simpa [ask,run,run_map,got] using reached

/-- Grounded matching selects the first applicable hook; only an
ordinary pair without a hook falls back to the comparison profile. -/
def groundedBody (profile : Profile) (left right : Value) : Reply :=
  match left,right with
  | .grounded l,.grounded r =>
    match profile.matchGrounded l right with
    | some offered => some offered
    | none => match profile.matchGrounded r left with
      | some offered => some offered
      | none => (profile.sameAtom left right).map fun same => if same then [[]] else []
  | .grounded l,r => some ((profile.matchGrounded l r).getD [])
  | l,.grounded r => some ((profile.matchGrounded r l).getD [])
  | _,_ => some []

/-- This is the inner, unchecked match. Filtering a cycle here can
change the enclosing operation, which owns its own loop test. -/
def reconcile (frame : Frame) (first second : Value) : Query Reply :=
  continueWith (ask (.atoms first second)) fun candidates =>
    traverseWord candidates fun patch => ask (.merge patch frame)

def editBody (profile : Profile) (frame : Frame) : Edit → Query Reply
  | .binding name value =>
    match classOf frame name with
    | none => .pure (some [frame ++ [newlyAssigned name value]])
    | some group => match group.payload with
      | none => .pure (some [putValue frame name value])
      | some prior =>
        match profile.sameAtom prior value with
        | some true => .pure (some [frame])
        | some false => reconcile frame prior value
        | none => .pure none
  | .equality first second =>
    match classOf frame first,classOf frame second with
    | none,none => .pure (some [frame ++ [newlyEqual first second]])
    | some _,none => .pure (some [attach frame first second])
    | none,some _ => .pure (some [attach frame second first])
    | some left,some right =>
      if left.members.contains second then .pure (some [frame])
      else match left.payload,right.payload with
        | some a,some b =>
          match profile.sameAtom a b with
          | some true => .pure (some [join frame first right.representative right])
          | some false => reconcile frame a b
          | none => .pure none
        | none,some _ => .pure (some [join frame second left.representative left])
        | _,_ => .pure (some [join frame first right.representative right])

def body (profile : Profile) : Request → Query Reply
  | .atoms left right =>
    AnnotatedRawMatching.structuralBody [] (fun a b => [newlyEqual a b])
      (fun name value => [newlyAssigned name value]) some
      (fun left right => ask (.lists left right [[]])) (groundedBody profile) left right
  | .lists left right seeds =>
    match left,right with
    | [],[] => .pure (some seeds)
    | l :: ls,r :: rs =>
      continueWith (ask (.atoms l r)) fun sub =>
      continueWith (traverseWord sub fun next => traverseWord seeds fun seed => ask (.merge seed next)) fun reached =>
      ask (.lists ls rs reached)
    | _,_ => .pure (some [])
  | .merge left right =>
    if (names left).isEmpty then .pure (some [right])
    else if (names right).isEmpty then .pure (some [left])
    else foldWord (mergeEdits profile right) [left] fun acc edit =>
      traverseWord acc fun frame => ask (.edit frame edit)
  | .edit frame changeBinding => editBody profile frame changeBinding

def evaluate (profile : Profile) : Nat → Request → Reply
  | 0,_ => none
  | depth + 1,request => (run (evaluate profile depth) (body profile request)).answer

def covered (profile : Profile) : Nat → Request → Bool := depthCovered (body profile) (evaluate profile)

def queryCovered {Answer : Type} (profile : Profile) (depth : Nat) (query : Query Answer) : Bool :=
  (run (evaluate profile depth) query).reads.all (fun read => covered profile depth read.1)

theorem query_replay {Answer : Type} (profile : Profile) (depth extra : Nat) (query : Query Answer)
    (licensed : queryCovered profile depth query = true) :
    run (evaluate profile (depth + extra)) query = run (evaluate profile depth) query := by
  apply run_eq_of_agrees
  intro visited present
  have coveredRead := List.all_eq_true.mp licensed _ present
  exact (depthCovered_stable (body profile) (evaluate profile) (fun _ _ => rfl) depth extra visited.1 coveredRead).trans
    (run_agrees _ _ visited present)

theorem query_covered_later {Answer : Type} (profile : Profile) (depth extra : Nat) (query : Query Answer)
    (licensed : queryCovered profile depth query = true) : queryCovered profile (depth + extra) query = true := by
  unfold queryCovered
  rw [query_replay profile depth extra query licensed]
  exact List.all_eq_true.mpr fun read present =>
    depthCovered_mono (body profile) (evaluate profile) (fun _ _ => rfl) depth extra read.1
      (List.all_eq_true.mp licensed _ present)

/-- No extra alias edge or switched merge goes into the reconciliation
continuation. This equation also fixes the order of its alternatives. -/
theorem reconcile_answer (lookup : Request → Reply) (frame : Frame) (first second : Value) :
    (run lookup (reconcile frame first second)).answer =
      (lookup (.atoms first second)).bind (fun candidates => collectWords candidates (fun patch => lookup (.merge patch frame))) := by
  rw [reconcile,continueWith,run_bind]
  cases firstWord : lookup (.atoms first second) with
  | none => simp [ask,run,firstWord]
  | some candidates =>
    have publish := run_traverse_word lookup candidates (fun patch => ask (.merge patch frame))
    simpa [ask,run,firstWord] using publish

theorem unequal_classes_reconcile_without_joining (profile : Profile) (frame : Frame)
    (first second : String) (left right : Class) (a b : Value)
    (firstClass : classOf frame first = some left) (secondClass : classOf frame second = some right)
    (distinct : second ∉ left.members) (firstValue : left.payload = some a)
    (secondValue : right.payload = some b) (unequal : profile.sameAtom a b = some false) :
    editBody profile frame (.equality first second) = reconcile frame a b := by
  simp [editBody,firstClass,secondClass,distinct,firstValue,secondValue,unequal]

theorem equal_assignment_keeps_payload (profile : Profile) (frame : Frame) (name : String)
    (group : Class) (stored incoming : Value) (known : classOf frame name = some group)
    (hasValue : group.payload = some stored) (equal : profile.sameAtom stored incoming = some true) :
    editBody profile frame (.binding name incoming) = .pure (some [frame]) := by
  simp [editBody,known,hasValue,equal]

theorem missing_value_comparison_suspends (profile : Profile) (frame : Frame) (name : String)
    (group : Class) (stored incoming : Value) (known : classOf frame name = some group)
    (hasValue : group.payload = some stored) (undecided : profile.sameAtom stored incoming = none) :
    editBody profile frame (.binding name incoming) = .pure none := by
  simp [editBody,known,hasValue,undecided]

#print axioms scan_visits_each_name
#print axioms looping_iff
#print axioms captured_snapshot_has_no_matching_hook
#print axioms run_traverse_word
#print axioms collected_word_occurs
#print axioms every_collected_word_completed
#print axioms run_matchAndMerge
#print axioms query_replay
#print axioms query_covered_later
#print axioms reconcile_answer
#print axioms unequal_classes_reconcile_without_joining
#print axioms equal_assignment_keeps_payload
#print axioms missing_value_comparison_suspends

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
