module

public import Mettapedia.Machines.FrozenReadReuse

/-!
# Reuse of adaptive term operations from their arguments alone

A worker may open terms, follow their children and revisit shared
subterms in any order. If the operation never reads outside the
references it was given or discovered, there is no need to record
those reads on each call. Checking the live references in the key
and the result against the old prefix is sufficient. The same proof
applies to a cyclic component closed within that prefix.

The argument covers successful pure observations. A cached identifier
for a private array, a resource failure or a change of binding mode
would need a different observation contract.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FrozenTermReuse

open ReadOnlyQuery FrozenReadReuse

universe u v w z

variable {Key : Type u} {Value : Type v} {Answer : Type w} {ProgramId : Type z}
    {Query : Type*}

abbrev Operation (Key : Type u) (Value : Type v) (Answer : Type w) :=
  Program (Address Key) (Option Value) Answer

/-- Only references exposed by a read become new capabilities. -/
inductive Follows (children : Value → List Nat) : List Nat → Operation Key Value Answer → Prop
  | done {roots a} : Follows children roots (.pure a)
  | visit {roots i k} (present : i ∈ roots)
      (later : ∀ observed, Follows children (roots ++ observed.elim [] children) (k observed)) :
      Follows children roots (.read (.inl i) k)

/-- Cycles are allowed when both endpoints were published together. -/
def Closed (children : Value → List Nat) (base : List Value) :=
  ∀ (i : Nat) value, base[i]? = some value → ∀ j ∈ children value, j < base.length

def Older (children : Value → List Nat) (base : List Value) :=
  ∀ (i : Nat) value, base[i]? = some value → ∀ j ∈ children value, j < i

variable {children : Value → List Nat} {program : Operation Key Value Answer}
    {base : List Value} {roots : List Nat}

theorem Older.closed (older : Older children base) : Closed children base :=
  fun i v atSlot j edge => (older i v atSlot j edge).trans (List.getElem?_eq_some_iff.mp atSlot).1

theorem Older.initial (older : Older children base) (n : Nat) :
    Older children (base.take n) := by
  intro i v hit j edge
  have within := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.length_take] at within
  have below := Nat.lt_of_lt_of_le within (Nat.min_le_left _ _)
  rw [List.getElem?_take,ite_eq_left below] at hit
  exact older i v hit j edge

theorem Follows.weaken (walk : Follows children roots program) {more : List Nat}
    (subset : roots ⊆ more) : Follows children more program := by
  induction walk generalizing more with
  | done => exact .done
  | visit present _ ih =>
    refine .visit (subset present) fun v => ih v ?_
    intro x h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp_left fun a => subset a)

theorem Follows.bind {Other : Type*} (walk : Follows children roots program)
    (k : Answer → Operation Key Value Other) (next : ∀ a, Follows children roots (k a)) :
    Follows children roots (ReadOnlyQuery.bind program k) := by
  induction walk with
  | done => exact next _
  | visit present _ ih =>
    refine .visit present fun v => ih v ?_
    exact fun a => (next a).weaken (fun {_} h => List.mem_append_left _ h)

/-- The compact summary of the actual read path is bounded
without a separate read log, even for nested adaptive queries. -/
theorem Follows.confined (walk : Follows children roots program)
    (closed : Closed children base) (old : high roots ≤ base.length)
    (scratch : List Value) (facts : Facts Key Value) :
    let footprint := support (run (memory base scratch facts) program).reads
    footprint.needed ≤ base.length ∧ footprint.other = [] := by
  induction walk with
  | done => exact ⟨Nat.zero_le _,rfl⟩
  | @visit inputs i next present _ ih =>
    have inside := (high_iff _ _).mp old i present
    have childrenOld : high (inputs ++ children base[i]) ≤ base.length := by
      refine (high_iff _ _).mpr ?_
      intro j h
      rcases List.mem_append.mp h with original | reached
      · exact (high_iff _ _).mp old j original
      · exact closed _ _ (List.getElem?_eq_getElem inside) j reached
    have good := ih (some base[i]) childrenOld
    simp only [run,in_base base scratch facts inside,List.getElem?_eq_getElem inside,support]
    exact ⟨max_le inside good.1,good.2⟩

theorem Follows.stable (walk : Follows children roots program)
    (closed : Closed children base) (old : high roots ≤ base.length)
    (scratch extension : List Value) (facts after : Facts Key Value) :
    run (memory base extension after) program = run (memory base scratch facts) program := by
  obtain ⟨bound,empty⟩ := walk.confined closed old scratch facts
  refine run_eq_of_agrees _ _ _ (survives_append (run_agrees _ _) bound ?_ extension)
  rw [empty]
  exact fun _ h => (List.not_mem_nil h).elim

variable (reader : Reader ProgramId Query Key Value Answer)

/-- On a term-only hit there are no external facts to validate. -/
def capture (stamp : ProgramId) (key : Query) (limit : Nat) (answer : Answer) :
    Option (Saved ProgramId Query Key Value Answer) :=
  if high (reader.inputs key ++ reader.exports answer) ≤ limit
  then some ⟨stamp,key,answer,[]⟩ else none

theorem capture_eq_save (stamp : ProgramId) (key : Query)
    (walk : Follows children (reader.inputs key) (reader.program stamp key))
    (closed : Closed children base) (scratch : List Value) (facts : Facts Key Value) :
    let prior := run (memory base scratch facts) (reader.program stamp key)
    capture reader stamp key base.length prior.answer = save reader stamp key base.length prior := by
  dsimp only [capture,save]
  split
  · rename_i all
    have old := (high_iff (reader.inputs key) base.length).mpr fun i h =>
      (high_iff _ _).mp all i (List.mem_append_left _ h)
    obtain ⟨bound,empty⟩ := walk.confined closed old scratch facts
    rw [ite_eq_left ⟨all,bound⟩,empty]
  · rename_i bad
    exact (ite_eq_right (fun h => bad h.1)).symm

section
variable [DecidableEq ProgramId] [DecidableEq Query] [DecidableEq Value]

theorem hit_iff_live (stamp next : ProgramId) (key wanted : Query)
    (base scratch : List Value) (facts : Facts Key Value) (old actual : Answer) :
    hit next wanted facts (capture reader stamp key base.length old) = some actual ↔
      stamp = next ∧ key = wanted ∧ old = actual ∧
        Live base scratch (reader.inputs key ++ reader.exports old) := by
  rw [live_iff,capture]
  split <;> simp [hit,checkReads, *, and_assoc]

theorem fallback (stamp next : ProgramId) (key wanted : Query)
    (walk : Follows children (reader.inputs key) (reader.program stamp key))
    (closed : Closed children base) (scratch growth localData : List Value)
    (facts after : Facts Key Value) :
    let prior := run (memory base scratch facts) (reader.program stamp key)
    (resolve reader next wanted (base ++ growth) localData after
      (capture reader stamp key base.length prior.answer)).1 =
    (run (memory (base ++ growth) localData after) (reader.program next wanted)).answer := by
  dsimp only
  rw [capture_eq_save reader stamp key walk closed scratch facts]
  exact resolve_correct _ _ _ _ _ _ _ _ _ _ _

end


/-- A two-step walk can already see an edge escaping the prefix. -/
def follow (children : Value → List Nat) (i j : Nat) :
    Operation Empty Value (Option Value) :=
  .read (.inl i) fun node =>
    if j ∈ node.elim [] children then .read (.inl j) .pure else .pure none

theorem follows (children : Value → List Nat) (i j : Nat) :
    Follows children [i] (follow children i j) := by
  refine .visit List.mem_cons_self ?_
  intro node
  split
  · next edge => exact .visit (List.mem_append_right _ edge) (fun _ => .done)
  · exact .done

def noFacts : Facts Empty Value := nofun

theorem follow_at (children : Value → List Nat) {i j : Nat} {v : Value}
    (here : base[i]? = some v) (edge : j ∈ children v) (scratch : List Value) :
    (run (memory base scratch noFacts) (follow children i j)).answer =
      (base ++ scratch)[j]? := by
  have within := (List.getElem?_eq_some_iff.mp here).1
  simp only [follow,run,in_base base scratch noFacts within,here,Option.elim_some,
    ite_eq_left edge]
  rfl

/-- This is the exact region for an argument-only licence on
*every* adaptive access path, including indirect reads. -/
theorem closed_iff (children : Value → List Nat) (base : List Value) :
    Closed children base ↔
      ∀ roots (p : Operation Empty Value (Option Value)), Follows children roots p →
      high roots ≤ base.length → ∀ first second : List Value,
      (run (memory base first noFacts) p).answer = (run (memory base second noFacts) p).answer := by
  constructor
  · intro closed _ p walk within first second
    exact congrArg Observation.answer (walk.stable closed within second first noFacts noFacts)
  · intro all i v hit j edge
    have old : high [i] ≤ base.length := by
      simpa only [high,max_eq_left (Nat.zero_le _)] using
        (show i+1 ≤ base.length from (List.getElem?_eq_some_iff.mp hit).1)
    by_contra later
    have equal := all _ _ (follows children i j) old [] (List.replicate (j+1) v)
    rw [follow_at children hit edge,follow_at children hit edge] at equal
    exact varying v base noFacts j (Nat.le_of_not_gt later) equal

/-- For an append-only DAG even the smallest prefix containing
the inputs protects the entire sequence of reads. -/
theorem Follows.input_bound (walk : Follows children roots program)
    (older : Older children base) (old : high roots ≤ base.length)
    (scratch : List Value) (facts : Facts Key Value) :
    (support (run (memory base scratch facts) program).reads).needed ≤ high roots := by
  have rank := (older.initial (high roots)).closed
  have size : (base.take (high roots)).length = high roots := by
    rw [List.length_take,Nat.min_eq_left old]
  have result := (walk.confined rank (Nat.le_of_eq size.symm)
    (base.drop (high roots) ++ scratch) facts).1
  have mem : memory (base.take (high roots)) (base.drop (high roots) ++ scratch) facts =
      memory base scratch facts := by
    funext a
    cases a <;> simp only [memory,← List.append_assoc,List.take_append_drop]
  rw [mem,size] at result
  exact result

section Examples

/-- The two roots close a cycle. The first by itself has a stale child. -/
theorem component :
    Closed id [[1],[0]] ∧ ¬Older id [[1],[0]] ∧ ¬Closed id [[1]] := by
  refine ⟨?_,fun older => ?_,fun partialBlock => ?_⟩
  · intro i v h j edge
    have item : v ∈ [[1],[0]] := List.mem_of_getElem? h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at item
    rcases item with rfl | rfl <;> simp_all
  · exact Nat.not_lt_zero 1 (older 0 [1] rfl 1 List.mem_cons_self)
  · exact (Nat.lt_irrefl 1) (partialBlock 0 [1] rfl 1 List.mem_cons_self)

theorem escaped :
    (run (memory [[1]] [] noFacts) (follow id 0 1)).answer = none ∧
    (run (memory [[1]] [[0]] noFacts) (follow id 0 1)).answer = some [0] := by
  decide +kernel

/-- Purity by itself does not prevent an independent table read. -/
def stray : Operation Empty (List Nat) (Option (List Nat)) := .read (.inl 1) .pure

theorem unrestricted :
    Closed id [[]] ∧ high [0] ≤ ([[]] : List (List Nat)).length ∧
    (run (memory [[]] [] noFacts) stray).answer ≠
      (run (memory [[]] [[0]] noFacts) stray).answer := by
  refine ⟨?_,by decide,by decide +kernel⟩
  intro i v h j edge
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? h)
  exact (List.not_mem_nil edge).elim

end Examples

end Mettapedia.Machines.FrozenTermReuse
