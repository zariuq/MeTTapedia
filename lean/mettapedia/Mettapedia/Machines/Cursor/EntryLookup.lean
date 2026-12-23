module

public import Mettapedia.Machines.Cursor.EntryQueryTree
public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformReadsAtTheCall

/-!
# Answers looked up late, given as the bag of the entry

A query means the state in which it is asked, and its consumer changes that
state between the answers.  Here each pattern is looked up when it is reached,
under the bindings found so far, at the state the consumer has left (`stream`).
Answers are a bag: copies count and their order does not.

* `Gives mayOmit trace here bag`: the trace gives the answers of the bag, each
  copy once and in any order, whatever is done to the state between them; it
  passes over an answer only in a state where `mayOmit` allows that.
* `stream_gives_iff`: with nothing omitted, every conjunction gives the bag of
  the entry exactly when every lookup, at every state, gives the matches of the
  entry as a bag.
* `stream_gives`: a lookup may also leave matches out, when every answer that
  would come of them may be omitted in the present state.
* `run_of_gives`: if an answer that may be omitted would have done nothing, then
  for every continuation and every consumer the run of the trace is the run of
  the bag's answers taken in some order.
* `stream_chain`: the reads of `EntryQueryTree` are the lookups that ignore the
  pattern and the bindings.

`ConjunctionOrder` gives the freedom this module does not treat: for fixed rows
the bag does not depend on the order of the patterns.
Negative examples: `Controls`, a lookup on the present rows that finds a row
added since the entry, and one that passes over a row that is present.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.EntryLookup

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Trace Search)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransformStep (under under_append)

variable {World Key Pattern Row Env Answer Out : Type}

/-! ## A trace that gives a bag -/

/-- The trace, resumed in the state `here`, gives the answers of the bag, each
copy once and in any order, whatever is done to the state between them.  It
changes nothing itself, and it passes over an answer only in a state in which
`mayOmit` allows that. -/
def Gives (mayOmit : World → Answer → Prop) :
    Trace World Answer → World → Multiset Answer → Prop
  | .done left, here, bag => left = here ∧ ∀ value ∈ bag, mayOmit here value
  | .answer value left later, here, bag =>
      left = here ∧ ∃ omitted rest : Multiset Answer, bag = omitted + value ::ₘ rest ∧
        (∀ v ∈ omitted, mayOmit here v) ∧ ∀ next, Gives mayOmit (later next) next rest

/-- No answer is passed over. -/
def Never : World → Answer → Prop := fun _ _ => False

variable {mayOmit : World → Answer → Prop}

/-- A trace that omits less may omit more. -/
theorem Gives.mono {mayOmit' : World → Answer → Prop}
    (weaker : ∀ world value, mayOmit world value → mayOmit' world value) :
    ∀ {trace : Trace World Answer} {here : World} {bag : Multiset Answer},
      Gives mayOmit trace here bag → Gives mayOmit' trace here bag := by
  intro trace
  induction trace with
  | done left => exact fun gives => ⟨gives.1, fun v member => weaker _ v (gives.2 v member)⟩
  | answer value left later ih =>
      rintro here bag ⟨same, omitted, rest, split, free, gives⟩
      exact ⟨same, omitted, rest, split, fun v member => weaker _ v (free v member),
        fun world => ih world (gives world)⟩

/-- Answers that may be omitted now can be added to what a trace gives. -/
theorem Gives.add_omitted {trace : Trace World Answer} {here : World}
    {bag extra : Multiset Answer} (gives : Gives mayOmit trace here bag)
    (allowed : ∀ v ∈ extra, mayOmit here v) : Gives mayOmit trace here (extra + bag) := by
  cases trace with
  | done left =>
      refine ⟨gives.1, fun v member => ?_⟩
      rcases Multiset.mem_add.mp member with new | old
      · exact allowed v new
      · exact gives.2 v old
  | answer value left later =>
      obtain ⟨same, omitted, rest, split, free, after⟩ := gives
      refine ⟨same, extra + omitted, rest, by rw [split, add_assoc], fun v member => ?_, after⟩
      rcases Multiset.mem_add.mp member with new | old
      · exact allowed v new
      · exact free v old

theorem gives_superpose : ∀ (values : List Answer) (here : World),
    Gives mayOmit (Search.superpose values here) here values
  | [], _ => ⟨rfl, by simp⟩
  | value :: later, _ =>
      ⟨rfl, 0, later, by simp, by simp, fun next => gives_superpose later next⟩

theorem Gives.append {next : Search World Answer} {second : Multiset Answer}
    (after : ∀ world, Gives mayOmit (next world) world second) :
    ∀ {trace : Trace World Answer} {here : World} {first : Multiset Answer},
      Gives mayOmit trace here first → Gives mayOmit (trace.append next) here (first + second) := by
  intro trace
  induction trace with
  | done left =>
      rintro here first ⟨rfl, free⟩
      exact (after left).add_omitted free
  | answer value left later ih =>
      rintro here first ⟨same, omitted, rest, split, free, gives⟩
      refine ⟨same, omitted, rest + second, ?_, free, fun world => ih world (gives world)⟩
      rw [split, add_assoc, Multiset.cons_add]

/-- Each answer of a trace replaced by the answers of a search: if an answer may
be omitted, so may all that come of it. -/
theorem Gives.bind {mayOmit' : World → Out → Prop} {next : Answer → Search World Out}
    {after : Answer → Multiset Out}
    (idle : ∀ world value, mayOmit world value → ∀ out ∈ after value, mayOmit' world out) :
    ∀ {trace : Trace World Answer} {here : World} {bag : Multiset Answer},
      Gives mayOmit trace here bag →
      (∀ value ∈ bag, ∀ world, Gives mayOmit' (next value world) world (after value)) →
      Gives mayOmit' (trace.bind next) here (bag.bind after) := by
  intro trace
  induction trace with
  | done left =>
      rintro here bag ⟨same, free⟩ _
      refine ⟨same, fun out member => ?_⟩
      obtain ⟨value, inside, found⟩ := Multiset.mem_bind.mp member
      exact idle here value (free value inside) out found
  | answer value left later ih =>
      rintro here bag ⟨rfl, omitted, rest, rfl, free, gives⟩ each
      have first := each value (by simp) left
      have following : ∀ world, Gives mayOmit' ((later world).bind next) world (rest.bind after) :=
        fun world => ih world (gives world) fun v member w => each v (by simp [member]) w
      have joined := (Gives.append following first).add_omitted (extra := omitted.bind after)
        fun out member => by
          obtain ⟨v, inside, found⟩ := Multiset.mem_bind.mp member
          exact idle left v (free v inside) out found
      rw [Multiset.add_bind, Multiset.cons_bind]
      exact joined

/-- A consumer that leaves the state alone receives the bag. -/
theorem Gives.drain {trace : Trace World Answer} :
    ∀ {here : World} {bag : Multiset Answer}, Gives Never trace here bag →
      (trace.drain.1 : Multiset Answer) = bag ∧ trace.drain.2 = here := by
  have none (here : World) {bag : Multiset Answer} (free : ∀ v ∈ bag, Never here v) : bag = 0 :=
    Multiset.eq_zero_of_forall_notMem fun v member => free v member
  induction trace with
  | done left => rintro here bag ⟨same, free⟩; exact ⟨(none here free).symm, same⟩
  | answer value left later ih =>
      rintro here bag ⟨rfl, omitted, rest, rfl, free, gives⟩
      obtain ⟨given, state⟩ := ih left (gives left)
      refine ⟨?_, state⟩
      rw [none left free, zero_add, Trace.drain_answer, ← Multiset.cons_coe, given]

/-! ## The run is the run of the bag in some order -/

theorem idle_prefix {branch : Answer → Search World Out} {here : World} :
    ∀ {omitted : List Answer} (order : List Answer),
      (∀ v ∈ omitted, branch v here = .done here) →
      ((Search.superpose (omitted ++ order)).bind branch) here =
        ((Search.superpose order).bind branch) here
  | [], _, _ => rfl
  | v :: omitted, order, idle => by
      change (branch v here).append ((Search.superpose (omitted ++ order)).bind branch) = _
      rw [idle v List.mem_cons_self]
      exact idle_prefix order fun u member => idle u (List.mem_cons_of_mem _ member)

/-- **A trace that gives a bag runs as the bag's answers in some order.**  The
continuation may answer and change the state, and the consumer may change it
after each answer; an answer is passed over only where its continuation would
have done nothing. -/
theorem run_of_gives {branch : Answer → Search World Out}
    (idle : ∀ world value, mayOmit world value → branch value world = .done world)
    (consume : Out → World → World) :
    ∀ {trace : Trace World Answer} {here : World} {bag : Multiset Answer},
      Gives mayOmit trace here bag →
      ∃ order : List Answer, (order : Multiset Answer) = bag ∧
        under consume (trace.bind branch) =
          under consume (((Search.superpose order).bind branch) here) := by
  intro trace
  induction trace with
  | done left =>
      rintro here bag ⟨rfl, free⟩
      refine ⟨bag.toList, Multiset.coe_toList bag, ?_⟩
      have nothing := idle_prefix (branch := branch) (here := left) (omitted := bag.toList) []
        fun v member => idle left v (free v (Multiset.mem_toList.mp member))
      rw [List.append_nil] at nothing
      rw [nothing]
      rfl
  | answer value left later ih =>
      rintro here bag ⟨rfl, omitted, rest, rfl, free, gives⟩
      obtain ⟨order, same, run⟩ := ih (under consume (branch value left)).2 (gives _)
      refine ⟨omitted.toList ++ value :: order, ?_, ?_⟩
      · rw [← Multiset.coe_add, Multiset.coe_toList, ← Multiset.cons_coe, same]
      · rw [idle_prefix _ fun v member => idle left v (free v (Multiset.mem_toList.mp member))]
        change under consume ((branch value left).append fun world => (later world).bind branch) =
          under consume ((branch value left).append ((Search.superpose order).bind branch))
        rw [under_append, under_append, run]

/-! ## A conjunction read by lookups -/

/-- The rows offered for a pattern under the bindings that reached it. -/
abbrev Offer (Key Pattern Env Row : Type) := Key → Pattern → Env → List Row

/-- A lookup: what is offered, at the state in which it is asked. -/
abbrev Lookup (World Key Pattern Env Row : Type) := World → Offer Key Pattern Env Row

/-- A conjunction: the patterns in order, each with the key of what it reads. -/
abbrev Conjunction (Key Pattern : Type) := List (Key × Pattern)

/-- The matches of one pattern among some rows, under the bindings `env`. -/
def found (matchRow : Pattern → Row → Env → List Env) (rows : List Row) (pattern : Pattern)
    (env : Env) : List Env :=
  rows.flatMap fun row => matchRow pattern row env

/-- The answers of a conjunction: a match of the first pattern, then a match of
the next under the bindings it gave, and so on, with every copy. -/
def evaluate (matchRow : Pattern → Row → Env → List Env) (entry : Offer Key Pattern Env Row) :
    Conjunction Key Pattern → Env → List Env
  | [], env => [env]
  | (key, pattern) :: rest, env =>
      (found matchRow (entry key pattern env) pattern env).flatMap (evaluate matchRow entry rest)

/-- Conjunctions compose: the second is read under each answer of the first. -/
theorem evaluate_append (matchRow : Pattern → Row → Env → List Env)
    (entry : Offer Key Pattern Env Row) :
    ∀ (first second : Conjunction Key Pattern) (env : Env),
      evaluate matchRow entry (first ++ second) env =
        (evaluate matchRow entry first env).flatMap (evaluate matchRow entry second)
  | [], _, _ => by simp [evaluate]
  | (_, _) :: first, second, _ => by
      simp only [List.cons_append, evaluate, List.flatMap_assoc]
      exact List.flatMap_congr fun value _ => evaluate_append matchRow entry first second value

/-- The same conjunction, each pattern looked up when it is reached, under the
bindings that reached it and at the state the consumer has left. -/
def stream (matchRow : Pattern → Row → Env → List Env) (lookup : Lookup World Key Pattern Env Row) :
    Conjunction Key Pattern → Env → Search World Env
  | [], env => Search.superpose [env]
  | (key, pattern) :: rest, env =>
      Search.bind
        (fun world => Search.superpose (found matchRow (lookup world key pattern env) pattern env)
          world)
        (stream matchRow lookup rest)

/-- At this state the lookup gives the matches of the entry as a bag, except
some of which every answer that comes may be omitted now. -/
def Suffices (matchRow : Pattern → Row → Env → List Env) (entry : Offer Key Pattern Env Row)
    (lookup : Lookup World Key Pattern Env Row) (mayOmit : World → Env → Prop)
    (rest : Conjunction Key Pattern) (world : World) (key : Key) (pattern : Pattern)
    (env : Env) : Prop :=
  ∃ omitted : Multiset Env,
    (found matchRow (entry key pattern env) pattern env : Multiset Env) =
        omitted + (found matchRow (lookup world key pattern env) pattern env : Multiset Env) ∧
      ∀ value ∈ omitted, ∀ answer ∈ evaluate matchRow entry rest value, mayOmit world answer

/-- Every lookup the conjunction can make suffices, at every state. -/
def Enough (matchRow : Pattern → Row → Env → List Env) (entry : Offer Key Pattern Env Row)
    (lookup : Lookup World Key Pattern Env Row) (mayOmit : World → Env → Prop) :
    Conjunction Key Pattern → Env → Prop
  | [], _ => True
  | (key, pattern) :: rest, env =>
      (∀ world, Suffices matchRow entry lookup mayOmit rest world key pattern env) ∧
        ∀ value ∈ found matchRow (entry key pattern env) pattern env,
          Enough matchRow entry lookup mayOmit rest value

/-- **Lookups that suffice give the bag of the entry**, whatever the consumer
does between the answers. -/
theorem stream_gives (matchRow : Pattern → Row → Env → List Env)
    (entry : Offer Key Pattern Env Row) (lookup : Lookup World Key Pattern Env Row)
    {mayOmit : World → Env → Prop} :
    ∀ (reads : Conjunction Key Pattern) (env : Env),
      Enough matchRow entry lookup mayOmit reads env →
      ∀ world, Gives mayOmit (stream matchRow lookup reads env world) world
        (evaluate matchRow entry reads env : Multiset Env)
  | [], env, _, world => gives_superpose [env] world
  | (key, pattern) :: rest, env, ⟨here, later⟩, world => by
      obtain ⟨omitted, split, free⟩ := here world
      have first : Gives
          (fun world value => ∀ answer ∈ evaluate matchRow entry rest value, mayOmit world answer)
          (Search.superpose (found matchRow (lookup world key pattern env) pattern env) world) world
          (found matchRow (entry key pattern env) pattern env : Multiset Env) := by
        rw [split]
        exact (gives_superpose _ world).add_omitted free
      have whole := Gives.bind (mayOmit' := mayOmit)
        (next := stream matchRow lookup rest)
        (after := fun value => (evaluate matchRow entry rest value : Multiset Env))
        (fun _ _ allowed answer member => allowed answer (Multiset.mem_coe.mp member)) first
        fun value member world' =>
          stream_gives matchRow entry lookup rest value (later value (Multiset.mem_coe.mp member))
            world'
      rw [Multiset.coe_bind] at whole
      exact whole

theorem drain_bind_superpose {next : Env → Search World Env} {world : World}
    {after : Env → List Env} (same : ∀ value, (next value world).drain = (after value, world)) :
    ∀ values : List Env,
      (((Search.superpose values).bind next) world).drain = (values.flatMap after, world)
  | [] => rfl
  | value :: later => by
      change ((next value world).append ((Search.superpose later).bind next)).drain = _
      rw [Trace.drain_append, same value, drain_bind_superpose same later]
      rfl

/-- A consumer that leaves the state alone receives the answers of the lookups
at that state, and leaves it as it was. -/
theorem stream_drain (matchRow : Pattern → Row → Env → List Env)
    (lookup : Lookup World Key Pattern Env Row) (world : World) :
    ∀ (reads : Conjunction Key Pattern) (env : Env),
      (stream matchRow lookup reads env world).drain =
        (evaluate matchRow (lookup world) reads env, world)
  | [], _ => rfl
  | (_, _) :: rest, _ =>
      drain_bind_superpose (fun value => stream_drain matchRow lookup world rest value) _

/-- **The condition every implementation must meet to give the whole bag.**
Every conjunction, read by lookups, gives the bag of the entry, whatever the
consumer does between the answers, exactly when every lookup, at every state,
gives the matches of the entry: each copy, in any order. -/
theorem stream_gives_iff (matchRow : Pattern → Row → Env → List Env)
    (entry : Offer Key Pattern Env Row) (lookup : Lookup World Key Pattern Env Row) :
    (∀ reads env world, Gives Never (stream matchRow lookup reads env world) world
        (evaluate matchRow entry reads env : Multiset Env)) ↔
      ∀ world key pattern env,
        (found matchRow (lookup world key pattern env) pattern env).Perm
          (found matchRow (entry key pattern env) pattern env) := by
  constructor
  · intro gives world key pattern env
    have bag := (gives [(key, pattern)] env world).drain.1
    simpa only [stream_drain, evaluate, List.flatMap_singleton', Multiset.coe_eq_coe] using bag
  · intro same reads env
    refine stream_gives matchRow entry lookup reads env ?_
    induction reads generalizing env with
    | nil => trivial
    | cons read rest ih =>
        exact ⟨fun world => ⟨0, by
          rw [zero_add]; exact (Multiset.coe_eq_coe.mpr (same world read.1 read.2 env)).symm,
          by simp⟩, fun value _ => ih value⟩

/-! ## The case of a query tree -/

/-- A conjunction of one or more reads as a query tree. -/
def chain (read : Key × Pattern) : Conjunction Key Pattern → EntryQueryTree.Query Key Pattern
  | [] => .atom read.1 read.2
  | next :: rest => .seq (.atom read.1 read.2) (chain next rest)

theorem bind_superpose_single : ∀ values : List Env,
    ((Search.superpose values).bind fun value => (Search.superpose [value] : Search World Env)) =
      Search.superpose values
  | [] => rfl
  | value :: later => by
      funext world
      have rest : ((Search.superpose later).bind fun value =>
          (Search.superpose [value] : Search World Env)) = Search.superpose later :=
        bind_superpose_single later
      change Trace.answer value world
        ((Search.superpose later).bind fun value => Search.superpose [value]) = _
      rw [rest]
      rfl

/-- The streams of `EntryQueryTree` are those of the lookups that ignore the
pattern and the bindings. -/
theorem stream_chain (matchRow : Pattern → Row → Env → List Env)
    (readRows : World → Key → List Row) :
    ∀ (rest : Conjunction Key Pattern) (read : Key × Pattern) (env : Env),
      EntryQueryTree.stream matchRow readRows (chain read rest) env =
        stream matchRow (fun world key _ _ => readRows world key) (read :: rest) env
  | [], (key, pattern), env => by
      funext world
      exact (congrFun (bind_superpose_single (found matchRow (readRows world key) pattern env))
        world).symm
  | next :: rest, (key, pattern), env => by
      have tail := funext fun value => stream_chain matchRow readRows rest next value
      simp only [chain, EntryQueryTree.stream, tail]
      rfl

namespace Controls

/-- Rows are keyed values.  A pattern asks for the rows of one key, or for
those of the key the bindings hold; a match records the row's value. -/
inductive Ask where
  | key (k : Nat)
  | bound

def matchRow : Ask → Nat × Nat → List Nat → List (List Nat)
  | .key k, row, env => if row.1 = k then [env ++ [row.2]] else []
  | .bound, row, env => if env.head? = some row.1 then [env ++ [row.2]] else []

/-- Two rows of key `0`, each naming a key, and the rows of those keys. -/
def entry : List (Nat × Nat) := [(0, 5), (0, 6), (5, 50), (6, 60), (6, 61), (7, 70)]

/-- The rows of key `0`, then the rows of the key each of them names. -/
def reads : Conjunction Unit Ask := [((), .key 0), ((), .bound)]

theorem entry_answers :
    evaluate matchRow (fun _ _ _ => entry) reads [] = [[5, 50], [6, 60], [6, 61]] := by decide

/-- A lookup that reads only the rows of the key it was given, the last first. -/
def byKey (rows : List (Nat × Nat)) : Offer Unit Ask (List Nat) (Nat × Nat)
  | _, .key k, _ => (rows.filter fun row => row.1 = k).reverse
  | _, .bound, env => (rows.filter fun row => env.head? = some row.1).reverse

/-- Positive: on the entry's rows it offers fewer rows, in another order, and
gives every match. -/
theorem keyed_lookup_gives (pattern : Ask) (env : List Nat) :
    (found matchRow (byKey entry () pattern env) pattern env).Perm
      (found matchRow entry pattern env) := by
  have kept (p : Nat × Nat → Bool)
      (covers : ∀ row, p row = false → matchRow pattern row env = []) (rows : List (Nat × Nat)) :
      ((rows.filter p).flatMap fun row => matchRow pattern row env) =
        rows.flatMap fun row => matchRow pattern row env := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
        cases used : p row <;> simp [used, ih, covers row]
  cases pattern with
  | key k =>
      refine ((List.reverse_perm _).flatMap_right _).trans (List.Perm.of_eq (kept _ ?_ entry))
      intro row other
      simpa [matchRow] using other
  | bound =>
      refine ((List.reverse_perm _).flatMap_right _).trans (List.Perm.of_eq (kept _ ?_ entry))
      intro row other
      simpa [matchRow] using other

/-- What a consumer that edits the rows after each answer receives. -/
def received (lookup : Lookup (List (Nat × Nat)) Unit Ask (List Nat) (Nat × Nat))
    (edit : List (Nat × Nat) → List (Nat × Nat)) : List (List Nat) :=
  (under (fun _ rows => edit rows) (stream matchRow lookup reads [] entry)).1

/-- Negative: a row added after the first answer is found by a lookup made later
on the present rows. -/
theorem added_row_is_found :
    ((received byKey fun rows => if (5, 51) ∈ rows then rows else rows ++ [(5, 51)]).count [5, 51],
      (evaluate matchRow (fun _ _ _ => entry) reads []).count [5, 51]) = (1, 0) := by decide

/-- A lookup that finds at most one row of a key. -/
def firstOfKey (rows : List (Nat × Nat)) : Offer Unit Ask (List Nat) (Nat × Nat) :=
  fun key pattern env => match pattern with
    | .key _ => byKey rows key pattern env
    | .bound => (byKey rows key pattern env).take 1

/-- Negative: a match is lost while its row is present. -/
theorem present_row_is_passed_over :
    (received firstOfKey id).length = 2 ∧
      (evaluate matchRow (fun _ _ _ => entry) reads []).length = 3 := by decide

end Controls

end Mettapedia.Machines.Cursor.EntryLookup
