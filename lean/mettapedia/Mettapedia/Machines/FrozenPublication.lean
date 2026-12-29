module

public import Mettapedia.Machines.SpeculativePublication

/-!
# Parallel queries against a frozen table of future bindings

Each successful job publishes a binding whose key and visible value
are known before checking. The checked evidence, further validation
and any change to private state remain ordered. Queries may follow
links and observe absence. Every query uses the same program family.

One index contains the whole batch. A worker at position i reads the
new value only below i, otherwise it reads the old table. With distinct
keys this gives exactly the successive serial views. A failed job
cannot confer authority on any subsequent answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FrozenPublication

open SpeculativePublication

variable {Key Value Query Private Candidate Output Reason : Type}

abbrev Store (Key Value : Type) := Key → Option Value
abbrev Table (Key Value : Type) := Key → Option (Nat × Value)

structure Binding (Query Key Value : Type) where
  key : Query → Key
  value : Query → Value

variable (b : Binding Query Key Value)

def names (jobs : List (Job Query)) := jobs.map fun j => b.key j.query

/-- Serial observation before checking the job at i. A future insertion
does not hide an old binding until the insertion itself has succeeded. -/
def view (old : Store Key Value) (table : Table Key Value) (i : Nat) : Store Key Value :=
  fun k => match table k with
  | none => old k
  | some (n,v) => if n < i then some v else old k

theorem view_zero (old : Store Key Value) (table : Table Key Value) :
    view old table 0 = old := by
  funext k
  unfold view
  cases table k <;> simp

/-- Every occupied slot of the partial index predates i. -/
def Earlier (table : Table Key Value) (i : Nat) : Prop :=
  ∀ k n v, table k = some (n,v) → n < i

/-- No key at this position other than the one the job promises. -/
structure At (table : Table Key Value) (i : Nat) (k : Key) (v : Value) : Prop where
  hit : table k = some (i,v)
  only : ∀ q w, table q = some (i,w) → q = k

inductive Tracks (table : Table Key Value) : Nat → List (Job Query) → Prop
  | nil (i) : Tracks table i []
  | cons {i j jobs} : At table i (b.key j.query) (b.value j.query) →
      Tracks table (i+1) jobs → Tracks table i (j :: jobs)

variable [DecidableEq Key]

def install (s : Store Key Value) (q : Query) :=
  Function.update s (b.key q) (some (b.value q))

def reserve (t : Table Key Value) (i : Nat) (j : Job Query) : Table Key Value :=
  Function.update t (b.key j.query) (some (i,b.value j.query))

def index (t : Table Key Value) (i : Nat) : List (Job Query) → Table Key Value
  | [] => t
  | j :: jobs => index (reserve b t i j) (i+1) jobs

variable {t : Table Key Value} {i : Nat}

theorem earlier_reserve (early : Earlier t i) (j : Job Query) :
    Earlier (reserve b t i j) (i+1) := by
  intro k n v hit
  by_cases eq : k = b.key j.query
  · simp [reserve,eq] at hit
    omega
  · rw [reserve,Function.update_of_ne eq] at hit
    exact Nat.lt_succ_of_lt (early k n v hit)

theorem index_miss (jobs : List (Job Query)) {k : Key} (absent : k ∉ names b jobs) :
    index b t i jobs k = t k := by
  induction jobs generalizing t i with
  | nil => rfl
  | cons j jobs ih =>
    simp only [names,List.map_cons,List.mem_cons,not_or] at absent
    rw [index,ih absent.2,reserve,Function.update_of_ne absent.1]

/-- An old position can never be forged by a later reservation. -/
theorem index_earlier (jobs : List (Job Query)) {k : Key} {n : Nat} {v : Value}
    (lt : n < i) (hit : index b t i jobs k = some (n,v)) : t k = some (n,v) := by
  induction jobs generalizing t i with
  | nil => exact hit
  | cons j rest ih =>
    rw [index] at hit
    have old := ih (Nat.lt_succ_of_lt lt) hit
    by_cases eq : k = b.key j.query
    · simp [reserve,eq] at old
      omega
    · rwa [reserve,Function.update_of_ne eq] at old

theorem tracks (jobs : List (Job Query)) (early : Earlier t i) (fresh : (names b jobs).Nodup) :
    Tracks b (index b t i jobs) i jobs := by
  induction jobs generalizing i t with
  | nil => exact .nil _
  | cons j rest ih =>
    change (b.key j.query :: names b rest).Nodup at fresh
    obtain ⟨unused,distinct⟩ := List.nodup_cons.mp fresh
    rw [index]
    refine .cons ⟨?_,?_⟩ (ih (earlier_reserve b early j) distinct)
    · rw [index_miss b rest unused,reserve,Function.update_self]
    · intro k v h
      by_contra ne
      have old := index_earlier b rest (Nat.lt_succ_self i) h
      rw [reserve,Function.update_of_ne ne] at old
      exact Nat.lt_irrefl _ (early _ _ _ old)

theorem advance (old : Store Key Value) (q : Query)
    (slot : At t i (b.key q) (b.value q)) :
    view old t (i+1) = install b (view old t i) q := by
  funext k
  by_cases same : k = b.key q
  · subst k
    simp [view,install,slot.hit]
  rw [install,Function.update_of_ne same]
  unfold view
  cases h : t k with
  | none => rfl
  | some pair =>
    obtain ⟨n,v⟩ := pair
    have ne : n ≠ i := fun e => same (slot.only _ _ (e ▸ h))
    simp only [show (n < i+1) ↔ (n < i) by omega]

section Execution

abbrev Memory (Key Value Private : Type) := Store Key Value × Private

/-- The coordinator can inspect the complete previous state and reject
a candidate. On success, the worker-visible value is determined by the
request. Private metadata and output may depend on the actual answer. -/
abbrev Authorize (Key Value Query Private Candidate Output Reason : Type) :=
  Memory Key Value Private → Query → Candidate → Except (Issue Reason) (Private × Output)

abbrev Queries (Key Value Query Reason Candidate : Type) :=
  Query → ReadOnlyQuery.Program Key (Option Value) (Except Reason Candidate)

variable (queries : Queries Key Value Query Reason Candidate)
    (auth : Authorize Key Value Query Private Candidate Output Reason)

def publish : Accept (Memory Key Value Private) Query Candidate Output Reason :=
  fun state q candidate =>
    match auth state q candidate with
    | .error why => .error why
    | .ok (priv,out) => .ok ((install b state.1 q,priv),out)

def observe (store : Store Key Value) (j : Job Query) : Except Reason Candidate :=
  (ReadOnlyQuery.run store (queries j.query)).answer

/-- Every input of this calculation is known before any validation.
Even a later job that asks about an earlier one can start immediately. -/
def batch (old : Store Key Value) (table : Table Key Value) (i : Nat) :
    List (Job Query) → List (Job Query × Except Reason Candidate)
  | [] => []
  | j :: jobs => (j,observe queries (view old table i) j) :: batch old table (i+1) jobs

def commit (i : Nat) (state : Memory Key Value Private) :
    List (Job Query × Except Reason Candidate) → Result (Memory Key Value Private) Output Reason
  | [] => ⟨state,[],none⟩
  | (j,answer) :: later =>
    match invoke (publish b auth) state j answer with
    | .error why => ⟨state,[],some (i,why)⟩
    | .ok (state',out) =>
      let remaining := commit (i+1) state' later
      { remaining with outputs := out :: remaining.outputs }

def check (state : Memory Key Value Private) (q : Query) :=
  (ReadOnlyQuery.run state.1 (queries q)).answer

theorem updated {s s' : Memory Key Value Private} {j : Job Query}
    {answer : Except Reason Candidate} {out : Output}
    (ok : invoke (publish b auth) s j answer = .ok (s',out)) :
    s'.1 = install b s.1 j.query := by
  unfold invoke publish at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  rfl

theorem commit_exact (old : Store Key Value) (s : Memory Key Value Private)
    (jobs : List (Job Query)) (assigned : Tracks b t i jobs) (atCut : s.1 = view old t i) :
    commit b auth i s (batch queries old t i jobs) =
      serial (publish b auth) (check queries) i s jobs := by
  induction assigned generalizing s with
  | nil => rfl
  | @cons i j jobs slot _ ih =>
    rw [batch,commit,serial]
    have same : observe queries (view old t i) j = check queries s j.query := by
      unfold observe check
      rw [atCut]
    rw [same]
    cases h : invoke (publish b auth) s j (check queries s j.query) with
    | error => rfl
    | ok pair =>
      obtain ⟨next,out⟩ := pair
      have proj : next.1 = view old t (i+1) := by
        rw [updated b auth h,atCut,advance b old j.query slot]
      exact congrArg (fun r : Result (Memory Key Value Private) Output Reason =>
        { r with outputs := out :: r.outputs }) (ih next proj)

def blank : Table Key Value := fun _ => none

def frozen (s : Memory Key Value Private) (jobs : List (Job Query)) :=
  commit b auth 0 s (batch queries s.1 (index b blank 0 jobs) 0 jobs)

theorem frozen_exact (s : Memory Key Value Private) (jobs : List (Job Query))
    (distinct : (names b jobs).Nodup) :
    frozen b queries auth s jobs = serial (publish b auth) (check queries) 0 s jobs := by
  have early : Earlier (blank : Table Key Value) 0 := by intro _ _ _; nofun
  exact commit_exact b queries auth s.1 s jobs (tracks b jobs early distinct) (view_zero _ _).symm

/-- Repeated keys and explicit scheduling barriers use the serial
route. No requirement of distinctness is imposed on the client. -/
def dispatch (mode : Publication) (s : Memory Key Value Private) (jobs : List (Job Query)) :=
  finish mode s (if (names b jobs).Nodup ∧ jobs.any (·.barrier) = false
                 then frozen b queries auth s jobs
                 else serial (publish b auth) (check queries) 0 s jobs)

theorem dispatch_exact (mode : Publication) (s : Memory Key Value Private) (jobs : List (Job Query)) :
    dispatch b queries auth mode s jobs =
      finish mode s (serial (publish b auth) (check queries) 0 s jobs) := by
  unfold dispatch
  split
  · next valid => rw [frozen_exact b queries auth s jobs valid.1]
  · rfl

end Execution

section Reuse

variable (queries : Queries Key Value Query Reason Candidate)
    (auth : Authorize Key Value Query Private Candidate Output Reason)
    {Authority : Type} (stamp : Private → Authority)

/-- The general speculative coordinator can use a read certificate
instead of the batch index. Its authority stamp may conservatively
distinguish private versions of the same visible table. -/
def observer : ReadCertifiedQueryReuse.Supported.Family (Memory Key Value Private) Authority
    Query Key (Option Value) (Except Reason Candidate) where
  authority s := stamp s.2
  memory s := s.1
  observe s q := ReadOnlyQuery.run s.1 (queries q)
  certifies s q := ReadOnlyQuery.run_agrees s.1 (queries q)
  stable := by
    intro first second q _ agree
    exact congrArg ReadOnlyQuery.Observation.answer
      (ReadOnlyQuery.run_eq_of_agrees first.1 second.1 (queries q) agree)

theorem agreement [DecidableEq Authority] [DecidableEq Query] [DecidableEq Value]
    (mode : Publication) (inbox : Inbox (observer queries stamp))
    (s : Memory Key Value Private) (jobs : List (Job Query)) :
    dispatch b queries auth mode s jobs =
      SpeculativePublication.run (publish b auth) (observer queries stamp) mode inbox s jobs := by
  rw [dispatch_exact,serial_equivalence]
  rfl

end Reuse

namespace Examples

/-- Publish a value after checking an optional dependency. A dependency
points first to a binding and then to the cell whose value we use. -/
structure Row where
  name : Nat
  value : Nat
  dependency : Option Nat := none
  deriving DecidableEq

def binding : Binding Row Nat Nat := ⟨Row.name,Row.value⟩

def compute : Queries Nat Nat Row Nat Nat := fun q =>
  match q.dependency with
  | none => .pure (.ok q.value)
  | some k => .read k fun
    | none => .pure (.error k)
    | some p => .read p fun
      | none => .pure (.error p)
      | some v => .pure (.ok v)

def authorize : Authorize Nat Nat Row (List Nat) Nat Nat Nat := fun s q v =>
  if q.name ∈ s.2 then .error (.refused q.name)
  else .ok (q.name :: s.2,v)

def zero : Memory Nat Nat (List Nat) := (fun _ => none,[])

def head : Job Row := {query := ⟨1,2,none⟩}
def middle : Job Row := {query := ⟨2,40,none⟩}
def use : Job Row := {query := ⟨3,7,some 1⟩}

theorem earlier_available :
    let r := frozen binding compute authorize zero [head,middle,use]
    r.outputs = [2,40,40] ∧ r.state.1 3 = some 7 ∧ r.state.2 = [3,2,1] ∧ r.fault = none := by
  decide +kernel

/-- In the global table the second lookup would succeed. Before the
middle job, its absence is observed and no subsequent job can commit. -/
theorem later_absent :
    let jobs := [head,use,middle]
    let r := frozen binding compute authorize zero jobs
    (index binding blank 0 jobs) 2 = some (2,40) ∧ r.state.1 2 = none ∧
      r.outputs = [2] ∧ r.fault = some (1,.refused 2) := by
  decide +kernel

theorem cancelled_prefix :
    let jobs := [head,{middle with stopped := some .interrupted},use]
    let a := dispatch binding compute authorize .atomic zero jobs
    let o := dispatch binding compute authorize .ordered zero jobs
    a.outputs = [] ∧ a.state.1 1 = none ∧ o.outputs = [2] ∧
      a.fault = some (1,.unavailable .interrupted) ∧ a.fault = o.fault := by
  decide +kernel

/-- An unguarded index loses the first binding when the same key
occurs twice. Serial fallback preserves the dependent answer and
finds the actual duplicate at its own position. -/
theorem repeated_key :
    let jobs := [head,middle,use,{head with query := ⟨1,17,none⟩}]
    let bad := frozen binding compute authorize zero jobs
    let right := dispatch binding compute authorize .ordered zero jobs
    bad.fault = some (2,.refused 1) ∧ right.outputs = [2,40,40] ∧
      right.fault = some (3,.refused 1) := by
  decide +kernel

end Examples

end Mettapedia.Machines.FrozenPublication
