module

public import Mettapedia.OSLF.Framework.SuccessorFrontier
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Nodup

/-!
# Running a step relation with partial successor lists

A reader supplies a finite row on each visit. Every target must be an
actual successor. The converse is needed only for a row marked complete.
The search stores even unfinished rows. Their targets can already be
explored, and their sources remain obligations after the queue drains.

The observation here is reachability of states and of normal forms. A row
retains its duplicate edges, but a second path to a state does not start
another visit. The search makes no assertion about the number of paths,
inevitability, a preferred result, or the absence of an infinite run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch

open Relation

universe u

variable {X : Type u} {step : X → X → Prop} {start : X}

structure Row (X : Type u) where
  targets : List X
  complete : Bool

/-- Only the second direction needs exhaustion. -/
structure Row.Valid (step : X → X → Prop) (x : X) (r : Row X) : Prop where
  sound : ∀ y ∈ r.targets, step x y
  covers : r.complete = true → ∀ y, step x y → y ∈ r.targets

/-- The order of the rows is the reverse order of visits. -/
structure Search (X : Type u) where
  rows : List (X × Row X)
  queue : List X

namespace Search

variable {s : Search X} {read : X → Row X}

def beginAt (x : X) : Search X := ⟨[], [x]⟩

def found (s : Search X) : List X := s.rows.map Prod.fst ++ s.queue

def forms (s : Search X) : List X :=
  (s.rows.filter fun p => p.2.complete && p.2.targets.isEmpty).map Prod.fst

def finished (s : Search X) : Bool :=
  s.queue.isEmpty && s.rows.all (fun p => p.2.complete)

theorem finished_iff : s.finished = true ↔
    s.queue = [] ∧ ∀ p ∈ s.rows, p.2.complete = true := by
  simp [finished, List.all_eq_true]

theorem mem_forms {x : X} : x ∈ s.forms ↔
    ∃ r, (x,r) ∈ s.rows ∧ r.complete = true ∧ r.targets = [] := by
  simp [forms, List.mem_map, List.mem_filter]

structure Valid (step : X → X → Prop) (start : X) (s : Search X) : Prop where
  unique : s.found.Nodup
  root : start ∈ s.found
  paths : ∀ y ∈ s.found, ReflTransGen step start y
  localStep : ∀ p ∈ s.rows, p.2.Valid step p.1
  recorded : ∀ p ∈ s.rows, ∀ y ∈ p.2.targets, y ∈ s.found

theorem initial : (beginAt start).Valid step start := by
  constructor
  · simp [found, beginAt]
  · simp [found, beginAt]
  · simpa [found, beginAt] using (ReflTransGen.refl : ReflTransGen step start start)
  · simp [beginAt]
  · simp [beginAt]

theorem visited {p : X × Row X} (h : p ∈ s.rows) : p.1 ∈ s.found :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem Valid.form (v : Valid step start s) {x : X} (h : x ∈ s.forms) :
    ReflTransGen step start x ∧ ¬∃ y, step x y := by
  obtain ⟨r, hr, full, empty⟩ := mem_forms.mp h
  refine ⟨v.paths _ (visited hr), ?_⟩
  rintro ⟨y,e⟩
  have hit : y ∈ r.targets := (v.localStep _ hr).covers full y e
  simp [empty] at hit

theorem Valid.reached (v : Valid step start s) (done : s.finished = true) (x : X) :
    x ∈ s.found ↔ ReflTransGen step start x := by
  obtain ⟨nil,full⟩ := finished_iff.mp done
  refine ⟨v.paths _, ?_⟩
  intro path
  induction path with
  | refl => exact v.root
  | @tail y z _ edge ih =>
    rw [found, nil, List.append_nil] at ih
    obtain ⟨⟨a,r⟩,hr,eq⟩ := List.mem_map.mp ih
    change a = y at eq
    subst a
    exact v.recorded _ hr z ((v.localStep _ hr).covers (full _ hr) _ edge)

theorem Valid.form_iff (v : Valid step start s) (done : s.finished = true) (x : X) :
    x ∈ s.forms ↔ ReflTransGen step start x ∧ ¬∃ y, step x y := by
  refine ⟨v.form, ?_⟩
  rintro ⟨path, normal⟩
  have hit := (v.reached done x).mpr path
  obtain ⟨nil,full⟩ := finished_iff.mp done
  rw [found, nil, List.append_nil] at hit
  obtain ⟨⟨a,r⟩,hr,eq⟩ := List.mem_map.mp hit
  change a = x at eq
  subst a
  refine mem_forms.mpr ⟨r,hr,full _ hr,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  exact fun y hy => normal ⟨y,(v.localStep _ hr).sound _ hy⟩

section Driver

variable [DecidableEq X]

/-- Wait for the next pass before reopening an incomplete row. A waiting
source cannot starve the rest of the queue. -/
def visit (read : X → Row X) (s : Search X) : Search X :=
  match s.queue with
  | [] => s
  | x :: rest =>
    let r := read x
    let fresh := r.targets.dedup.filter fun y => decide (y ∉ s.found)
    ⟨(x,r) :: s.rows, rest ++ fresh⟩

def run (read : X → Row X) : Nat → Search X → Search X
  | 0, s => s
  | n+1, s => run read n (visit read s)

theorem run_add (read : X → Row X) (n m : Nat) (s : Search X) :
    run read (n+m) s = run read m (run read n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => simp only [Nat.succ_add, run, ih]

private theorem visit_perm {x : X} {rest : List X} (eq : s.queue = x :: rest) :
    (visit read s).found.Perm
      (s.found ++ (read x).targets.dedup.filter (fun y => decide (y ∉ s.found))) := by
  let fresh := (read x).targets.dedup.filter fun y => decide (y ∉ s.found)
  have p : (x :: (s.rows.map Prod.fst ++ rest)).Perm s.found := by
    rw [found, eq]
    exact List.perm_middle.symm
  unfold visit
  rw [eq]
  simpa only [found, List.map_cons, List.cons_append, List.append_assoc, fresh] using
    p.append_right fresh

private theorem mem_visit {x y : X} {rest : List X} (eq : s.queue = x :: rest) :
    y ∈ (visit read s).found ↔ y ∈ s.found ∨ y ∈ (read x).targets := by
  rw [(visit_perm (read := read) eq).mem_iff]
  by_cases seen : y ∈ s.found <;> simp [seen]

/-- A visit never loses the other queued states or the states already read. -/
theorem found_subset_run (read : X → Row X) (n : Nat) (s : Search X) :
    s.found ⊆ (run read n s).found := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [run]
    refine List.Subset.trans ?_ (ih _)
    intro x hx
    cases eq : s.queue with
    | nil => simpa [visit, eq] using hx
    | cons => exact (mem_visit eq).mpr (.inl hx)

theorem Valid.visit (v : Valid step start s) (ok : ∀ x, (read x).Valid step x) :
    Valid step start (Search.visit read s) := by
  cases eq : s.queue with
  | nil => simpa [Search.visit, eq] using v
  | cons x rest =>
    have here : x ∈ s.found := by simp [found, eq]
    have keep : ∀ y ∈ s.found, y ∈ (Search.visit read s).found :=
      fun _ h => (mem_visit eq).mpr (.inl h)
    have rows : (Search.visit read s).rows = (x,read x) :: s.rows := by
      simp [Search.visit, eq]
    constructor
    · apply (visit_perm eq).nodup_iff.mpr
      refine List.nodup_append.mpr ⟨v.unique,(List.nodup_dedup _).filter _,?_⟩
      intro y hy z hz same
      subst z
      exact of_decide_eq_true (List.mem_filter.mp hz).2 hy
    · exact keep _ v.root
    · intro y hy
      rcases (mem_visit eq).mp hy with old | new
      · exact v.paths _ old
      · exact (v.paths _ here).tail ((ok x).sound _ new)
    · rw [rows]
      exact List.forall_mem_cons.mpr ⟨ok x,v.localStep⟩
    · rw [rows]
      rw [List.forall_mem_cons]
      exact ⟨fun y h => (mem_visit eq).mpr (.inr h),
        fun p hp y h => keep y (v.recorded p hp y h)⟩

theorem Valid.run (v : Valid step start s) (ok : ∀ x, (read x).Valid step x) (n : Nat) :
    Valid step start (Search.run read n s) := by
  induction n generalizing s with
  | zero => exact v
  | succ n ih => exact ih (v.visit ok)

/-- A nonempty queue spends one visit. A pass cannot revisit an earlier source. -/
theorem counted (read : X → Row X) (n : Nat) (s : Search X) :
    (run read n s).queue = [] ∨ (run read n s).rows.length = s.rows.length + n := by
  induction n generalizing s with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [run]
    cases eq : s.queue with
    | nil =>
      left
      have empty (m : Nat) : run read m s = s := by
        induction m with
        | zero => rfl
        | succ m hm => simp [run, visit, eq, hm]
      simp only [visit, eq, empty]
    | cons x rest =>
      refine (ih (visit read s)).imp_right fun count => ?_
      rw [count]
      simp only [visit, eq, List.length_cons]
      omega

/-- A finite cover need not be provided to the search. It bounds visits
even if some rows remain incomplete or a target occurs many times. -/
theorem Valid.drains (v : Valid step start s) (ok : ∀ x, (read x).Valid step x)
    (cover : List X) (spans : ∀ x, ReflTransGen step start x → x ∈ cover)
    (n : Nat) (enough : cover.length ≤ s.rows.length + n) :
    (Search.run read n s).queue = [] := by
  rcases counted read n s with nil | count
  · exact nil
  have final := v.run ok n
  have incl : (Search.run read n s).found ⊆ cover :=
    fun {x} hx => spans x (final.paths x hx)
  have bound := final.unique.length_le_of_subset incl
  rw [found, List.length_append, List.length_map, count] at bound
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem fully_read (read : X → Row X) (full : ∀ x, (read x).complete = true)
    (n : Nat) (s : Search X) (old : ∀ p ∈ s.rows, p.2.complete = true) :
    ∀ p ∈ (run read n s).rows, p.2.complete = true := by
  induction n generalizing s with
  | zero => exact old
  | succ n ih =>
    rw [run]
    apply ih
    cases eq : s.queue with
    | nil => simpa [visit, eq] using old
    | cons x rest =>
      simp only [visit, eq, List.forall_mem_cons]
      exact ⟨full x,old⟩

/-- Every sufficient budget returns exactly the normal forms, even
when some runs are infinite. A completed cycle can give the empty list. -/
theorem finite (read : X → Row X) (ok : ∀ x, (read x).Valid step x)
    (full : ∀ x, (read x).complete = true)
    (cover : List X) (spans : ∀ x, ReflTransGen step start x → x ∈ cover)
    (n : Nat) (enough : cover.length ≤ n) :
    let s := run read n (beginAt start)
    s.finished = true ∧
    (∀ x, x ∈ s.found ↔ ReflTransGen step start x) ∧
    (∀ x, x ∈ s.forms ↔ ReflTransGen step start x ∧ ¬∃ y, step x y) := by
  intro s
  have v := initial (step := step) (start := start)
  have done : s.finished = true :=
    finished_iff.mpr ⟨v.drains ok cover spans n (by simpa [beginAt] using enough),
      fully_read read full n _ (by simp [beginAt])⟩
  exact ⟨done, (v.run ok n).reached done, (v.run ok n).form_iff done⟩

end Driver

/-- Reopen precisely the incomplete and invalidated rows. All their earlier
targets remain reachable when the new step relation extends the old one.
The old pending queue stays in front of the requests for another visit. -/
def retry (keep : X → Bool) (s : Search X) : Search X :=
  let save := fun p : X × Row X => p.2.complete && keep p.1
  ⟨s.rows.filter save,
    s.queue ++ (s.rows.filter (fun p => !save p)).map Prod.fst⟩

theorem retry_found (keep : X → Bool) (s : Search X) :
    (s.retry keep).found.Perm s.found := by
  let save := fun p : X × Row X => p.2.complete && keep p.1
  have p := ((List.filter_append_perm save s.rows).map Prod.fst).append_right s.queue
  rw [List.map_append, List.append_assoc] at p
  exact (List.perm_append_comm.append_left _).trans p

theorem retry_full (keep : X → Bool) (s : Search X) :
    ∀ p ∈ (s.retry keep).rows, p.2.complete = true := by
  intro p h
  exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1

/-- An extension preserves the old positive paths. A retained exhaustive
row additionally needs reflection of outgoing edges at its own source.
This is a local condition, even for an infinite surrounding graph. -/
theorem Valid.retry {later : X → X → Prop} (v : Valid step start s)
    (keep : X → Bool) (forward : ∀ x y, step x y → later x y)
    (back : ∀ p ∈ s.rows, p.2.complete = true → keep p.1 = true →
      ∀ y, later p.1 y → step p.1 y) :
    Valid later start (s.retry keep) := by
  have perm := retry_found keep s
  refine ⟨perm.nodup_iff.mpr v.unique, perm.mem_iff.mpr v.root, ?_, ?_, ?_⟩
  · intro x hx
    exact ReflTransGen.mono forward start x (v.paths x (perm.mem_iff.mp hx))
  · intro p h
    obtain ⟨old, test⟩ := List.mem_filter.mp h
    obtain ⟨full,stable⟩ := Bool.and_eq_true_iff.mp test
    have row := v.localStep p old
    refine ⟨fun y e => forward _ _ (row.sound y e), ?_⟩
    exact fun _ y e => row.covers full y (back p old full stable y e)
  · exact fun p h y e => perm.mem_iff.mpr (v.recorded p (List.mem_filter.mp h).1 y e)

/-- Within one fixed reading, a new pass need only revisit unfinished rows. -/
theorem Valid.again (v : Valid step start s) :
    Valid step start (s.retry (fun _ => true)) :=
  v.retry _ (fun _ _ h => h) (fun _ _ _ _ _ h => h)

/-- Reusing a complete row after an extension is sound exactly when
that source acquired no new outgoing target. Multiplicity and labels
would require stronger conditions than this membership observation. -/
theorem Valid.retry_iff {later : X → X → Prop} (v : Valid step start s)
    (keep : X → Bool) (forward : ∀ x y, step x y → later x y) :
    Valid later start (s.retry keep) ↔
      ∀ p ∈ s.rows, p.2.complete = true → keep p.1 = true →
        ∀ y, later p.1 y → step p.1 y := by
  refine ⟨?_,v.retry keep forward⟩
  intro valid p member complete saved y edge
  have retained : p ∈ (s.retry keep).rows :=
    List.mem_filter.mpr ⟨member,Bool.and_eq_true_iff.mpr ⟨complete,saved⟩⟩
  exact (v.localStep _ member).sound _ ((valid.localStep p retained).covers complete _ edge)

section Reopening

variable {Y : Type*} [DecidableEq Y]

/-- After changing the class representation, carry every discovered
state forward. Even a source that already had successors may gain more.
No old claim that a row was complete crosses this boundary. -/
def reopen (key : X → Y) (s : Search X) : Search Y :=
  ⟨[], (s.found.map key).dedup⟩

theorem mem_reopen (key : X → Y) {y : Y} :
    y ∈ (s.reopen key).found ↔ ∃ x ∈ s.found, key x = y := by
  change y ∈ (s.found.map key).dedup ↔ _
  rw [List.mem_dedup, List.mem_map]

theorem Valid.reopen {later : Y → Y → Prop} (v : Valid step start s) (key : X → Y)
    (forward : ∀ x y, step x y → later (key x) (key y)) :
    Valid later (key start) (s.reopen key) := by
  refine ⟨List.nodup_dedup (s.found.map key), (mem_reopen _).mpr ⟨_,v.root,rfl⟩,
    ?_,by simp [Search.reopen],by simp [Search.reopen]⟩
  intro y seen
  obtain ⟨x,hit,rfl⟩ := (mem_reopen _).mp seen
  exact Relation.ReflTransGen.lift key forward _ _ (v.paths _ hit)

end Reopening

section Price

variable [DecidableEq X]

theorem visit_bound (read : X → Row X) (n : Nat) (s : Search X) :
    (run read n s).rows.length ≤ s.rows.length + n := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    apply (ih (visit read s)).trans
    cases eq : s.queue <;> simp only [visit, eq, List.length_cons] <;> omega

/-- After reopening, the exact number of visits needed for full rows
is the number of reachable states less the number of retained sources.
The algorithm needs no enumeration of the reachable states as input. -/
theorem Valid.ready_iff (v : Valid step start s)
    (ok : ∀ x, (read x).Valid step x) (total : ∀ x, (read x).complete = true)
    (old : ∀ p ∈ s.rows, p.2.complete = true)
    (states : List X) (once : states.Nodup)
    (exactly : ∀ x, x ∈ states ↔ ReflTransGen step start x) (n : Nat) :
    (Search.run read n s).finished = true ↔ states.length ≤ s.rows.length + n := by
  constructor
  · intro done
    have result := v.run ok n
    have incl : states ⊆ (Search.run read n s).found :=
      fun {x} hx => (result.reached done x).mpr ((exactly x).mp hx)
    have len := once.length_le_of_subset incl
    rw [found, (finished_iff.mp done).1, List.append_nil, List.length_map] at len
    exact len.trans (visit_bound read n s)
  · intro enough
    exact finished_iff.mpr ⟨v.drains ok states (fun x => (exactly x).mpr) n enough,
      fully_read read total n s old⟩

end Price

end Search
end Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
