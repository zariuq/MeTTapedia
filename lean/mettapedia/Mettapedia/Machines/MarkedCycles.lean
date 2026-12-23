module

public import Mettapedia.Machines.ObservedUndoLog
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.WellFounded

/-!
# Where a cycle has to be marked

Variables hold contents, and contents mention variables. When the graph of the mentions has a cycle,
a walk over it does not end by itself. The usual remedy is a mark on some of the contents. A walk
remembers the marked contents that it has met, stops when it meets one of them again, and follows all
others blindly. Over a finite store such walks end exactly when every cycle passes a marked content
(`walk_ends_iff`). In other words, the variables with a marked content are a *feedback vertex set* of
the graph.

The edges come and go. A write that a retry undoes leaves a record in the log, a write for good
leaves none, and a retry brings old contents back. So there is one graph for the computation, and one
for each open alternative, which finds older contents at its retry. This module says which writes need
a mark so that the marks are enough in all these graphs (`Marking.Step.safe`):

* A write is marked when its value leads back to the variable through contents without a mark.
* A write for good is marked also when some alternative finds a content in a variable that is not the
  present one. A variable that the alternative finds free does not count.
* A content comes back with its mark. (The mark is a part of the content.)
* New variables, saves, retries and cuts need nothing.

The first rule is exact (`Marking.Safe.write_iff`). For a write for good the exact condition is that
of the first rule, for each reader that finds the new content (`Marking.Safe.replace_iff`). The rule
above asks for less work and for more marks. As long as every record in the log is of a variable that
was free, no alternative finds another content (`present_of_free_records`).

A retry may also leave variables as they are that the alternative does not know, if what the
alternative knows mentions no others (`Marking.CyclesMarked.overlay`). So a machine need not keep the
records of such variables.

The contents are of any type. Nothing is said about terms.

## References

* R. M. Karp, *Reducibility among combinatorial problems*, in Complexity of Computer Computations,
  Plenum Press, 85–103, 1972: feedback node sets.
* D. R. Brownbridge, *Cyclic reference counting for combinator machines*, Functional Programming
  Languages and Computer Architecture, LNCS 201, 273–288, 1985: every cycle has a pointer of the
  second kind, and this has to survive each change of the graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MarkedCycles

open Relation (TransGen ReflTransGen)
open MarkedUndoLog (Logged)
open MarkedUndoLog.Logged (Keyed restore restore_keyed)
open ObservedUndoLog (replace)

universe u v

variable {X : Type u} {C : Type v}

/-! ## A store as a graph -/

/-- What counts of a content: the variables that it mentions, and whether it has a mark. -/
structure Marking (X : Type u) (C : Type v) where
  mentions : C → X → Prop
  marked : C → Prop

section Graph

variable (M : Marking X C) (σ : X → Option C)

/-- There is an edge from `v` to each variable that the content of `v` mentions. -/
def Marking.Edge (v w : X) : Prop := ∃ c, σ v = some c ∧ M.mentions c w

/-- An edge from a content without a mark. A walk follows it blindly. -/
def Marking.Blind (v w : X) : Prop := ∃ c, σ v = some c ∧ ¬ M.marked c ∧ M.mentions c w

/-- **Every cycle passes a marked content** (`cyclesMarked_iff`): no cycle has blind edges only. -/
def Marking.CyclesMarked : Prop := ∀ v, ¬ TransGen (M.Blind σ) v v

/-- **The content `c` leads back to `w`** through contents without a mark. -/
def Marking.LeadsBack (w : X) (c : C) : Prop := ∃ u, M.mentions c u ∧ ReflTransGen (M.Blind σ) u w

end Graph

variable {M : Marking X C} {σ σ' : X → Option C} {v w : X} {c : C} {s : Option C}

/-- A path is blind when no content on it has a mark, but for the last. -/
theorem blind_of_chain : ∀ {v : X} {l : List X}, (v :: (l ++ [w])).IsChain (M.Edge σ) →
    (∀ u ∈ v :: l, ∀ c, σ u = some c → ¬ M.marked c) → TransGen (M.Blind σ) v w
  | v, [], chain, free =>
    have ⟨c, found, mentions⟩ := (List.isChain_cons_cons.1 chain).1
    .single ⟨c, found, free v (.head _) c found, mentions⟩
  | v, _ :: _, chain, free =>
    have ⟨⟨c, found, mentions⟩, rest⟩ := List.isChain_cons_cons.1 chain
    .head ⟨c, found, free v (.head _) c found, mentions⟩
      (blind_of_chain rest fun u mem => free u (.tail _ mem))

theorem chain_of_blind (path : TransGen (M.Blind σ) v w) : ∃ l : List X,
    (v :: (l ++ [w])).IsChain (M.Edge σ) ∧
      ∀ u ∈ v :: l, ∀ c, σ u = some c → ¬ M.marked c := by
  have here {v u : X} : M.Blind σ v u → ∀ c, σ v = some c → ¬ M.marked c :=
    fun ⟨_, found, free, _⟩ _ found' => Option.some.inj (found.symm.trans found') ▸ free
  have edge {v u : X} : M.Blind σ v u → M.Edge σ v u := fun ⟨c, found, _, mentions⟩ =>
    ⟨c, found, mentions⟩
  induction path using TransGen.head_induction_on with
  | single first =>
    exact ⟨[], List.isChain_cons_cons.2 ⟨edge first, .singleton _⟩,
      List.forall_mem_singleton.2 (here first)⟩
  | head first _ ih =>
    obtain ⟨l, chain, free⟩ := ih
    exact ⟨_ :: l, List.isChain_cons_cons.2 ⟨edge first, chain⟩,
      List.forall_mem_cons.2 ⟨here first, free⟩⟩

/-- **The variables with a marked content meet every cycle.** -/
theorem cyclesMarked_iff : M.CyclesMarked σ ↔ ∀ (v : X) (l : List X),
    (v :: (l ++ [v])).IsChain (M.Edge σ) → ∃ u ∈ v :: l, ∃ c, σ u = some c ∧ M.marked c := by
  constructor
  · intro marked v l cycle
    by_contra none
    exact marked v (blind_of_chain cycle fun u mem c found mark => none ⟨u, mem, c, found, mark⟩)
  · intro marks v cycle
    obtain ⟨l, chain, free⟩ := chain_of_blind cycle
    obtain ⟨u, mem, c, found, mark⟩ := marks v l chain
    exact free u mem c found mark

/-- Without edges there is no cycle. -/
theorem Marking.CyclesMarked.empty : M.CyclesMarked fun _ => none := fun _ cycle => by
  obtain ⟨_, ⟨_, found, _⟩, _⟩ := TransGen.head'_iff.1 cycle
  cases found

/-- A store that holds less has fewer blind edges. -/
theorem Marking.Blind.of_less (less : ∀ v c, σ' v = some c → σ v = some c) {v w : X} :
    M.Blind σ' v w → M.Blind σ v w := fun ⟨c, found, rest⟩ => ⟨c, less v c found, rest⟩

theorem Marking.CyclesMarked.mono (marked : M.CyclesMarked σ)
    (sub : ∀ v w, M.Blind σ' v w → M.Blind σ v w) : M.CyclesMarked σ' :=
  fun v cycle => marked v (TransGen.mono sub v v cycle)

theorem Marking.LeadsBack.mono (back : M.LeadsBack σ' w c)
    (sub : ∀ v w, M.Blind σ' v w → M.Blind σ v w) : M.LeadsBack σ w c :=
  have ⟨u, mentions, path⟩ := back
  ⟨u, mentions, ReflTransGen.mono sub u w path⟩

/-- Nothing leads back to a variable that no content mentions. -/
theorem not_leadsBack (own : ¬ M.mentions c w) (none : ∀ v c', σ v = some c' → ¬ M.mentions c' w) :
    ¬ M.LeadsBack σ w c := by
  rintro ⟨u, mentions, path⟩
  rcases path.cases_tail with rfl | ⟨v, _, c', found, _, mentions'⟩
  · exact own mentions
  · exact none v c' found mentions'

/-! ## One write -/

/-- A path to `w` need not pass `w` before its end. -/
theorem first_arrival {R : X → X → Prop} {u w : X} (path : ReflTransGen R u w) :
    ReflTransGen (fun a b => R a b ∧ a ≠ w) u w := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a _ edge _ ih =>
    by_cases here : a = w
    · subst here; exact .refl
    · exact .head ⟨edge, here⟩ ih

section Write

variable [DecidableEq X]

theorem blind_update_of_ne {u : X} (ne : v ≠ w) :
    M.Blind (Function.update σ w s) v u ↔ M.Blind σ v u := by
  simp only [Marking.Blind, Function.update_of_ne ne]

/-- What `w` itself holds does not matter for the way back to it. -/
theorem leadsBack_update : M.LeadsBack (Function.update σ w s) w c ↔ M.LeadsBack σ w c :=
  exists_congr fun u => and_congr_right fun _ =>
    ⟨fun path => ReflTransGen.mono (fun _ _ ⟨edge, ne⟩ => (blind_update_of_ne ne).1 edge) u w
      (first_arrival path),
    fun path => ReflTransGen.mono (fun _ _ ⟨edge, ne⟩ => (blind_update_of_ne ne).2 edge) u w
      (first_arrival path)⟩

/-- A blind path after a write was there before, or it passes the variable. -/
theorem old_or_through {u : X} (path : TransGen (M.Blind (Function.update σ w s)) v u) :
    TransGen (M.Blind σ) v u ∨ ReflTransGen (M.Blind (Function.update σ w s)) v w ∧
      TransGen (M.Blind (Function.update σ w s)) w u := by
  induction path with
  | single edge =>
    by_cases here : v = w
    · subst here; exact .inr ⟨.refl, .single edge⟩
    · exact .inl (.single ((blind_update_of_ne here).1 edge))
  | @tail a _ path edge ih =>
    rcases ih with old | ⟨before, onward⟩
    · by_cases here : a = w
      · subst here; exact .inr ⟨path.to_reflTransGen, .single edge⟩
      · exact .inl (.tail old ((blind_update_of_ne here).1 edge))
    · exact .inr ⟨before, .tail onward edge⟩

/-- **A write keeps every cycle marked exactly when its value has a mark or does not lead back.** -/
theorem cyclesMarked_update_iff (marked : M.CyclesMarked σ) :
    M.CyclesMarked (Function.update σ w s) ↔
      ∀ c, s = some c → M.LeadsBack σ w c → M.marked c := by
  constructor
  · rintro marked' c rfl back
    by_contra free
    obtain ⟨u, mentions, path⟩ := leadsBack_update.2 back
    exact marked' w (.head' ⟨c, Function.update_self .., free, mentions⟩ path)
  · intro rule v cycle
    rcases old_or_through cycle with old | ⟨before, onward⟩
    · exact marked v old
    · obtain ⟨u, ⟨c, found, free, mentions⟩, path⟩ :=
        TransGen.head'_iff.1 (onward.trans_left before)
      rw [Function.update_self] at found
      exact free (rule c found (leadsBack_update.1 ⟨u, mentions, path⟩))

end Write

/-! ## Two stores put together -/

open Classical in
/-- **A retry may leave alone what the alternative does not know.** `known` has the variables that it
knows. What it finds in them, `σ'`, mentions no others, but for marked contents. All other variables
keep what they hold, `σ`. -/
theorem Marking.CyclesMarked.overlay {known : X → Prop} (now : M.CyclesMarked σ)
    (old : M.CyclesMarked σ') (closed : ∀ v w, known v → M.Blind σ' v w → known w) :
    M.CyclesMarked fun v => if known v then σ' v else σ v := by
  let both : X → Option C := fun v => if known v then σ' v else σ v
  have inside {v w : X} (here : known v) (edge : M.Blind both v w) : M.Blind σ' v w :=
    have ⟨c, found, rest⟩ := edge
    ⟨c, (ite_eq_left here).symm.trans found, rest⟩
  have outside {v w : X} (there : ¬ known v) (edge : M.Blind both v w) : M.Blind σ v w :=
    have ⟨c, found, rest⟩ := edge
    ⟨c, (ite_eq_right there).symm.trans found, rest⟩
  -- A path that has come to a variable that is known stays among those.
  have stays {v w : X} (path : TransGen (M.Blind both) v w) (here : known v) :
      known w ∧ TransGen (M.Blind σ') v w := by
    induction path with
    | single edge => exact ⟨closed _ _ here (inside here edge), .single (inside here edge)⟩
    | tail _ edge ih => exact ⟨closed _ _ ih.1 (inside ih.1 edge), .tail ih.2 (inside ih.1 edge)⟩
  have avoids {v w : X} (path : TransGen (M.Blind both) v w) (there : ¬ known w) :
      TransGen (M.Blind σ) v w := by
    induction path with
    | single edge => exact .single (outside (fun h => there (closed _ _ h (inside h edge))) edge)
    | tail _ edge ih =>
      have before := fun h => there (closed _ _ h (inside h edge))
      exact .tail (ih before) (outside before edge)
  intro v cycle
  by_cases here : known v
  · exact old v (stays cycle here).2
  · exact now v (avoids cycle here)

/-! ## A store with a log -/

section Log

variable [DecidableEq X]

/-- A store of contents, with the records that undo its changes. -/
abbrev Heap (X : Type u) (C : Type v) := Keyed fun _ : X => Option C

/-- What the alternative finds at its retry that was saved when the log had `m` records. -/
def atRetry (L : Heap X C) (m : ℕ) : X → Option C := (L.rollback restore m).store

variable {L : Heap X C} {m : ℕ} {marks : List ℕ}

theorem atRetry_length : atRetry L L.log.length = L.store :=
  congrArg (·.store) (Logged.rollback_length restore L)

theorem atRetry_rollback {m' : ℕ} (le : m ≤ m') :
    atRetry (L.rollback restore m') m = atRetry L m :=
  congrArg (·.store) (Logged.rollback_rollback restore L le)

/-- A write with a record is undone. -/
theorem atRetry_write (le : m ≤ L.log.length) : atRetry (L.write w s) m = atRetry L m := by
  have undone := Logged.rollback_rollback restore (L.write w s) le
  rw [Logged.rollback_restores restore (L.write_undoes w s)] at undone
  exact congrArg (·.store) undone.symm

/-- A write without a record is lost if a record of the variable stands above the mark. -/
theorem atRetry_replace_of_recorded (recorded : ∃ record ∈ L.log.drop m, record.1 = w) :
    atRetry (replace L w s) m = atRetry L m := by
  funext v
  refine Logged.rollback_congr_at (L := replace L w s) (L' := L) restore_keyed rfl m ?_
  by_cases same : v = w
  · subst same; exact .inr recorded
  · exact .inl (Function.update_of_ne same _ _)

/-- Otherwise it lasts. -/
theorem atRetry_replace_of_unrecorded (unrecorded : ∀ record ∈ L.log.drop m, record.1 ≠ w) :
    atRetry (replace L w s) m = Function.update (atRetry L m) w s := by
  funext v
  by_cases same : v = w
  · subst same
    rw [Function.update_self]
    exact (Logged.rollback_of_unlogged restore_keyed.toLocalUndo (replace L v s) m
      unrecorded).trans (Function.update_self ..)
  · rw [Function.update_of_ne same]
    exact Logged.rollback_congr_at (L := replace L w s) (L' := L) restore_keyed rfl m
      (.inl (Function.update_of_ne same _ _))

/-- What an alternative finds is there now, or it stands in a record. -/
theorem atRetry_origin (found : atRetry L m v = some c) :
    L.store v = some c ∨ ∃ record ∈ L.log.drop m, record.1 = v ∧ record.2 = some c := by
  have found : (L.log.drop m).foldr restore L.store v = some c := found
  generalize L.log.drop m = log at found ⊢
  induction log with
  | nil => exact .inl found
  | cons record log ih =>
    have found : Function.update (log.foldr restore L.store) record.1 record.2 v = some c := found
    by_cases same : v = record.1
    · subst same
      rw [Function.update_self] at found
      exact .inr ⟨record, .head _, rfl, found⟩
    · rw [Function.update_of_ne same] at found
      exact (ih found).imp_right fun ⟨r, mem, rest⟩ => ⟨r, .tail _ mem, rest⟩

/-- **If every record above the marks is of a variable that was free, then no alternative finds
another content than the present one.** -/
theorem present_of_free_records
    (free : ∀ m ∈ marks, ∀ record ∈ L.log.drop m, record.2 = none) :
    ¬ ∃ m ∈ marks, ∃ v c, atRetry L m v = some c ∧ L.store v ≠ some c := by
  rintro ⟨m, mem, v, c, found, other⟩
  rcases atRetry_origin found with now | ⟨record, above, _, old⟩
  · exact other now
  · cases (free m mem record above).symm.trans old

/-! ## Which writes need a mark -/

/-- **In the store, and in the store that each open alternative finds at its retry, every cycle passes
a marked content.** The alternatives are given by their marks in the log, newest first. -/
structure Marking.Safe (M : Marking X C) (L : Heap X C) (marks : List ℕ) : Prop where
  order : (L.log.length :: marks).Pairwise fun a b => b ≤ a
  now : M.CyclesMarked L.store
  later : ∀ m ∈ marks, M.CyclesMarked (atRetry L m)

theorem Marking.Safe.empty : M.Safe ⟨fun _ => none, []⟩ [] :=
  ⟨List.pairwise_singleton .., .empty, nofun⟩

/-- **A write that a retry undoes** needs a mark exactly when its value leads back. -/
theorem Marking.Safe.write_iff (safe : M.Safe L marks) :
    M.Safe (L.write w s) marks ↔ ∀ c, s = some c → M.LeadsBack L.store w c → M.marked c := by
  refine ⟨fun after => (cyclesMarked_update_iff safe.now).1 after.now, fun rule => ?_⟩
  obtain ⟨first, rest⟩ := List.pairwise_cons.1 safe.order
  refine ⟨List.pairwise_cons.2 ⟨fun m mem => (first m mem).trans ?_, rest⟩,
    (cyclesMarked_update_iff safe.now).2 rule, fun m mem => ?_⟩
  · show L.log.length ≤ (L.log ++ [_]).length
    rw [List.length_append]
    exact Nat.le_add_right ..
  · rw [atRetry_write (first m mem)]
    exact safe.later m mem

/-- **A write for good** needs a mark exactly when its value leads back in the store, or in what an
alternative finds that will find the new content too. -/
theorem Marking.Safe.replace_iff (safe : M.Safe L marks) :
    M.Safe (replace L w s) marks ↔ ∀ c, s = some c →
      (M.LeadsBack L.store w c ∨ ∃ m ∈ marks, (∀ record ∈ L.log.drop m, record.1 ≠ w) ∧
        M.LeadsBack (atRetry L m) w c) → M.marked c := by
  constructor
  · rintro after c eq (back | ⟨m, mem, unrecorded, back⟩)
    · exact (cyclesMarked_update_iff safe.now).1 after.now c eq back
    · have later := after.later m mem
      rw [atRetry_replace_of_unrecorded unrecorded] at later
      exact (cyclesMarked_update_iff (safe.later m mem)).1 later c eq back
  · intro rule
    refine ⟨safe.order, (cyclesMarked_update_iff safe.now).2 fun c eq back => rule c eq (.inl back),
      fun m mem => ?_⟩
    by_cases recorded : ∃ record ∈ L.log.drop m, record.1 = w
    · rw [atRetry_replace_of_recorded recorded]
      exact safe.later m mem
    · have unrecorded : ∀ record ∈ L.log.drop m, record.1 ≠ w := fun record above eq =>
        recorded ⟨record, above, eq⟩
      rw [atRetry_replace_of_unrecorded unrecorded]
      exact (cyclesMarked_update_iff (safe.later m mem)).2 fun c eq back =>
        rule c eq (.inr ⟨m, mem, unrecorded, back⟩)

/-- **One operation, with the marks that it needs.** The state is a store with its log, and the marks
of the open alternatives, newest first. -/
inductive Marking.Step (M : Marking X C) : Heap X C × List ℕ → Heap X C × List ℕ → Prop
  /-- A write that a retry undoes. It is marked when its value leads back to the variable. -/
  | write {L : Heap X C} {marks : List ℕ} (w : X) (s : Option C) :
      (∀ c, s = some c → M.LeadsBack L.store w c → M.marked c) →
      Step M (L, marks) (L.write w s, marks)
  /-- A write for good. It is marked then too, and also when some alternative finds a content that is
  not the present one. -/
  | lasting {L : Heap X C} {marks : List ℕ} (w : X) (s : Option C) :
      (∀ c, s = some c → M.LeadsBack L.store w c → M.marked c) →
      (∀ c, s = some c → (∃ m ∈ marks, ∃ v c₀, atRetry L m v = some c₀ ∧ L.store v ≠ some c₀) →
        M.marked c) →
      Step M (L, marks) (replace L w s, marks)
  /-- A new variable. Nothing mentions it yet, in the store or in the log, nor does its content. -/
  | new {L : Heap X C} {marks : List ℕ} (w : X) (s : Option C) :
      (∀ v c, L.store v = some c → ¬ M.mentions c w) →
      (∀ record ∈ L.log, ∀ c, record.2 = some c → ¬ M.mentions c w) →
      (∀ c, s = some c → ¬ M.mentions c w) → Step M (L, marks) (replace L w s, marks)
  | save {L : Heap X C} {marks : List ℕ} : Step M (L, marks) (L, L.log.length :: marks)
  | retry {L : Heap X C} {m : ℕ} {marks : List ℕ} :
      Step M (L, m :: marks) (L.rollback restore m, marks)
  | cut {L : Heap X C} {marks : List ℕ} (n : ℕ) : Step M (L, marks) (L, marks.drop n)

/-- **These marks are enough**: every cycle passes a marked content, in the store and in what each
open alternative finds at its retry. -/
theorem Marking.Step.safe {p q : Heap X C × List ℕ} (step : M.Step p q) (safe : M.Safe p.1 p.2) :
    M.Safe q.1 q.2 := by
  obtain ⟨first, rest⟩ := List.pairwise_cons.1 safe.order
  cases step with
  | write w s rule => exact safe.write_iff.2 rule
  | @lasting L marks w s rule rule' =>
    refine safe.replace_iff.2 fun c eq back => ?_
    rcases back with back | ⟨m, mem, _, back⟩
    · exact rule c eq back
    · by_cases other : ∃ m ∈ marks, ∃ v c₀, atRetry L m v = some c₀ ∧ L.store v ≠ some c₀
      · exact rule' c eq other
      · exact rule c eq (back.mono fun _ _ => Marking.Blind.of_less fun v c₀ found =>
          not_not.1 fun ne => other ⟨m, mem, v, c₀, found, ne⟩)
  | @new L marks w s none logged own =>
    refine safe.replace_iff.2 fun c eq back => ?_
    rcases back with back | ⟨m, _, _, back⟩
    · exact (not_leadsBack (own c eq) none back).elim
    · refine (not_leadsBack (own c eq) (fun v c' found => ?_) back).elim
      rcases atRetry_origin found with now | ⟨record, above, _, old⟩
      · exact none v c' now
      · exact logged record (List.mem_of_mem_drop above) c' old
  | @save L marks =>
    have now : M.CyclesMarked (atRetry L L.log.length) := by
      rw [atRetry_length]
      exact safe.now
    exact ⟨List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨Nat.le_refl _, first⟩, safe.order⟩,
      safe.now, List.forall_mem_cons.2 ⟨now, safe.later⟩⟩
  | @retry L m marks =>
    obtain ⟨older, _⟩ := List.pairwise_cons.1 rest
    have length : (L.rollback restore m).log.length = m :=
      List.length_take.trans (Nat.min_eq_left (first m (.head _)))
    refine ⟨length.symm ▸ rest, safe.later m (.head _), fun m' mem => ?_⟩
    show M.CyclesMarked (atRetry (L.rollback restore m) m')
    rw [atRetry_rollback (older m' mem)]
    exact safe.later m' (.tail _ mem)
  | cut n =>
    exact ⟨List.pairwise_cons.2 ⟨fun m mem => first m (List.mem_of_mem_drop mem), rest.drop⟩,
      safe.now, fun m mem => safe.later m (List.mem_of_mem_drop mem)⟩

/-- So they are enough all through a run. -/
theorem Marking.Safe.run {p q : Heap X C × List ℕ} (safe : M.Safe p.1 p.2)
    (run : ReflTransGen M.Step p q) : M.Safe q.1 q.2 := by
  induction run with
  | refl => exact safe
  | tail _ step ih => exact step.safe ih

end Log

/-! ## Walks end -/

/-- **One step of a walk.** The walk has met the marked contents of the variables in `met`, and it
stands at `v`. If the content of `v` has no mark, it goes on to a variable that is mentioned there. If
the content has a mark, it notes `v` and goes on, but only when it meets `v` for the first time. When
it comes to a variable it may have met more in the meantime. So this is also a step of a walk that
visits all variables of a content one after the other, with one set for all. -/
inductive Marking.Walk (M : Marking X C) (σ : X → Option C) : Finset X × X → Finset X × X → Prop
  | blind {met met' : Finset X} {v w : X} : M.Blind σ v w → met ⊆ met' → Walk M σ (met, v) (met', w)
  | marked {met met' : Finset X} {v w : X} {c : C} : σ v = some c → M.marked c → v ∉ met →
      M.mentions c w → met ⊆ met' → v ∈ met' → Walk M σ (met, v) (met', w)

section Walk

variable {holding marks : Finset X}

open Classical in
/-- What is left of a walk: the marked contents that it has not met, and of the variables that hold
something those that it can come to blindly. -/
noncomputable def left (M : Marking X C) (σ : X → Option C) (holding marks : Finset X)
    (p : Finset X × X) : ℕ :=
  (marks \ p.1).card * (holding.card + 1) +
    (holding.filter fun u => ReflTransGen (M.Blind σ) p.2 u).card

theorem Marking.Walk.left_lt (cycles : M.CyclesMarked σ)
    (holds : ∀ v c, σ v = some c → v ∈ holding) (marked : ∀ v c, σ v = some c → M.marked c → v ∈ marks)
    {p q : Finset X × X} (step : M.Walk σ p q) :
    left M σ holding marks q < left M σ holding marks p := by
  classical
  have most (v : X) : (holding.filter fun u => ReflTransGen (M.Blind σ) v u).card ≤ holding.card :=
    Finset.card_filter_le ..
  cases step with
  | @blind met met' v w edge sub =>
    refine Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) sub))) (Finset.card_lt_card ?_)
    have ⟨c, found, _⟩ := edge
    refine (Finset.ssubset_iff_of_subset fun u mem => ?_).2 ⟨v, ?_, fun mem => ?_⟩
    · obtain ⟨mem, path⟩ := Finset.mem_filter.1 mem
      exact Finset.mem_filter.2 ⟨mem, .head edge path⟩
    · exact Finset.mem_filter.2 ⟨holds v c found, .refl⟩
    · exact cycles v (.head' edge (Finset.mem_filter.1 mem).2)
  | @marked met met' v w c found mark first _ sub noted =>
    have fewer : (marks \ met').card < (marks \ met).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) sub)).2 ⟨v, ?_, fun mem => ?_⟩)
      · exact Finset.mem_sdiff.2 ⟨marked v c found mark, first⟩
      · exact (Finset.mem_sdiff.1 mem).2 noted
    have product := Nat.mul_le_mul_right (holding.card + 1) fewer
    have here := most w
    simp only [left, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at product ⊢
    omega

/-- A walk goes round a cycle without marks for ever. -/
theorem Marking.CyclesMarked.of_ends (ends : WellFounded fun q p => M.Walk σ p q) :
    M.CyclesMarked σ := fun v cycle =>
  have round : TransGen (M.Walk σ) (∅, v) (∅, v) :=
    TransGen.lift (fun v => ((∅ : Finset X), v))
      (fun _ _ edge => .blind edge (Finset.Subset.refl _)) v v cycle
  ends.transGen.irrefl.irrefl _ (Relation.transGen_swap.2 round)

/-- **Over a finite store the walks end exactly when every cycle passes a marked content.** -/
theorem walk_ends_iff (finite : {v | σ v ≠ none}.Finite) :
    WellFounded (fun q p => M.Walk σ p q) ↔ M.CyclesMarked σ := by
  refine ⟨.of_ends, fun cycles => Subrelation.wf (fun {q p} step => ?_)
    (measure (left M σ finite.toFinset finite.toFinset)).wf⟩
  have holds : ∀ v c, σ v = some c → v ∈ finite.toFinset := fun v c found =>
    finite.mem_toFinset.2 fun none => nomatch found.symm.trans none
  exact step.left_lt cycles holds fun v c found _ => holds v c found

/-- **A bound on the walks.** With `n` variables that hold something, `k` of them with a mark, a walk
meets fewer than `(k + 1) * (n + 1)` variables, or as many. -/
theorem walk_length_le (cycles : M.CyclesMarked σ) (holds : ∀ v c, σ v = some c → v ∈ holding)
    (marked : ∀ v c, σ v = some c → M.marked c → v ∈ marks) :
    ∀ (p : Finset X × X) (walk : List (Finset X × X)), (p :: walk).IsChain (M.Walk σ) →
      walk.length + 1 ≤ (marks.card + 1) * (holding.card + 1) := by
  classical
  have descends : ∀ (p : Finset X × X) (walk : List (Finset X × X)),
      (p :: walk).IsChain (M.Walk σ) → walk.length ≤ left M σ holding marks p := by
    intro p walk
    induction walk generalizing p with
    | nil => exact fun _ => Nat.zero_le _
    | cons q walk ih =>
      intro chain
      obtain ⟨step, rest⟩ := List.isChain_cons_cons.1 chain
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih q rest) (step.left_lt cycles holds marked))
  intro p walk chain
  refine (Nat.succ_le_succ (descends p walk chain)).trans ?_
  have few := Nat.mul_le_mul_right (holding.card + 1)
    (Finset.card_le_card (Finset.sdiff_subset (s := marks) (t := p.1)))
  have most : (holding.filter fun u => ReflTransGen (M.Blind σ) p.2 u).card ≤ holding.card :=
    Finset.card_filter_le ..
  simp only [left, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at few ⊢
  omega

variable [DecidableEq X] {L : Heap X C}

/-- What an alternative finds is finite if the store is. -/
theorem finite_atRetry (finite : {v | L.store v ≠ none}.Finite) (m : ℕ) :
    {v | atRetry L m v ≠ none}.Finite := by
  refine (finite.union (L.log.map Sigma.fst).toFinset.finite_toSet).subset fun v holds => ?_
  by_contra outside
  have ⟨free, unrecorded⟩ := not_or.1 outside
  refine holds ((Logged.rollback_of_unlogged restore_keyed.toLocalUndo L m
    fun record above eq => unrecorded ?_).trans (not_not.1 free))
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨record, List.mem_of_mem_drop above, eq⟩)

/-- **So with these marks every walk ends**, now and after each retry. -/
theorem Marking.Safe.walks_end {marks : List ℕ} (safe : M.Safe L marks)
    (finite : {v | L.store v ≠ none}.Finite) :
    WellFounded (fun q p => M.Walk L.store p q) ∧
      ∀ m ∈ marks, WellFounded fun q p => M.Walk (atRetry L m) p q :=
  ⟨(walk_ends_iff finite).2 safe.now,
    fun m mem => (walk_ends_iff (finite_atRetry finite m)).2 (safe.later m mem)⟩

end Walk

end Mettapedia.Machines.MarkedCycles
