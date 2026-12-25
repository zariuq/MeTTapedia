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
(`walks_end_iff`). In other words, the variables with a marked content are a *feedback vertex set* of
the graph. How deep a walk can go is known as well (`walk_length_le`), but not how much work it is: it
takes what several variables share once for each of them.

The edges come and go. A write that a retry undoes leaves a record in the log, a write for good
leaves none, and a retry brings old contents back. So there is one graph for the computation, and one
for each open alternative, which finds older contents at its retry. All of these are *readers* of the
store (`Readers`). A reader knows some of the variables, and it finds a content in them. This module
says which writes need a mark so that the marks are enough for every reader
(`Marking.Written.safe`):

* A write is marked when its value leads back to the variable through contents without a mark.
* A write for good is marked also when some reader finds, in another variable that it knows, a content
  that is not the present one. The mark belongs to the content. A variable that the reader finds free
  does not count, and a value without a variable needs no mark.

The exact condition is that of the first rule, for each reader that finds the new content
(`Marking.Written.safe_iff`). The rule above asks for less work and for more marks.

**What a reader finds depends on the retry**, and so does the second part of the rule. The contents
that count are those that *this* retry brings back.

* In a plain log a retry undoes every record from the mark on. `Marking.Step.safe` is the rule for this
  retry alone. As long as every record is of a variable that was free, no alternative finds another
  content (`present_of_free_records`).
* A retry may leave some of the records alone, those of changes that were made to variables which the
  alternative did not know. It then finds other contents than a plain log would give it, and the rule
  for the plain log is not enough. The rule for a machine that decides at the retry which records it
  takes back is in the module `AssignableArguments.MarksOnCycles` (`Late.MarkedRun.safe`).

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

/-- What is known leads only to what is known. -/
def Marking.Closed (known : X → Prop) : Prop := ∀ v w, known v → M.Edge σ v w → known w

/-- **Every cycle through a variable that is known passes a marked content** (`cyclesMarked_iff`): no
such cycle has blind edges only. -/
def Marking.CyclesMarked (known : X → Prop := fun _ => True) : Prop :=
  ∀ v, known v → ¬ TransGen (M.Blind σ) v v

/-- **The content `c` leads back to `w`** through contents without a mark. -/
def Marking.LeadsBack (w : X) (c : C) : Prop := ∃ u, M.mentions c u ∧ ReflTransGen (M.Blind σ) u w

end Graph

variable {M : Marking X C} {σ σ' : X → Option C} {known : X → Prop} {v w : X} {c : C}

theorem Marking.Blind.edge : M.Blind σ v w → M.Edge σ v w := fun ⟨c, found, _, mentions⟩ =>
  ⟨c, found, mentions⟩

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
  induction path using TransGen.head_induction_on with
  | single first =>
    exact ⟨[], List.isChain_cons_cons.2 ⟨first.edge, .singleton _⟩,
      List.forall_mem_singleton.2 (here first)⟩
  | head first _ ih =>
    obtain ⟨l, chain, free⟩ := ih
    exact ⟨_ :: l, List.isChain_cons_cons.2 ⟨first.edge, chain⟩,
      List.forall_mem_cons.2 ⟨here first, free⟩⟩

/-- **The variables with a marked content meet every cycle.** -/
theorem cyclesMarked_iff : M.CyclesMarked σ known ↔ ∀ (v : X) (l : List X), known v →
    (v :: (l ++ [v])).IsChain (M.Edge σ) → ∃ u ∈ v :: l, ∃ c, σ u = some c ∧ M.marked c := by
  constructor
  · intro cycles v l here cycle
    by_contra none
    exact cycles v here (blind_of_chain cycle fun u mem c found mark => none ⟨u, mem, c, found, mark⟩)
  · intro marks v here cycle
    obtain ⟨l, chain, free⟩ := chain_of_blind cycle
    obtain ⟨u, mem, c, found, mark⟩ := marks v l here chain
    exact free u mem c found mark

/-- **Content by content**: each one that leads back to its own variable has a mark. -/
theorem cyclesMarked_iff_leadsBack : M.CyclesMarked σ known ↔
    ∀ v, known v → ∀ c, σ v = some c → M.LeadsBack σ v c → M.marked c := by
  refine ⟨fun cycles v here c found ⟨u, mentions, path⟩ => by_contra fun free =>
    cycles v here (.head' ⟨c, found, free, mentions⟩ path), fun rule v here cycle => ?_⟩
  obtain ⟨u, ⟨c, found, free, mentions⟩, path⟩ := TransGen.head'_iff.1 cycle
  exact free (rule v here c found ⟨u, mentions, path⟩)

/-- A content that leads back in one store leads back in the other, if this one has all contents that
the way can pass. What `w` itself holds does not matter: the way ends there. -/
theorem Marking.LeadsBack.mono (back : M.LeadsBack σ w c) (start : ∀ u, M.mentions c u → known u)
    (same : ∀ v, known v → v ≠ w → ∀ c', σ v = some c' →
      σ' v = some c' ∧ ∀ u, M.mentions c' u → known u) : M.LeadsBack σ' w c := by
  obtain ⟨u, mentions, path⟩ := back
  refine ⟨u, mentions, ?_⟩
  have here := start u mentions
  clear mentions
  induction path using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b edge _ ih =>
    by_cases at_w : a = w
    · exact at_w ▸ .refl
    · obtain ⟨c', found, free, mentions⟩ := edge
      obtain ⟨found', onward⟩ := same a here at_w c' found
      exact .head ⟨c', found', free, mentions⟩ (ih (onward b mentions))

/-- Nothing leads back to a variable that lies outside of a set, if the content mentions only what is
in the set, and no content without a mark leads out of it. -/
theorem not_leadsBack (start : ∀ u, M.mentions c u → known u)
    (closed : ∀ v w, known v → M.Blind σ v w → known w) (out : ¬ known w) :
    ¬ M.LeadsBack σ w c := by
  rintro ⟨u, mentions, path⟩
  suffices known w from out this
  clear out
  induction path with
  | refl => exact start u mentions
  | tail _ edge ih => exact closed _ _ ih edge

/-- So nothing leads back to a variable that no content mentions. -/
theorem not_leadsBack_of_unmentioned (own : ¬ M.mentions c w)
    (none : ∀ v c', σ v = some c' → ¬ M.mentions c' w) : ¬ M.LeadsBack σ w c :=
  not_leadsBack (known := (· ≠ w)) (fun _ mentions same => own (same ▸ mentions))
    (fun v _ _ ⟨c', found, _, mentions⟩ same => none v c' found (same ▸ mentions)) (· rfl)

/-- **The marks stay enough** in another store `σ'` and for other variables, if each of these had its
content before and was known then, or its content has a mark when it leads back. -/
theorem Marking.CyclesMarked.change {before : X → Prop} (cycles : M.CyclesMarked σ before)
    (closed : M.Closed σ' known) (same : ∀ v, known v → before v ∧ σ' v = σ v ∨
      ∀ c, σ' v = some c → M.LeadsBack σ' v c → M.marked c) : M.CyclesMarked σ' known := by
  intro v here cycle
  have leads {u : X} (path : ReflTransGen (M.Blind σ') v u) : known u := by
    induction path with
    | refl => exact here
    | tail _ edge ih => exact closed _ _ ih edge.edge
  -- Each content on the cycle leads back, and none has a mark. So all of them were there before.
  have old {u : X} (there : ReflTransGen (M.Blind σ') v u) (back : TransGen (M.Blind σ') u v) :
      before u ∧ σ' u = σ u := by
    refine (same u (leads there)).resolve_right fun rule => ?_
    obtain ⟨w, ⟨c, found, free, mentions⟩, path⟩ := TransGen.head'_iff.1 (back.trans_left there)
    exact free (rule c found ⟨w, mentions, path⟩)
  have edge {u w : X} (eq : σ' u = σ u) : M.Blind σ' u w → M.Blind σ u w := fun ⟨c, found, rest⟩ =>
    ⟨c, eq.symm.trans found, rest⟩
  suffices ∀ u, TransGen (M.Blind σ') u v → ReflTransGen (M.Blind σ') v u → TransGen (M.Blind σ) u v
    from cycles v (old .refl cycle).1 (this v cycle .refl)
  intro u back
  induction back using TransGen.head_induction_on with
  | single last => exact fun there => .single (edge (old there (.single last)).2 last)
  | head first rest ih =>
    exact fun there => .head (edge (old there (.head first rest)).2 first) (ih (there.tail first))

/-- **The marks stay enough when the contents are moved.** Each known variable goes to a place of its
own. What stands there has a mark if the content that went there had one, and it mentions only places
of what this mentioned. -/
theorem Marking.CyclesMarked.move {Y : Type*} {D : Type*} {N : Marking Y D} {τ : Y → Option D}
    {place : X → Y} (cycles : M.CyclesMarked σ known) (closed : M.Closed σ known)
    (apart : ∀ v w, known v → known w → place v = place w → v = w)
    (moved : ∀ v, known v → ∀ d, τ (place v) = some d → ∃ c, σ v = some c ∧
      (M.marked c → N.marked d) ∧ ∀ p, N.mentions d p → ∃ w, M.mentions c w ∧ place w = p) :
    N.CyclesMarked τ fun p => ∃ v, known v ∧ place v = p := by
  rintro _ ⟨v, here, rfl⟩ cycle
  have edge {v : X} {p : Y} (here : known v) : N.Blind τ (place v) p →
      ∃ w, known w ∧ place w = p ∧ M.Blind σ v w := fun ⟨d, found, free, mentions⟩ =>
    have ⟨c, old, mark, places⟩ := moved v here d found
    have ⟨w, mentions, eq⟩ := places p mentions
    ⟨w, closed v w here ⟨c, old, mentions⟩, eq, c, old, fun marked => free (mark marked), mentions⟩
  have along {q : Y} (path : TransGen (N.Blind τ) (place v) q) :
      ∃ w, known w ∧ place w = q ∧ TransGen (M.Blind σ) v w := by
    induction path with
    | single first =>
      obtain ⟨w, there, eq, step⟩ := edge here first
      exact ⟨w, there, eq, .single step⟩
    | tail _ last ih =>
      obtain ⟨u, at_u, rfl, path⟩ := ih
      obtain ⟨w, there, eq, step⟩ := edge at_u last
      exact ⟨w, there, eq, .tail path step⟩
  obtain ⟨w, there, eq, path⟩ := along cycle
  exact cycles v here (apart w v there here eq ▸ path)

/-! ## Several readers of one store -/

/-- **The readers**, by their numbers: the computation has the number 0, and then come the open
alternatives, newest first, up to the number `last`. The reader number `j` knows the variables of
`knows j`, and in them it finds `finds j`. -/
structure Readers (X : Type u) (C : Type v) where
  last : ℕ
  knows : ℕ → X → Prop
  finds : ℕ → X → Option C

/-- The reader number `j` or a newer one knows `v`. -/
def Readers.Known (R : Readers X C) (j : ℕ) (v : X) : Prop := ∃ i ≤ j, R.knows i v

/-- **Every reader finds enough marks** in the variables that it knows. -/
def Marking.Safe (M : Marking X C) (R : Readers X C) : Prop :=
  ∀ j ≤ R.last, M.CyclesMarked (R.finds j) (R.knows j)

/-- **The readers stand in a row.** Each knows all that it finds. When a newer reader knows a variable
and the next older one does not, then this one finds in it what the reader before it finds. -/
structure Marking.Row (M : Marking X C) (R : Readers X C) : Prop where
  closed : ∀ j ≤ R.last, M.Closed (R.finds j) (R.knows j)
  passes : ∀ j < R.last, ∀ v, R.Known j v →
    R.knows (j + 1) v ∨ R.finds (j + 1) v = R.finds j v

section Row

variable {R R' : Readers X C} {j : ℕ}

theorem Readers.Known.succ : R.Known (j + 1) v → R.knows (j + 1) v ∨ R.Known j v := by
  rintro ⟨i, le, h⟩
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact .inr ⟨i, Nat.le_of_lt_succ lt, h⟩
  · exact .inl h

/-- **What a reader finds in a variable that some newer one knows** is what one of the two or one in
between finds there and knows. -/
theorem Marking.Row.home (row : M.Row R) (inside : j ≤ R.last) (known : R.Known j v) :
    ∃ k ≤ j, R.knows k v ∧ R.finds j v = R.finds k v := by
  induction j with
  | zero =>
    obtain ⟨i, le, h⟩ := known
    exact ⟨0, Nat.le_refl 0, Nat.le_zero.1 le ▸ h, rfl⟩
  | succ j ih =>
    by_cases here : R.knows (j + 1) v
    · exact ⟨j + 1, Nat.le_refl _, here, rfl⟩
    · have known := known.succ.resolve_left here
      obtain ⟨k, le, h, same⟩ := ih (Nat.le_of_succ_le inside) known
      exact ⟨k, Nat.le_succ_of_le le, h, ((row.passes j inside v known).resolve_left here).trans same⟩

/-- So what the readers up to a number know is closed for the last of them. -/
theorem Marking.Row.known_closed (row : M.Row R) (inside : j ≤ R.last) :
    M.Closed (R.finds j) (R.Known j) := fun v w known ⟨c, found, mentions⟩ =>
  have ⟨k, le, h, same⟩ := row.home inside known
  ⟨k, le, row.closed k (le.trans inside) v w h ⟨c, same ▸ found, mentions⟩⟩

/-- **And it finds enough marks in all of it.** So a reader may be handed what a newer one knows. -/
theorem Marking.Safe.of_known (safe : M.Safe R) (row : M.Row R) :
    ∀ j ≤ R.last, M.CyclesMarked (R.finds j) (R.Known j) := by
  intro j
  induction j with
  | zero => exact fun le v ⟨i, zero, h⟩ => safe 0 le v (Nat.le_zero.1 zero ▸ h)
  | succ j ih =>
    refine fun le => (ih (Nat.le_of_succ_le le)).change (row.known_closed le) fun v known => ?_
    by_cases here : R.knows (j + 1) v
    · exact .inr (cyclesMarked_iff_leadsBack.1 (safe _ le) v here)
    · have known := known.succ.resolve_left here
      exact .inl ⟨known, (row.passes j le v known).resolve_left here⟩

/-- **The marks stay enough when each reader finds what a reader found before**, in variables that
were known up to this one. Where it finds something else, that has a mark when it leads back. -/
theorem Marking.Safe.change (safe : M.Safe R) (row : M.Row R)
    (closed : ∀ j ≤ R'.last, M.Closed (R'.finds j) (R'.knows j))
    (same : ∀ j ≤ R'.last, ∃ i ≤ R.last, ∀ v, R'.knows j v →
      R.Known i v ∧ R'.finds j v = R.finds i v ∨
        ∀ c, R'.finds j v = some c → M.LeadsBack (R'.finds j) v c → M.marked c) : M.Safe R' :=
  fun j le => have ⟨i, inside, same⟩ := same j le
  (safe.of_known row i inside).change (closed j le) same

/-! ## Which writes need a mark -/

/-- **When a write of `c` to `w` needs a mark**: when `c` leads back to `w` in what the computation
finds. A write for good (`lasting`) of a content that mentions a variable needs one also when some
reader finds, in another variable that it knows, a content that is not the present one. -/
def Marking.Needs (M : Marking X C) (R : Readers X C) (w : X) (lasting : Prop) (c : C) : Prop :=
  M.LeadsBack (R.finds 0) w c ∨ lasting ∧ (∃ v, M.mentions c v) ∧
    ∃ j ≤ R.last, ∃ v, R.knows j v ∧ v ≠ w ∧ ∃ c', R.finds j v = some c' ∧ R.finds 0 v ≠ some c'

/-- **`R'` are the readers after `s` was written to `w`.** Each finds what it found before, but for
the computation, and after a write for good (`lasting`) also for some of the others: these find `s` in
`w`. -/
structure Marking.Written (M : Marking X C) (R R' : Readers X C) (w : X) (s : Option C)
    (lasting : Prop) : Prop where
  last : R'.last ≤ R.last
  closed : ∀ j ≤ R'.last, M.Closed (R'.finds j) (R'.knows j)
  known : ∀ j ≤ R'.last, ∀ v, R'.knows j v → R.Known j v
  finds : ∀ j ≤ R'.last, ∀ v, R'.knows j v →
    R'.finds j v = R.finds j v ∨ v = w ∧ R'.finds j v = s ∧ (j = 0 ∨ lasting)

variable {s : Option C} {lasting : Prop}

/-- **The exact rule.** The marks stay enough exactly when what is written has a mark or does not lead
back, for each reader that finds it. -/
theorem Marking.Written.safe_iff (written : M.Written R R' w s lasting) (row : M.Row R)
    (safe : M.Safe R) : M.Safe R' ↔ ∀ j ≤ R'.last, R'.knows j w → R'.finds j w = s →
      ∀ c, s = some c → M.LeadsBack (R.finds j) w c → M.marked c := by
  have other {j v} (le : j ≤ R'.last) (here : R'.knows j v) (ne : v ≠ w) :
      R'.finds j v = R.finds j v :=
    (written.finds j le v here).resolve_right fun h => ne h.1
  constructor
  · intro safe' j le here found c eq back
    have found := found.trans eq
    exact cyclesMarked_iff_leadsBack.1 (safe' j le) w here c found (back.mono
      (fun u mentions => written.closed j le w u here ⟨c, found, mentions⟩)
      fun v at_v ne c' found' => ⟨(other le at_v ne).trans found', fun u mentions =>
        written.closed j le v u at_v ⟨c', (other le at_v ne).trans found', mentions⟩⟩)
  · refine fun rule => safe.change row written.closed fun j le => ⟨j, le.trans written.last,
      fun v here => (written.finds j le v here).imp (⟨written.known j le v here, ·⟩) ?_⟩
    rintro ⟨rfl, eq, _⟩ c found back
    exact rule j le here eq c (eq.symm.trans found) (back.mono
      (fun u mentions => written.closed j le _ u here ⟨c, found, mentions⟩)
      fun v at_v ne c' found' => ⟨(other le at_v ne).symm.trans found', fun u mentions =>
        written.closed j le v u at_v ⟨c', found', mentions⟩⟩)

/-- **With these marks the marks stay enough**, for every reader. -/
theorem Marking.Written.safe (written : M.Written R R' w s lasting) (row : M.Row R) (safe : M.Safe R)
    (rule : ∀ c, s = some c → M.Needs R w lasting c → M.marked c) : M.Safe R' := by
  refine safe.change row written.closed fun j le => ⟨j, le.trans written.last, fun v here =>
    (written.finds j le v here).imp (⟨written.known j le v here, ·⟩) ?_⟩
  rintro ⟨rfl, eq, new⟩ c found back
  refine rule c (eq.symm.trans found) (or_iff_not_imp_right.2 fun other => ?_)
  have ⟨u, mentions, _⟩ := back
  -- Every content on the way is the present one.
  refine back.mono (fun u mentions => written.closed j le _ u here ⟨c, found, mentions⟩)
    fun v' at_v ne c' found' => ⟨?_, fun u mentions =>
      written.closed j le v' u at_v ⟨c', found', mentions⟩⟩
  have same := (written.finds j le v' at_v).resolve_right fun h => ne h.1
  obtain ⟨k, le', h, home⟩ := row.home (le.trans written.last) (written.known j le v' at_v)
  rcases new with rfl | lasting
  · exact same.symm.trans found'
  · by_contra another
    exact other ⟨lasting, ⟨u, mentions⟩, k, (le'.trans le).trans written.last, v', h, ne, c',
      (same.trans home).symm.trans found', another⟩

end Row

/-! ## A plain log -/

section Log

variable [DecidableEq X]

/-- A store of contents, with the records that undo its changes. -/
abbrev Heap (X : Type u) (C : Type v) := Keyed fun _ : X => Option C

/-- What the alternative finds at its retry that was saved when the log had `m` records, if the retry
undoes all later ones. -/
def atRetry (L : Heap X C) (m : ℕ) : X → Option C := (L.rollback restore m).store

variable {L : Heap X C} {m : ℕ} {marks : List ℕ} {s : Option C}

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

/-- A write without a record is lost if a record of the variable stands above the mark. Otherwise it
lasts. -/
theorem atRetry_replace (L : Heap X C) (w : X) (s : Option C) (m : ℕ) (v : X) :
    atRetry (replace L w s) m v = atRetry L m v ∨ v = w ∧ atRetry (replace L w s) m v = s := by
  by_cases same : v = w
  · subst same
    by_cases recorded : ∃ record ∈ L.log.drop m, record.1 = v
    · exact .inl (Logged.rollback_congr_at (L := replace L v s) (L' := L) restore_keyed rfl m
        (.inr recorded))
    · exact .inr ⟨rfl, (Logged.rollback_of_unlogged restore_keyed.toLocalUndo (replace L v s) m
        fun record above eq => recorded ⟨record, above, eq⟩).trans (Function.update_self ..)⟩
  · exact .inl (Logged.rollback_congr_at (L := replace L w s) (L' := L) restore_keyed rfl m
      (.inl (Function.update_of_ne same _ _)))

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

/-- **The readers of a plain log**: the computation, and the alternatives by their marks in the log,
newest first. Each knows every variable. -/
def Readers.ofLog (L : Heap X C) (marks : List ℕ) : Readers X C where
  last := marks.length
  knows _ _ := True
  finds
    | 0 => L.store
    | j + 1 => atRetry L (marks[j]?.getD 0)

/-- **In the store, and in what each open alternative finds at its retry, every cycle passes a marked
content.** The marks in the log are in order. -/
structure Marking.SafeLog (M : Marking X C) (L : Heap X C) (marks : List ℕ) : Prop where
  order : (L.log.length :: marks).Pairwise fun a b => b ≤ a
  safe : M.Safe (.ofLog L marks)

theorem Marking.Row.ofLog (M : Marking X C) (L : Heap X C) (marks : List ℕ) :
    M.Row (.ofLog L marks) :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => .inl trivial⟩

theorem Marking.SafeLog.empty : M.SafeLog ⟨fun _ => none, []⟩ [] :=
  ⟨List.pairwise_singleton .., fun _ zero _ _ cycle => by
    obtain ⟨_, ⟨_, found, _⟩, _⟩ := TransGen.head'_iff.1 (Nat.le_zero.1 zero ▸ cycle)
    cases found⟩

/-- **If every record above the marks is of a variable that was free, then no alternative finds
another content than the present one.** -/
theorem present_of_free_records
    (free : ∀ m ∈ marks, ∀ record ∈ L.log.drop m, record.2 = none) {j : ℕ} (inside : j ≤ marks.length)
    (found : (Readers.ofLog L marks).finds j v = some c) : L.store v = some c := by
  cases j with
  | zero => exact found
  | succ j =>
    refine (atRetry_origin found).resolve_right fun ⟨record, above, _, old⟩ => ?_
    rw [List.getElem?_eq_getElem inside] at above
    cases (free _ (List.getElem_mem inside) record above).symm.trans old

/-- **One operation, with the marks that it needs.** The state is a store with its log, and the marks
of the open alternatives, newest first. The retry undoes every record from the mark on. -/
inductive Marking.Step (M : Marking X C) : Heap X C × List ℕ → Heap X C × List ℕ → Prop
  /-- A write that a retry undoes. -/
  | write {L : Heap X C} {marks : List ℕ} (w : X) (s : Option C) :
      (∀ c, s = some c → M.Needs (.ofLog L marks) w False c → M.marked c) →
      Step M (L, marks) (L.write w s, marks)
  /-- A write for good. -/
  | lasting {L : Heap X C} {marks : List ℕ} (w : X) (s : Option C) :
      (∀ c, s = some c → M.Needs (.ofLog L marks) w True c → M.marked c) →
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

theorem Marking.Written.write (M : Marking X C) (w : X) (s : Option C)
    (inside : ∀ m ∈ marks, m ≤ L.log.length) :
    M.Written (.ofLog L marks) (.ofLog (L.write w s) marks) w s False where
  last := Nat.le_refl _
  closed _ _ _ _ _ _ := trivial
  known _ _ _ _ := ⟨0, Nat.zero_le _, trivial⟩
  finds
    | 0, _, v, _ => (eq_or_ne v w).symm.imp (Function.update_of_ne · _ _)
        fun same => ⟨same, same ▸ Function.update_self .., .inl rfl⟩
    | j + 1, (lt : j < marks.length), v, _ => .inl (congrFun (atRetry_write (by
        rw [List.getElem?_eq_getElem lt]
        exact inside _ (List.getElem_mem lt))) v)

theorem Marking.Written.replace (M : Marking X C) (L : Heap X C) (marks : List ℕ) (w : X)
    (s : Option C) : M.Written (.ofLog L marks) (.ofLog (replace L w s) marks) w s True where
  last := Nat.le_refl _
  closed _ _ _ _ _ _ := trivial
  known _ _ _ _ := ⟨0, Nat.zero_le _, trivial⟩
  finds
    | 0, _, v, _ => (eq_or_ne v w).symm.imp (Function.update_of_ne · _ _)
        fun same => ⟨same, same ▸ Function.update_self .., .inl rfl⟩
    | _ + 1, _, v, _ => (atRetry_replace L w s _ v).imp_right fun h => ⟨h.1, h.2, .inr trivial⟩

/-- **In a plain log these marks are enough**, for the computation and for each open alternative. -/
theorem Marking.Step.safe {p q : Heap X C × List ℕ} (step : M.Step p q) (safe : M.SafeLog p.1 p.2) :
    M.SafeLog q.1 q.2 := by
  obtain ⟨order, safe⟩ := safe
  obtain ⟨first, rest⟩ := List.pairwise_cons.1 order
  have row := Marking.Row.ofLog M p.1 p.2
  have old {L : Heap X C} {marks : List ℕ} {j : ℕ} {v : X} : (Readers.ofLog L marks).Known j v :=
    ⟨0, Nat.zero_le _, trivial⟩
  cases step with
  | @write L _ w s rule =>
    refine ⟨List.pairwise_cons.2 ⟨fun m mem => (first m mem).trans ?_, rest⟩,
      (Marking.Written.write M w s first).safe row safe rule⟩
    show L.log.length ≤ (L.log ++ [_]).length
    rw [List.length_append]
    exact Nat.le_add_right ..
  | lasting w s rule => exact ⟨order, (Marking.Written.replace M _ _ w s).safe row safe rule⟩
  | @new L marks w s none logged own =>
    refine ⟨order, (Marking.Written.replace M L marks w s).safe_iff row safe |>.2
      fun j _ _ _ c eq back => ?_⟩
    refine (not_leadsBack_of_unmentioned (own c eq) (fun v c' found => ?_) back).elim
    cases j with
    | zero => exact none v c' found
    | succ j =>
      rcases atRetry_origin found with now | ⟨record, above, _, old⟩
      · exact none v c' now
      · exact logged record (List.mem_of_mem_drop above) c' old
  | @save L marks =>
    refine ⟨List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨Nat.le_refl _, first⟩, order⟩,
      safe.change row (fun _ _ _ _ _ _ => trivial) fun j inside => ⟨j - 1, Nat.sub_le_of_le_add inside,
        fun v _ => .inl ⟨old, ?_⟩⟩⟩
    match j with
    | 0 | _ + 2 => rfl
    | 1 => exact congrFun atRetry_length v
  | @retry L m marks =>
    obtain ⟨older, _⟩ := List.pairwise_cons.1 rest
    have length : (L.rollback restore m).log.length = m :=
      List.length_take.trans (Nat.min_eq_left (first m (.head _)))
    refine ⟨length.symm ▸ rest, safe.change row (fun _ _ _ _ _ _ => trivial) fun j inside =>
      ⟨j + 1, Nat.succ_le_succ inside, fun v _ => .inl ⟨old, ?_⟩⟩⟩
    cases j with
    | zero => rfl
    | succ j =>
      have inside : j < marks.length := inside
      refine congrFun (atRetry_rollback ?_) v
      rw [List.getElem?_eq_getElem inside]
      exact older _ (List.getElem_mem inside)
  | @cut L marks n =>
    refine ⟨List.pairwise_cons.2 ⟨fun m mem => first m (List.mem_of_mem_drop mem), rest.drop⟩,
      safe.change row (fun _ _ _ _ _ _ => trivial) fun j inside => ?_⟩
    cases j with
    | zero => exact ⟨0, Nat.zero_le _, fun v _ => .inl ⟨old, rfl⟩⟩
    | succ j =>
      have inside : j < (marks.drop n).length := inside
      rw [List.length_drop] at inside
      refine ⟨n + j + 1, by show n + j < marks.length; omega, fun v _ => .inl ⟨old, ?_⟩⟩
      show atRetry L (((marks.drop n)[j]?).getD 0) v = atRetry L ((marks[n + j]?).getD 0) v
      rw [List.getElem?_drop]

/-- So they are enough all through a run. -/
theorem Marking.SafeLog.run {p q : Heap X C × List ℕ} (safe : M.SafeLog p.1 p.2)
    (run : ReflTransGen M.Step p q) : M.SafeLog q.1 q.2 := by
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

variable {unmarked marks : Finset X}

theorem Marking.Walk.edge {p q : Finset X × X} (step : M.Walk σ p q) : M.Edge σ p.2 q.2 := by
  cases step with
  | blind edge => exact edge.edge
  | marked found _ _ mentions => exact ⟨_, found, mentions⟩

open Classical in
/-- What is left of a walk: the marked contents that it has not met, and those without a mark that it
can come to blindly. -/
noncomputable def left (M : Marking X C) (σ : X → Option C) (unmarked marks : Finset X)
    (p : Finset X × X) : ℕ :=
  (marks \ p.1).card * (unmarked.card + 1) +
    (unmarked.filter fun u => ReflTransGen (M.Blind σ) p.2 u).card

theorem Marking.Walk.left_lt {p q : Finset X × X} (step : M.Walk σ p q)
    (cycles : ¬ TransGen (M.Blind σ) p.2 p.2)
    (free : ∀ c, σ p.2 = some c → ¬ M.marked c → p.2 ∈ unmarked)
    (marked : ∀ c, σ p.2 = some c → M.marked c → p.2 ∈ marks) :
    left M σ unmarked marks q < left M σ unmarked marks p := by
  classical
  have most (v : X) : (unmarked.filter fun u => ReflTransGen (M.Blind σ) v u).card ≤ unmarked.card :=
    Finset.card_filter_le ..
  cases step with
  | @blind met met' v w edge sub =>
    refine Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_card
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) sub))) (Finset.card_lt_card ?_)
    have ⟨c, found, bare, _⟩ := edge
    refine (Finset.ssubset_iff_of_subset fun u mem => ?_).2 ⟨v, ?_, fun mem => ?_⟩
    · obtain ⟨mem, path⟩ := Finset.mem_filter.1 mem
      exact Finset.mem_filter.2 ⟨mem, .head edge path⟩
    · exact Finset.mem_filter.2 ⟨free c found bare, .refl⟩
    · exact cycles (.head' edge (Finset.mem_filter.1 mem).2)
  | @marked met met' v w c found mark first _ sub noted =>
    have fewer : (marks \ met').card < (marks \ met).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) sub)).2 ⟨v, ?_, fun mem => ?_⟩)
      · exact Finset.mem_sdiff.2 ⟨marked c found mark, first⟩
      · exact (Finset.mem_sdiff.1 mem).2 noted
    have product := Nat.mul_le_mul_right (unmarked.card + 1) fewer
    have here := most w
    simp only [left, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at product ⊢
    omega

/-- **Round a cycle without a mark a walk goes for ever**, whatever it has met before. -/
theorem never_ends (cycle : TransGen (M.Blind σ) v v) (met : Finset X) :
    ¬ Acc (fun q p => M.Walk σ p q) (met, v) := fun ends => by
  have round : TransGen (M.Walk σ) (met, v) (met, v) :=
    TransGen.lift (fun v => (met, v)) (fun _ _ edge => .blind edge (Finset.Subset.refl _)) v v cycle
  have never {p : Finset X × X} (ends : Acc (TransGen fun q p => M.Walk σ p q) p) :
      ¬ TransGen (fun q p => M.Walk σ p q) p p := by
    induction ends with
    | intro p _ ih => exact fun round => ih p round round
  exact never ends.transGen (Relation.transGen_swap.2 round)

/-- **Over finitely many contents the walks end exactly when every cycle passes a marked content.**
The walks may start in any variable that is known, with any set of marked contents met before. -/
theorem walks_end_iff (closed : M.Closed σ known) (finite : {v | known v ∧ σ v ≠ none}.Finite) :
    (∀ met v, known v → Acc (fun q p => M.Walk σ p q) (met, v)) ↔ M.CyclesMarked σ known := by
  refine ⟨fun ends v here cycle => never_ends cycle ∅ (ends ∅ v here), fun cycles met v here => ?_⟩
  have holds : ∀ v, known v → ∀ c, σ v = some c → v ∈ finite.toFinset := fun v here c found =>
    finite.mem_toFinset.2 ⟨here, fun none => nomatch found.symm.trans none⟩
  suffices ∀ n (p : Finset X × X), known p.2 →
      left M σ finite.toFinset finite.toFinset p = n → Acc (fun q p => M.Walk σ p q) p from
    this _ (met, v) here rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro p here rfl
    exact .intro p fun q step => ih _ (step.left_lt (cycles p.2 here)
      (fun c found _ => holds p.2 here c found) fun c found _ => holds p.2 here c found) q
      (closed _ _ here step.edge) rfl

/-- **A bound on one walk.** If `k` variables hold something with a mark, and `n` hold something
without one, it meets at most `(k + 1) * (n + 1)` variables on its way: between two marks each of the
`n` at most once. It can meet as many (`Controls.longest_walk`). A walk that visits several variables
of a content one after the other has several such ways, and this says nothing of their number. -/
theorem walk_length_le (closed : M.Closed σ known) (cycles : M.CyclesMarked σ known)
    (free : ∀ v, known v → ∀ c, σ v = some c → ¬ M.marked c → v ∈ unmarked)
    (marked : ∀ v, known v → ∀ c, σ v = some c → M.marked c → v ∈ marks) (p : Finset X × X)
    (here : known p.2) (walk : List (Finset X × X)) (chain : (p :: walk).IsChain (M.Walk σ)) :
    walk.length + 1 ≤ (marks.card + 1) * (unmarked.card + 1) := by
  classical
  have descends : walk.length ≤ left M σ unmarked marks p := by
    induction walk generalizing p with
    | nil => exact Nat.zero_le _
    | cons q walk ih =>
      obtain ⟨step, rest⟩ := List.isChain_cons_cons.1 chain
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih q (closed _ _ here step.edge) rest)
        (step.left_lt (cycles p.2 here) (free p.2 here) (marked p.2 here)))
  refine (Nat.succ_le_succ descends).trans ?_
  have few := Nat.mul_le_mul_right (unmarked.card + 1)
    (Finset.card_le_card (Finset.sdiff_subset (s := marks) (t := p.1)))
  have most : (unmarked.filter fun u => ReflTransGen (M.Blind σ) p.2 u).card ≤ unmarked.card :=
    Finset.card_filter_le ..
  simp only [left, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at few ⊢
  omega

/-- **So with enough marks every walk ends, for each reader**, from any variable that it knows. -/
theorem Marking.Safe.walks_end {R : Readers X C} (safe : M.Safe R) (row : M.Row R)
    (finite : ∀ j ≤ R.last, {v | R.knows j v ∧ R.finds j v ≠ none}.Finite) :
    ∀ j ≤ R.last, ∀ met v, R.knows j v → Acc (fun q p => M.Walk (R.finds j) p q) (met, v) :=
  fun j le => (walks_end_iff (row.closed j le) (finite j le)).2 (safe j le)

end Walk

end Mettapedia.Machines.MarkedCycles
