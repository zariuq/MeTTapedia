module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.InterleavedPaths
public import Mettapedia.GSLT.Dynamics.ResumptionEvidence
public import Mathlib.Order.Lattice

/-!
# What an answer of a program rests on

The condition of a rule can be a program: it sends requests one after the other, and which request
comes next depends on the replies before it (`ResumptionAlgebra.Computation`). Here every reply
comes with a step on a shared store of occurrences (`StoreHandler`). A reply that shows an
occurrence keeps it, a reply that hands one over takes it, a reply about a whole region carries a
query, a reply that confirms a writing makes new occurrences, and the reply of a function without
access to the store comes with the step that does nothing.

An answer is found along one path, the list of requests with their replies. **The answer rests on
the composite of the steps of that path** (`StoreHandler.rule`), which is one commit.

## Results

* **Replay** (`StoreHandler.runs_iff`, `StoreHandler.replay`): the path runs at a store, with the
  same answer, exactly when its rule is enabled there and no identity is found that the path makes
  and takes again. For a path that only reads this is a condition on each request by itself,
  whatever their order (`StoreHandler.runs_iff_of_readOnly`, `StoreHandler.replay_of_readOnly`).
* **Commit** (`StoreHandler.existsUnique_run_iff`, `StoreHandler.condition_and_firing_one_step`):
  the requests of a condition may be answered among the steps of others. If at the end what the
  path borrowed is found as it was and its products are there, condition and firing are one step of
  one rule. If this was so before some later steps, and the firing is independent of these, then
  condition and firing are one step before them
  (`StoreHandler.condition_and_firing_before_later_steps`).
* **Asking again** (`StoreHandler.ask_again`): a condition that only reads leaves no trace, so it
  may be asked anew right before the firing. Then the first answer needs no check at all. This can
  be done for each condition of a rule by itself, also if another one has written.
* **Code that only reads** (`Within`): a bound on the requests a program can send, which can be
  known without running it, bounds the rule of each of its answers
  (`StoreHandler.grade_rule_le`). The bound need not be reached: a path that takes what it made
  itself can rest on nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x y z

variable {O : Type u} [DecidableEq O] {L : Type v} {Q : Type w} {R : Q → Type x} {A : Type y}
  {B : Type z}

/-- How requests act on a shared store of labelled occurrences: which replies a request allows, and
which step on the store comes with a reply. -/
structure StoreHandler (O : Type u) (L : Type v) {Q : Type w} (R : Q → Type x) where
  label : O → L
  allow : ∀ q, R q → Prop
  step : ∀ q, R q → Commit O L

namespace StoreHandler

variable (H : StoreHandler O L R)

/-- The steps of a path, in their order. -/
def steps (xs : Transcript R) : List (Commit O L) := xs.map fun e => H.step e.1 e.2

/-- **What an answer rests on**: the composite of the steps of its path. -/
def rule (xs : Transcript R) : Commit O L := composite H.label (H.steps xs)

/-- `xs` is a path of the program `p` from `store` to the answer `a`: the program sends exactly
these requests after these replies, each reply is allowed, and each step is enabled where the steps
before it have led. -/
structure Runs (store : Finset O) (p : Computation Q R A) (xs : Transcript R) (a : A) : Prop where
  authorized : Authorized H.allow p xs a
  executable : Executable H.label store (H.steps xs)

omit [DecidableEq O] in
@[simp] theorem steps_nil : H.steps [] = [] := rfl

omit [DecidableEq O] in
@[simp] theorem steps_cons (q : Q) (r : R q) (xs : Transcript R) :
    H.steps (⟨q, r⟩ :: xs) = H.step q r :: H.steps xs := rfl

omit [DecidableEq O] in
@[simp] theorem steps_append (xs ys : Transcript R) :
    H.steps (xs ++ ys) = H.steps xs ++ H.steps ys := List.map_append

theorem runs_pure {store : Finset O} {a b : A} {xs : Transcript R} :
    H.Runs store (pure a) xs b ↔ xs = [] ∧ a = b := by
  constructor
  · exact fun h => (records_pure ..).mp h.authorized.1
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨.done _, by simp [Available]⟩, .nil _⟩

/-- A path of a request is a reply with its step, and a path of what follows from there. -/
theorem runs_perform {store : Finset O} {q : Q} {k : R q → Computation Q R A} {xs : Transcript R}
    {a : A} :
    H.Runs store (perform q k) xs a ↔
      ∃ (r : R q) (ys : Transcript R), xs = ⟨q, r⟩ :: ys ∧ H.allow q r ∧
        Enabled H.label store (H.step q r) ∧ H.Runs (fire store (H.step q r)) (k r) ys a := by
  constructor
  · rintro ⟨⟨records, allowed⟩, executable⟩
    obtain ⟨r, ys, rfl, rest⟩ := (records_perform ..).mp records
    obtain ⟨here, later⟩ := (available_cons ..).mp allowed
    obtain ⟨enabled, after⟩ := executable_cons_iff.mp executable
    exact ⟨r, ys, rfl, here, enabled, ⟨rest, later⟩, after⟩
  · rintro ⟨r, ys, rfl, here, enabled, ⟨rest, later⟩, after⟩
    exact ⟨⟨.ask r rest, (available_cons ..).mpr ⟨here, later⟩⟩, .cons enabled after⟩

/-- A path of two programs in turn is a path of the first and, from where it ends, one of the
second. -/
theorem runs_bind {store : Finset O} {p : Computation Q R A} {k : A → Computation Q R B}
    {xs : Transcript R} {b : B} :
    H.Runs store (bind p k) xs b ↔
      ∃ a us vs, xs = us ++ vs ∧ H.Runs store p us a ∧
        H.Runs (fireList store (H.steps us)) (k a) vs b := by
  constructor
  · rintro ⟨authorized, executable⟩
    obtain ⟨a, us, vs, first, second, rfl⟩ := (authorized_bind ..).mp authorized
    rw [steps_append, executable_append_iff] at executable
    exact ⟨a, us, vs, rfl, ⟨first, executable.1⟩, ⟨second, executable.2⟩⟩
  · rintro ⟨a, us, vs, rfl, first, second⟩
    refine ⟨(authorized_bind ..).mpr ⟨a, us, vs, first.authorized, second.authorized, rfl⟩, ?_⟩
    rw [steps_append]
    exact executable_append_iff.mpr ⟨first.executable, second.executable⟩

/-! ## Replay -/

/-- **Where a path runs**: where its rule is enabled and no identity is found that the path makes and
takes again. What the program answers along the path does not depend on the store. -/
theorem runs_iff {store : Finset O} {p : Computation Q R A} {xs : Transcript R} {a : A}
    (h : NeverReused (H.steps xs)) :
    H.Runs store p xs a ↔ Authorized H.allow p xs a ∧
      Disjoint (spentOf (H.steps xs)) store ∧ Enabled H.label store (H.rule xs) := by
  rw [rule, ← executable_iff h]
  exact ⟨fun run => ⟨run.authorized, run.executable⟩, fun ⟨found, runs⟩ => ⟨found, runs⟩⟩

/-- **Replay.** A path that ran with fresh identities runs at another store exactly when the rule it
rests on is enabled there and none of its spent identities is there; and its answer there is the
same. The identities are those of the first run. A path that made something and left it there
cannot run a second time in the same store. It can under new identities, which is a path with other
replies (`matchesBag_composite_iff`). -/
theorem replay {store other : Finset O} {p : Computation Q R A} {xs : Transcript R} {a b : A}
    (ran : H.Runs store p xs a) (fresh : GloballyFresh store (H.steps xs)) :
    H.Runs other p xs b ↔
      a = b ∧ Disjoint (spentOf (H.steps xs)) other ∧ Enabled H.label other (H.rule xs) := by
  rw [H.runs_iff (neverReused_of_executable ran.executable fresh),
    carry_iff ran.authorized, and_iff_left ran.authorized.2]

omit [DecidableEq O] in
theorem steps_readOnly {xs : Transcript R} (reads : ∀ e ∈ xs, (H.step e.1 e.2).ReadOnly) :
    ∀ c ∈ H.steps xs, c.ReadOnly := by
  intro c member
  obtain ⟨e, inXs, rfl⟩ := List.mem_map.mp member
  exact reads e inXs

/-- The rule of a path that only reads is enabled where each of its steps is. -/
theorem enabled_rule_iff_of_readOnly {store : Finset O} {xs : Transcript R}
    (reads : ∀ e ∈ xs, (H.step e.1 e.2).ReadOnly) :
    Enabled H.label store (H.rule xs) ↔ ∀ e ∈ xs, Enabled H.label store (H.step e.1 e.2) := by
  rw [rule, enabled_composite_iff_of_readOnly (H.steps_readOnly reads)]
  exact List.forall_mem_map

/-- **A path that only reads runs exactly where each of its steps is enabled.** The order of the
requests and repeated ones do not matter for this. -/
theorem runs_iff_of_readOnly {store : Finset O} {p : Computation Q R A} {xs : Transcript R} {a : A}
    (reads : ∀ e ∈ xs, (H.step e.1 e.2).ReadOnly) :
    H.Runs store p xs a ↔
      Authorized H.allow p xs a ∧ ∀ e ∈ xs, Enabled H.label store (H.step e.1 e.2) := by
  have steps_read := H.steps_readOnly reads
  have nothing : madeOf (H.steps xs) = ∅ := Finset.eq_empty_of_forall_notMem fun o made => by
    obtain ⟨c, member, inC⟩ := mem_madeOf.mp made
    simp [(steps_read c member).made] at inC
  have h : NeverReused (H.steps xs) :=
    ⟨fun c member => ⟨by simp [(steps_read c member).taken], by simp [(steps_read c member).made]⟩,
      List.pairwise_of_forall_mem_list fun c first d second =>
        ⟨by simp [(steps_read c first).taken], by simp [(steps_read d second).made]⟩⟩
  rw [H.runs_iff h, H.enabled_rule_iff_of_readOnly reads,
    and_iff_right (show Disjoint (spentOf (H.steps xs)) store by simp [spentOf, nothing])]

/-- **Replay of a path that only reads.** No identity is made, so there is no condition on
identities. -/
theorem replay_of_readOnly {store other : Finset O} {p : Computation Q R A} {xs : Transcript R}
    {a b : A} (ran : H.Runs store p xs a) (reads : ∀ e ∈ xs, (H.step e.1 e.2).ReadOnly) :
    H.Runs other p xs b ↔ a = b ∧ Enabled H.label other (H.rule xs) := by
  rw [H.runs_iff_of_readOnly reads, H.enabled_rule_iff_of_readOnly reads,
    carry_iff ran.authorized, and_iff_left ran.authorized.2]

/-! ## A condition and the firing that relies on it -/

section Commit

variable {start : Finset O} {run : List (Commit O L)} {p : Computation Q R A} {xs : Transcript R}
  {a : A}

/-- **An answer at the commit.** The path of the answer ran among the steps of others. There is
exactly one store from which the program finds this answer on this path and ends at the present
store, if and only if what the path borrowed is found as it was and its products are there. -/
theorem existsUnique_run_iff (found : Authorized H.allow p xs a)
    (ran : Executable H.label start run) (fresh : GloballyFresh start run)
    (part : (H.steps xs).Sublist run) :
    (∃! before, H.Runs before p xs a ∧ fireList before (H.steps xs) = fireList start run) ↔
      Enabled H.label (fireList start run) ((H.rule xs).loans H.label) ∧
        (H.rule xs).made ⊆ fireList start run := by
  rw [rule, ← existsUnique_start_iff_loans ran fresh part]
  refine existsUnique_congr fun before => and_congr_left fun _ => ?_
  exact ⟨fun h => h.executable, fun h => ⟨found, h⟩⟩

/-- **Condition and firing are one step of one rule**: the composite of the path and the firing. -/
theorem condition_and_firing_one_step {f : Commit O L} (found : Authorized H.allow p xs a)
    (ran : Executable H.label start (run ++ [f])) (fresh : GloballyFresh start (run ++ [f]))
    (part : (H.steps xs).Sublist run)
    (loans : Enabled H.label (fireList start run) ((H.rule xs).loans H.label))
    (products : (H.rule xs).made ⊆ fireList start run) :
    ∃! before, (H.Runs before p xs a ∧ fireList before (H.steps xs) = fireList start run) ∧
      Enabled H.label before (composite H.label (H.steps xs ++ [f])) ∧
      fire before (composite H.label (H.steps xs ++ [f])) = fireList start (run ++ [f]) := by
  refine (existsUnique_congr fun before => and_congr_left fun _ => and_congr_left fun _ => ?_).mp
    (path_and_firing_one_step ran fresh part loans products)
  exact ⟨fun h => ⟨found, h⟩, fun h => h.executable⟩

/-- **Condition and firing before the later steps.** The path of the answer ran among the steps `early`.
The steps `late` may have used what it made, and the firing is independent of each of them. Then
condition and firing are one step, and `late` runs after it to the same end. -/
theorem condition_and_firing_before_later_steps {early late : List (Commit O L)} {f : Commit O L}
    (found : Authorized H.allow p xs a) (ran : Executable H.label start (early ++ late ++ [f]))
    (fresh : GloballyFresh start (early ++ late ++ [f])) (part : (H.steps xs).Sublist early)
    (independent : ∀ c ∈ late, TraceIndependent H.label c f)
    (loans : Enabled H.label (fireList start early) ((H.rule xs).loans H.label))
    (products : (H.rule xs).made ⊆ fireList start early) :
    ∃! before, (H.Runs before p xs a ∧ fireList before (H.steps xs) = fireList start early) ∧
      Enabled H.label before (composite H.label (H.steps xs ++ [f])) ∧
      Executable H.label (fire before (composite H.label (H.steps xs ++ [f]))) late ∧
      fireList (fire before (composite H.label (H.steps xs ++ [f]))) late =
        fireList start (early ++ late ++ [f]) := by
  refine (existsUnique_congr fun before => and_congr_left fun _ => and_congr_left fun _ => ?_).mp
    (path_and_firing_before_later_steps ran fresh part independent loans products)
  exact ⟨fun h => ⟨found, h⟩, fun h => h.executable⟩

end Commit

/-- **Asking again.** In a run some steps, wherever they stand, belong to conditions that only read
and were asked there for the first time. At the end the program `p` asks them again, and then a
commit fires. Without the first askings the run is executable too and ends in the same store. In it
the conditions are answered right before the firing, at the store where it happens. So nothing has
to be known about the first answers, also if a later condition of the same rule has written since.
What such a condition wrote stays in the run, and has its own loans. -/
theorem ask_again {E : Type*} (step : E → Commit O L) (first : E → Bool) {start : Finset O}
    {run : List E} {p : Computation Q R A} {ys : Transcript R} {a : A} {f : Commit O L}
    (reads : ∀ e ∈ run, first e = true → (step e).ReadOnly)
    (ran : Executable H.label start (run.map step))
    (again : H.Runs (fireList start (run.map step)) p ys a)
    (fires : Enabled H.label (fireList (fireList start (run.map step)) (H.steps ys)) f) :
    let rest := (run.filter fun e => !first e).map step
    Executable H.label start (rest ++ (H.steps ys ++ [f])) ∧ H.Runs (fireList start rest) p ys a ∧
      fireList start (rest ++ (H.steps ys ++ [f])) =
        fireList start (run.map step ++ (H.steps ys ++ [f])) := by
  obtain ⟨executable, same⟩ := drop_readOnly step (fun e => !first e)
    (fun e member dropped => reads e member (by simpa using dropped)) ran
  refine ⟨executable_append_iff.mpr ⟨executable, ?_⟩, by rwa [same], ?_⟩
  · rw [same]
    exact executable_append_iff.mpr ⟨again.executable, .cons fires (.nil _)⟩
  · rw [fireList_append start, fireList_append start (run.map step), same]

end StoreHandler

/-! ## Grades -/

/-- What code may do to a shared store: nothing, look at it, or change it. -/
inductive Grade where
  | pure
  | reads
  | writes
  deriving DecidableEq

namespace Grade

/-- The place of a grade in the order. -/
def rank : Grade → ℕ
  | .pure => 0
  | .reads => 1
  | .writes => 2

theorem rank_injective : Function.Injective rank := by
  intro g h same
  cases g <;> cases h <;> first | rfl | cases same

instance : LinearOrder Grade := LinearOrder.lift' rank rank_injective

instance : OrderBot Grade where
  bot := .pure
  bot_le g := by change 0 ≤ rank g; exact Nat.zero_le _

instance : OrderTop Grade where
  top := .writes
  le_top g := by change rank g ≤ 2; cases g <;> decide

end Grade

namespace Commit

/-- The grade of a step. -/
def grade (c : Commit O L) : Grade :=
  if c.taken = ∅ ∧ c.made = ∅ then if c.kept = ∅ ∧ c.queries = [] then .pure else .reads
  else .writes

theorem grade_le_reads_iff {c : Commit O L} : c.grade ≤ .reads ↔ c.ReadOnly := by
  unfold grade
  split_ifs with reads nothing
  · exact iff_of_true bot_le ⟨reads.1, reads.2⟩
  · exact iff_of_true le_rfl ⟨reads.1, reads.2⟩
  · exact iff_of_false (by decide) fun h => reads ⟨h.taken, h.made⟩

theorem grade_le_pure_iff {c : Commit O L} : c.grade ≤ .pure ↔ c = idle := by
  obtain ⟨taken, kept, made, queries⟩ := c
  unfold grade idle
  simp only [Commit.mk.injEq]
  split_ifs with reads nothing
  · exact iff_of_true le_rfl ⟨reads.1, nothing.1, reads.2, nothing.2⟩
  · exact iff_of_false (by decide) fun h => nothing ⟨h.2.1, h.2.2.2⟩
  · exact iff_of_false (by decide) fun h => reads ⟨h.1, h.2.2.1⟩

/-- Two steps within a grade make a step within it. -/
theorem grade_andThen_le {label : O → L} {c d : Commit O L} {g : Grade} (first : c.grade ≤ g)
    (second : d.grade ≤ g) : (c.andThen label d).grade ≤ g := by
  cases g with
  | pure =>
    rw [grade_le_pure_iff] at *
    subst first second
    exact idle_andThen label idle
  | reads =>
    rw [grade_le_reads_iff] at *
    exact first.andThen second
  | writes => exact le_top

end Commit

/-- A path whose steps are within a grade rests on a rule within it. -/
theorem grade_composite_le {label : O → L} {path : List (Commit O L)} {g : Grade}
    (each : ∀ c ∈ path, c.grade ≤ g) : (composite label path).grade ≤ g := by
  induction path with
  | nil => exact (Commit.grade_le_pure_iff.mpr rfl).trans bot_le
  | cons c rest ih =>
    exact Commit.grade_andThen_le (each c List.mem_cons_self)
      (ih fun d member => each d (List.mem_cons_of_mem _ member))

/-- **The program stays within a grade**: so does every request that it can send, whatever the
replies. This is a property of the program and the bounds of its requests; no store is involved. -/
def Within (bound : Q → Grade) (g : Grade) (p : Computation Q R A) : Prop :=
  fold (fun _ => True) (fun q follow => bound q ≤ g ∧ ∀ r, follow r) p

section Within

variable {bound : Q → Grade} {g h : Grade}

@[simp] theorem within_pure (a : A) :
    Within bound g (pure a : Computation Q R A) := trivial

@[simp] theorem within_perform {q : Q} {k : R q → Computation Q R A} :
    Within bound g (perform q k) ↔ bound q ≤ g ∧ ∀ r, Within bound g (k r) := Iff.rfl

theorem Within.mono (le : g ≤ h) {p : Computation Q R A} (within : Within bound g p) :
    Within bound h p := by
  induction p with
  | mk shape next ih =>
    cases shape with
    | inl a => exact trivial
    | inr q => exact ⟨within.1.trans le, fun r => ih r (within.2 r)⟩

theorem Within.bind {p : Computation Q R A} {k : A → Computation Q R B}
    (first : Within bound g p) (second : ∀ a, Within bound g (k a)) :
    Within bound g (Mettapedia.GSLT.Dynamics.ResumptionAlgebra.bind p k) := by
  induction p with
  | mk shape next ih =>
    cases shape with
    | inl a => exact second a
    | inr q => exact ⟨first.1, fun r => ih r (first.2 r)⟩

theorem Within.request {p : Computation Q R A} {xs : Transcript R} {a : A}
    (within : Within bound g p) (records : Records p xs a) : ∀ e ∈ xs, bound e.1 ≤ g := by
  induction records with
  | done => simp
  | ask r _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact within.1
    · exact ih (within.2 r) e later

/-- **The grade of the code bounds the rule of every answer.** -/
theorem StoreHandler.grade_rule_le (H : StoreHandler O L R)
    (bounded : ∀ q r, H.allow q r → (H.step q r).grade ≤ bound q)
    {p : Computation Q R A} {xs : Transcript R} {a : A} (within : Within bound g p)
    (found : Authorized H.allow p xs a) : (H.rule xs).grade ≤ g :=
  grade_composite_le fun c member => by
    obtain ⟨e, inXs, rfl⟩ := List.mem_map.mp member
    exact (bounded _ _ (found.2 e inXs)).trans (within.request found.1 e inXs)

end Within

/-! ## Controls -/

namespace Controls

open Commit

/-- A named value: the occurrence `n` is the value `n`. To *look* keeps the present value, to
*advance* takes it and makes the next one. -/
def counter : StoreHandler ℕ ℕ (fun _ : Bool => ℕ) where
  label := id
  allow _ _ := True
  step
    | false, n => keepOne n
    | true, n => tick n (n + 1)

/-- The program that advances the counter and answers with the value that it found. -/
def advance : Computation Bool (fun _ => ℕ) ℕ := perform true pure

/-- The program that looks at the counter. -/
def look : Computation Bool (fun _ => ℕ) ℕ := perform false pure

/-- **A counter read and advanced by two alternatives: both can fire.** The first one took the value
`0`, the second one the value that the first one had made. At the end neither has borrowed anything,
though what the first one made is gone. -/
theorem both_advance :
    counter.Runs {0} advance [⟨true, 0⟩] 0 ∧ counter.Runs {1} advance [⟨true, 1⟩] 1 ∧
      Executable id {0} (counter.steps [⟨true, 0⟩, ⟨true, 1⟩]) ∧
      Enabled id {2} ((counter.rule [⟨true, 0⟩]).loans id) ∧
      Enabled id {2} ((counter.rule [⟨true, 1⟩]).loans id) ∧
      ¬ (counter.rule [⟨true, 0⟩]).made ⊆ {2} := by
  refine ⟨⟨⟨.ask 0 (.done 0), fun _ _ => trivial⟩, by decide⟩,
    ⟨⟨.ask 1 (.done 1), fun _ _ => trivial⟩, by decide⟩, by decide, by decide, by decide, by decide⟩

/-- **A value read, and then written by somebody else**: the answer cannot be used any more. -/
theorem read_then_written :
    counter.Runs {0} look [⟨false, 0⟩] 0 ∧
      Executable id {0} (counter.steps [⟨false, 0⟩, ⟨true, 0⟩]) ∧
      ¬ Enabled id {1} ((counter.rule [⟨false, 0⟩]).loans id) := by
  refine ⟨⟨⟨.ask 0 (.done 0), fun _ _ => trivial⟩, by decide⟩, by decide, by decide⟩

/-- **Asked again, it can.** The condition is answered with the value `1` at the end, and the first
asking is left out. -/
theorem read_again :
    Executable id {0} (counter.steps [⟨true, 0⟩] ++ (counter.steps [⟨false, 1⟩] ++ [makeOne 7])) ∧
      counter.Runs (fireList {0} (counter.steps [⟨true, 0⟩])) look [⟨false, 1⟩] 1 := by
  have := counter.ask_again (E := Bool × Commit ℕ ℕ) Prod.snd Prod.fst (start := {0})
    (run := [(true, keepOne 0), (false, tick 0 1)]) (p := look) (ys := [⟨false, 1⟩]) (a := 1)
    (f := makeOne 7) (by simp [keepOne, ReadOnly.mk]) (by decide)
    ⟨⟨.ask 1 (.done 1), fun _ _ => trivial⟩, by decide⟩ (by decide)
  exact ⟨this.1, this.2.1⟩

/-- **How many copies of an atom are needed.** To take one copy and to rely on another takes two of
them. Two looks can share one. To look at a copy and to take the same one later needs only this
one. -/
theorem copies :
    (∀ o, ¬ Enabled (fun _ => ()) {0} (⟨{0}, {o}, ∅, []⟩ : Commit ℕ Unit)) ∧
      Enabled (fun _ => ()) {0, 1} (⟨{0}, {1}, ∅, []⟩ : Commit ℕ Unit) ∧
      Enabled (fun _ => ()) {0} (composite (fun _ => ()) [keepOne 0, (keepOne 0 : Commit ℕ Unit)]) ∧
      Enabled (fun _ => ()) {0}
        (composite (fun _ => ()) [keepOne 0, (takeOne 0 : Commit ℕ Unit)]) := by
  refine ⟨fun o enabled => ?_, by decide, by decide, by decide⟩
  obtain rfl : o = 0 := by simpa using enabled.kept_subset (Finset.mem_singleton_self o)
  exact Finset.disjoint_left.mp enabled.apart (Finset.mem_singleton_self 0)
    (Finset.mem_singleton_self 0)

/-- **A pair that an earlier firing completed.** Of two equal atoms the second is made on the way.
The pair is no match of the store at the beginning, but the path runs there, and its rule takes one
atom only. -/
theorem pair_completed_on_the_way :
    let pair : Commit ℕ Unit := ⟨{0, 1}, ∅, ∅, []⟩
    ¬ Enabled (fun _ => ()) {0} pair ∧ Executable (fun _ => ()) {0} [makeOne 1, pair] ∧
      (composite (fun _ => ()) [makeOne 1, pair]).taken = {0} := by
  decide

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
