module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWork

/-!
# Graded reads with dependent subqueries

For each selected occurrence, a query computes the bag of candidate
bindings, possibly using the live snapshot again. Only complete bags of
bindings enter the graded match. Suspension retains the weighted prefix,
the residual of the interrupted generator and the unvisited rows. Both
suspension and failure are distinct from an empty bag.

The read price includes one lookup plus a visit per posting, and adds
the actual read prices of the nested queries, with repetitions. Running
the grade and template is pure and has no separate read price.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Query

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run map bind run_map run_bind)
open Reachable (Bucket Stage Query read indexedPrice charge Outside Unreached)
open WeightedAnswerAlgebra (Ans)
open GradedWhere (plain)

inductive Report (K R Y E : Type) [Semiring K] where
  | done (value : Ans K Y)
  | paused (accumulated : Ans K Y) (residual : R) (rest : List Atom)
  | failed (error : E)

variable {K R B Y E : Type} [Semiring K]

noncomputable def Report.before (value : Ans K Y) : Report K R Y E → Report K R Y E
  | .paused prior next rest => .paused (value + prior) next rest
  | .failed error => .failed error
  | .done later => .done (value + later)

abbrev Generator (R B E : Type) := Atom → Query (Stage R B E)

variable (P A : List Atom) (key : Bucket) (q : Generator R B E)
    (grade : B → K) (deliver : B → Ans K Y)

/-- An ordered traversal is needed to specify the actual reads and the
first interruption. Completed output is independent of that traversal. -/
noncomputable def visit : List Atom → Query (Report K R Y E)
  | [] => .pure (.done 0)
  | x :: xs => bind (q x) fun
      | .more residual => .pure (.paused 0 residual xs)
      | .failed e => .pure (.failed e)
      | .done bs => map (Report.before
          (Ans.bind (plain (bs : Multiset B)) (fun b => grade b • deliver b)))
          (visit xs)

noncomputable def lookup : Query (Report K R Y E) :=
  .read (.rows key) fun
    | .rows rows => visit q grade deliver rows
    | .classOf _ => .pure (.done 0)

def Finished (rows : List Atom) (hits : Atom → List B) : Prop :=
  ∀ x ∈ rows, (run (read P) (q x)).answer = .done (hits x)

noncomputable def contributions (rows : List Atom) (hits : Atom → List B) : Ans K Y :=
  answers rows (fun x => plain (hits x : Multiset B)) grade deliver

def dependencies (rows : List Atom) :=
  rows.flatMap fun x => (run (read P) (q x)).reads

/-- Each row's reads occur once per occurrence, even if its binding bag
is empty or the corresponding grade is zero. -/
theorem visit_of_finished {rows : List Atom} {hits : Atom → List B}
    (complete : Finished P q rows hits) :
    run (read P) (visit q grade deliver rows) =
      ⟨.done (contributions grade deliver rows hits), dependencies P q rows⟩ := by
  induction rows with
  | nil => simp [visit, run, contributions, dependencies]
  | cons x rows ih =>
    have done := complete x List.mem_cons_self
    have tail := ih (fun a ha => complete a (List.mem_cons_of_mem _ ha))
    simp only [visit, run_bind, done, run_map, tail, contributions, answers_cons,
      GradedWhere.gmatch_pure, Report.before, dependencies, List.flatMap_cons]

theorem finished_of_visit {rows : List Atom} {result : Ans K Y}
    (ok : (run (read P) (visit q grade deliver rows)).answer = .done result) :
    ∃ hits, Finished P q rows hits := by
  induction rows generalizing result with
  | nil => exact ⟨fun _ => [], fun x hx => (List.not_mem_nil hx).elim⟩
  | cons x rows ih =>
    cases seen : (run (read P) (q x)).answer with
    | failed _ | more _ => simp [visit, run_bind, seen, run] at ok
    | done bs =>
      simp only [visit, run_bind, seen, run_map] at ok
      cases later : (run (read P) (visit q grade deliver rows)).answer with
      | failed _ | paused _ _ _ => simp [later, Report.before] at ok
      | done v =>
        obtain ⟨hits, complete⟩ := ih later
        refine ⟨fun a => if a = x then bs else hits a, ?_⟩
        intro a ha
        by_cases same : a = x
        · subst a
          simpa using seen
        · simpa [same] using complete a ((List.mem_cons.mp ha).resolve_left same)

theorem run_lookup :
    run (read P) (lookup key q grade deliver) =
      let after := run (read P) (visit q grade deliver (P.filter key.accepts))
      ⟨after.answer, (.rows key, .rows (P.filter key.accepts)) :: after.reads⟩ := by
  rw [lookup, run]
  rfl

/-- A completed weighted answer requires and is determined by completed
candidate bags for all selected rows. -/
theorem done_iff (result : Ans K Y) :
    (run (read P) (lookup key q grade deliver)).answer = .done result ↔
      ∃ hits, Finished P q (P.filter key.accepts) hits ∧
        result = contributions grade deliver (P.filter key.accepts) hits := by
  rw [run_lookup]
  constructor
  · intro h
    obtain ⟨hits, complete⟩ := finished_of_visit P q grade deliver h
    refine ⟨hits, complete, ?_⟩
    exact Report.done.inj (h.symm.trans (congrArg (·.answer)
      (visit_of_finished P q grade deliver complete)))
  · rintro ⟨hits, complete, rfl⟩
    simp only [visit_of_finished P q grade deliver complete]

theorem incomplete {x : Atom} (selected : x ∈ P.filter key.accepts)
    (stop : ∀ bs, (run (read P) (q x)).answer ≠ .done bs) (result : Ans K Y) :
    (run (read P) (lookup key q grade deliver)).answer ≠ .done result := by
  intro complete
  obtain ⟨hits, finished, _⟩ := (done_iff ..).mp complete
  exact stop (hits x) (finished x selected)

theorem lookup_reads {hits : Atom → List B} (complete : Finished P q (P.filter key.accepts) hits) :
    (run (read P) (lookup key q grade deliver)).reads =
      (.rows key, .rows (P.filter key.accepts)) :: dependencies P q (P.filter key.accepts) := by
  simp only [run_lookup, visit_of_finished P q grade deliver complete]

theorem indexed_charge {hits : Atom → List B} (complete : Finished P q (P.filter key.accepts) hits) :
    charge (lookup key q grade deliver) P indexedPrice =
      1 + (P.filter key.accepts).length +
        ((P.filter key.accepts).map fun x => charge (q x) P indexedPrice).sum := by
  unfold charge
  rw [lookup_reads P key q grade deliver complete, List.map_cons, List.sum_cons]
  refine congrArg ((1 + (P.filter key.accepts).length) + ·) ?_
  unfold dependencies
  induction P.filter key.accepts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Every read made by an old binding query matters. Excluding new rows
from the selected bucket alone does not guard those other reads. -/
theorem untouched_iff {hits : Atom → List B} (complete : Finished P q (P.filter key.accepts) hits) :
    Unreached P A (lookup key q grade deliver) ↔
      Outside P A (.rows key) ∧ ∀ x ∈ P.filter key.accepts, Unreached P A (q x) := by
  unfold Unreached
  rw [lookup_reads P key q grade deliver complete, List.forall_mem_cons]
  apply and_congr_right
  intro _
  constructor
  · exact fun safe x hx p hp => safe p (List.mem_flatMap.mpr ⟨x, hx, hp⟩)
  · intro safe p hp
    obtain ⟨x, hx, readHere⟩ := List.mem_flatMap.mp hp
    exact safe x hx p readHere

theorem same_value_and_price {hits : Atom → List B}
    (complete : Finished P q (P.filter key.accepts) hits)
    (root : Outside P A (.rows key))
    (nested : ∀ x ∈ P.filter key.accepts, Unreached P A (q x)) :
    (run (read (P ++ A)) (lookup key q grade deliver)).answer =
      .done (contributions grade deliver (P.filter key.accepts) hits) ∧
    charge (lookup key q grade deliver) (P ++ A) indexedPrice =
      charge (lookup key q grade deliver) P indexedPrice := by
  have safe := (untouched_iff P A key q grade deliver complete).mpr ⟨root, nested⟩
  obtain ⟨same, cost⟩ := Reachable.answer_and_work P A _ safe indexedPrice
  exact ⟨same.trans ((done_iff ..).mpr ⟨hits, complete, rfl⟩), cost⟩

theorem Report.before_zero (r : Report K R Y E) : Report.before 0 r = r := by
  cases r <;> simp [Report.before]

theorem Report.before_add (a b : Ans K Y) (r : Report K R Y E) :
    Report.before (a + b) r = Report.before a (Report.before b r) := by
  cases r <;> simp [Report.before, add_assoc]

/-- Passing a completed prefix to the continuation retains both its
graded contribution and all its reads. The suffix need not finish. -/
theorem visit_append {first : List Atom} (rest : List Atom) {hits : Atom → List B}
    (complete : Finished P q first hits) :
    run (read P) (visit q grade deliver (first ++ rest)) =
      let tail := run (read P) (visit q grade deliver rest)
      ⟨Report.before (contributions grade deliver first hits) tail.answer,
        dependencies P q first ++ tail.reads⟩ := by
  induction first with
  | nil => simp [contributions, dependencies, Report.before_zero]
  | cons x first ih =>
    have done := complete x List.mem_cons_self
    have tail := ih (fun a ha => complete a (List.mem_cons_of_mem _ ha))
    simp only [List.cons_append, visit, run_bind, done, run_map, tail, contributions,
      answers_cons, GradedWhere.gmatch_pure, Report.before_add, dependencies, List.flatMap_cons,
      List.append_assoc]

theorem paused_after {first : List Atom} (rest : List Atom) {hits : Atom → List B}
    (complete : Finished P q first hits) {x : Atom} {residual : R}
    (stop : (run (read P) (q x)).answer = .more residual) :
    run (read P) (visit q grade deliver (first ++ x :: rest)) =
      ⟨.paused (contributions grade deliver first hits) residual rest,
        dependencies P q first ++ (run (read P) (q x)).reads⟩ := by
  rw [visit_append P q grade deliver _ complete]
  simp [visit, run_bind, stop, run, Report.before]

theorem failed_after {first : List Atom} (rest : List Atom) {hits : Atom → List B}
    (complete : Finished P q first hits) {x : Atom} {error : E}
    (fail : (run (read P) (q x)).answer = .failed error) :
    run (read P) (visit q grade deliver (first ++ x :: rest)) =
      ⟨.failed error, dependencies P q first ++ (run (read P) (q x)).reads⟩ := by
  rw [visit_append P q grade deliver _ complete]
  simp [visit, run_bind, fail, run, Report.before]

/-- Even when the top-level bucket grows, prior rows need not be visited
again if the reads of their generators are protected. The new suffix runs
against the *extended* snapshot and may itself suspend or fail. -/
theorem reuse_prefix {hits : Atom → List B} (complete : Finished P q (P.filter key.accepts) hits)
    (nested : ∀ x ∈ P.filter key.accepts, Unreached P A (q x)) :
    run (read (P ++ A)) (lookup key q grade deliver) =
      let suffix := run (read (P ++ A)) (visit q grade deliver (A.filter key.accepts))
      ⟨Report.before (contributions grade deliver (P.filter key.accepts) hits) suffix.answer,
        (.rows key, .rows ((P ++ A).filter key.accepts)) ::
          (dependencies P q (P.filter key.accepts) ++ suffix.reads)⟩ := by
  have same (x : Atom) (hx : x ∈ P.filter key.accepts) :=
    (Reachable.trace_iff ..).mpr (nested x hx)
  have still : Finished (P ++ A) q (P.filter key.accepts) hits := by
    intro x hx
    rw [same x hx]
    exact complete x hx
  have unchanged : dependencies (P ++ A) q (P.filter key.accepts) =
      dependencies P q (P.filter key.accepts) :=
    List.flatMap_congr fun x hx => congrArg (·.reads) (same x hx)
  simp only [run_lookup, List.filter_append, visit_append _ _ _ _ _ still, unchanged]

theorem additive_lookup {hits fresh : Atom → List B}
    (complete : Finished P q (P.filter key.accepts) hits)
    (nested : ∀ x ∈ P.filter key.accepts, Unreached P A (q x))
    (added : Finished (P ++ A) q (A.filter key.accepts) fresh) :
    (run (read (P ++ A)) (lookup key q grade deliver)).answer =
      .done (contributions grade deliver (P.filter key.accepts) hits +
        contributions grade deliver (A.filter key.accepts) fresh) := by
  simp only [reuse_prefix P A key q grade deliver complete nested,
    visit_of_finished _ _ _ _ added, Report.before]

/-- The extra charge in a full re-evaluation is exactly the number
of new postings plus the nested reads made while visiting them. -/
theorem extra_charge {hits : Atom → List B} (complete : Finished P q (P.filter key.accepts) hits)
    (nested : ∀ x ∈ P.filter key.accepts, Unreached P A (q x)) :
    charge (lookup key q grade deliver) (P ++ A) indexedPrice =
      charge (lookup key q grade deliver) P indexedPrice + (A.filter key.accepts).length +
        charge (visit q grade deliver (A.filter key.accepts)) (P ++ A) indexedPrice := by
  unfold charge
  rw [reuse_prefix P A key q grade deliver complete nested, lookup_reads P key q grade deliver complete]
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    List.filter_append, List.length_append, indexedPrice]
  omega

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights.Query
