module

public import Mettapedia.Machines.ProgramVisibility

/-!
# What a fresher reading of the program requires

A policy observes a run through the program versions it samples, one on each
read of the actual path (`ProgramVisibility.run`). Two limits follow.

* An implementation that makes no lookup of a key after a call's entry can
  depend on the whole history up to that entry, including whatever writers
  delivered to it before then, and on other keys at any time. Under nesting,
  unit, scope and call grain are of this kind; read grain is not once an edit
  can fall between the entry and the reached occurrence
  (`sample_lookupFree_iff`). Such an implementation misses a later edit on a
  twin of every history (`not_exact_of_lookupFree`).
* An adaptive implementation that computes a target on every history reads
  every point at which the target is sensitive (`reads_sensitive`). In
  particular, one that is exact for a policy looks up every point that the
  policy samples on the actual path (`exact_reads_samples`). Sampling each read
  at its policy's time attains this (`run_sampled`).

Every change of grain is observable: moving some reads to another grain
preserves every run exactly when it moves none of them (`retime_exact_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProgramVisibilityFreshness

open ProgramVisibility (Grain Site Request lookup run)
open ReadOnlyQuery (Program Observation)

universe u v w x
variable {Time : Type u} {Key : Type v} {Value : Type w} {Answer : Type x}

/-! ## Lookups after the entry -/

/-- `observe` makes no lookup of `key` after `entry`: two histories that agree up
to `entry`, and on every other key at every time, give the same result. -/
def LookupFreeAfter [LE Time] {α : Sort*} (entry : Time) (key : Key)
    (observe : (Time → Key → Value) → α) : Prop :=
  ∀ first second : Time → Key → Value,
    (∀ t, t ≤ entry → first t = second t) →
    (∀ t other, other ≠ key → first t other = second t other) →
    observe first = observe second

/-- Without a lookup of `key` after `entry`, every history has a twin, equal to it
up to `entry` and on every other key, whose value of `key` at a later time the
observation misses. -/
theorem not_exact_of_lookupFree [LE Time] [Nontrivial Value] {entry reached : Time}
    (later : ¬ reached ≤ entry) {key : Key} {observe : (Time → Key → Value) → Value}
    (free : LookupFreeAfter entry key observe) (history : Time → Key → Value) :
    ∃ twin : Time → Key → Value, (∀ t, t ≤ entry → twin t = history t) ∧
      (∀ t other, other ≠ key → twin t other = history t other) ∧
      observe twin ≠ twin reached key := by
  classical
  obtain ⟨fresh, differs⟩ := exists_ne (observe history)
  let twin : Time → Key → Value := fun t other =>
    if other = key ∧ ¬ t ≤ entry then fresh else history t other
  have early : ∀ t, t ≤ entry → twin t = history t := by
    intro t le
    funext other
    simp [twin, le]
  have others : ∀ t other, other ≠ key → twin t other = history t other := by
    intro t other different
    simp [twin, different]
  refine ⟨twin, early, others, ?_⟩
  rw [free twin history early others]
  simpa [twin, later] using differs.symm

/-- Under nesting, a grain's lookup of `key` needs no lookup after the call's
entry exactly when the grain is no finer than call grain, provided an edit can
fall between the entry and the reached occurrence. -/
theorem sample_lookupFree_iff [Preorder Time] [Nontrivial Value] {site : Site Time}
    (nested : site.nested) (later : ¬ site.reached ≤ site.entered) (key : Key)
    (grain : Grain) :
    LookupFreeAfter site.entered key
        (fun history : Time → Key → Value => history (grain.sample site) key) ↔
      grain.rank ≤ Grain.call.rank := by
  constructor
  · intro free
    cases grain
    · decide
    · decide
    · decide
    · obtain ⟨twin, -, -, missed⟩ :=
        not_exact_of_lookupFree later free (fun _ _ => Classical.arbitrary Value)
      exact (missed rfl).elim
  · intro coarse first second early _
    exact congrFun (early _ (Grain.sample_mono nested coarse)) key

/-! ## Every sampled point is looked up -/

/-- A history read at points. -/
def atPoints (history : Time → Key → Value) : Time × Key → Value :=
  fun point => history point.1 point.2

/-- An adaptive implementation that computes `target` on every history reads,
on each history, every point at which `target` is sensitive there: a history
that differs from it only at that point has another target. -/
theorem reads_sensitive {Out : Type*} (implementation : Program (Time × Key) Value Out)
    (target : (Time → Key → Value) → Out)
    (exact : ∀ history, (ReadOnlyQuery.run (atPoints history) implementation).answer =
      target history)
    (history : Time → Key → Value) (point : Time × Key)
    (sensitive : ∃ changed : Time → Key → Value,
      (∀ t key, (t, key) ≠ point → changed t key = history t key) ∧
        target changed ≠ target history) :
    point ∈ (ReadOnlyQuery.run (atPoints history) implementation).reads.map Prod.fst := by
  obtain ⟨changed, elsewhere, differs⟩ := sensitive
  by_contra missing
  apply differs
  rw [← exact changed, ← exact history]
  congr 1
  apply ReadOnlyQuery.run_eq_of_agrees
  intro read listed
  have other : read.1 ≠ point := fun same => missing (List.mem_map.mpr ⟨read, listed, same⟩)
  exact (elsewhere read.1.1 read.1.2 other).trans
    (ReadOnlyQuery.run_agrees (atPoints history) implementation read listed)

/-- The point at which a policy samples one request. -/
def samplePoint (policy : Key → Grain) (request : Request Time Key) : Time × Key :=
  ((policy request.2).sample request.1, request.2)

/-- An adaptive implementation that gives a policy's observation on every history
looks up, on each history, every point that the policy samples on the actual
path. This counts lookups of the history only; information delivered by writers
is a separate input. -/
theorem exact_reads_samples [Nontrivial Value] (policy : Key → Grain)
    (program : Program (Request Time Key) Value Answer)
    (implementation : Program (Time × Key) Value (Observation (Request Time Key) Value Answer))
    (exact : ∀ history : Time → Key → Value,
      (ReadOnlyQuery.run (atPoints history) implementation).answer = run history policy program)
    (history : Time → Key → Value) :
    ∀ entry ∈ (run history policy program).reads,
      samplePoint policy entry.1 ∈
        (ReadOnlyQuery.run (atPoints history) implementation).reads.map Prod.fst := by
  classical
  intro entry member
  apply reads_sensitive implementation (fun history => run history policy program) exact history
  obtain ⟨fresh, differs⟩ :=
    exists_ne (history (samplePoint policy entry.1).1 (samplePoint policy entry.1).2)
  let twin : Time → Key → Value := fun t other =>
    if (t, other) = samplePoint policy entry.1 then fresh else history t other
  refine ⟨twin, fun t other away => by simp [twin, away], fun sameRun => ?_⟩
  have seen := ReadOnlyQuery.run_agrees (lookup twin policy) program entry
    (by change entry ∈ (run twin policy program).reads; rw [sameRun]; exact member)
  have original := ReadOnlyQuery.run_agrees (lookup history policy) program entry member
  apply differs
  have atTwin : lookup twin policy entry.1 = fresh := by
    simp [lookup, twin, samplePoint]
  rw [← atTwin, seen, ← original]
  rfl

/-- Look up each request at the time its policy samples it. -/
def sampled (policy : Key → Grain) :
    Program (Request Time Key) Value Answer →
      Program (Time × Key) Value (Observation (Request Time Key) Value Answer)
  | .pure answer => .pure ⟨answer, []⟩
  | .read request next => .read (samplePoint policy request) fun value =>
      ReadOnlyQuery.map (fun rest => ⟨rest.answer, (request, value) :: rest.reads⟩)
        (sampled policy (next value))

/-- Sampling attains the bound: it gives the policy's observation and looks up
exactly the sampled points of the actual path, in order. -/
theorem run_sampled (history : Time → Key → Value) (policy : Key → Grain)
    (program : Program (Request Time Key) Value Answer) :
    ReadOnlyQuery.run (atPoints history) (sampled policy program) =
      ⟨run history policy program,
        (run history policy program).reads.map fun entry => (samplePoint policy entry.1, entry.2)⟩ := by
  induction program with
  | pure answer => rfl
  | read request next ih =>
      simp only [sampled, ReadOnlyQuery.run, ReadOnlyQuery.run_map, ih]
      rfl

/-! ## Moving reads to another grain -/

/-- Move the reads of the keys satisfying `moved` to `grain`. -/
def retime (policy : Key → Grain) (moved : Key → Prop) [DecidablePred moved] (grain : Grain) :
    Key → Grain :=
  fun key => if moved key then grain else policy key

/-- Every boundary is `base` except the boundary of `grain`, which is `other`. -/
private def apart (grain : Grain) (base other : Time) : Site Time :=
  match grain with
  | .unit => ⟨other, base, base, base⟩
  | .scope => ⟨base, other, base, base⟩
  | .call => ⟨base, base, other, base⟩
  | .read => ⟨base, base, base, other⟩

private theorem sample_apart (first second : Grain) (base other : Time) :
    first.sample (apart second base other) = if first = second then other else base := by
  cases first <;> cases second <;> rfl

/-- Moving the reads of some keys to `grain` preserves every run on every history
exactly when each of those keys was already read at `grain`. -/
theorem retime_exact_iff [Nontrivial Time] [Nontrivial Value] [Nonempty Answer]
    (policy : Key → Grain) (moved : Key → Prop) [DecidablePred moved] (grain : Grain) :
    (∀ (history : Time → Key → Value) (program : Program (Request Time Key) Value Answer),
        run history (retime policy moved grain) program = run history policy program) ↔
      ∀ key, moved key → policy key = grain := by
  constructor
  · intro exact key isMoved
    by_contra different
    classical
    obtain ⟨base, other, apartTimes⟩ := exists_pair_ne Time
    obtain ⟨low, high, apartValues⟩ := exists_pair_ne Value
    let history : Time → Key → Value := fun t _ => if t = other then high else low
    let program : Program (Request Time Key) Value Answer :=
      .read (apart grain base other, key) fun _ => .pure (Classical.arbitrary Answer)
    have same := congrArg (fun observed => observed.reads.map Prod.snd) (exact history program)
    have moved : (retime policy moved grain key).sample (apart grain base other) = other := by
      simp [retime, isMoved, sample_apart]
    have kept : (policy key).sample (apart grain base other) = base := by
      simp [sample_apart, different]
    simp only [run, ReadOnlyQuery.run, lookup, program, List.map_cons, List.map_nil,
      moved, kept, history, apartTimes, ite_true, ite_false] at same
    exact apartValues (List.cons.inj same).1.symm
  · intro unchanged history program
    have same : retime policy moved grain = policy := by
      funext key
      by_cases isMoved : moved key
      · simp [retime, isMoved, unchanged key isMoved]
      · simp [retime, isMoved]
    rw [same]

#print axioms not_exact_of_lookupFree
#print axioms reads_sensitive
#print axioms sample_lookupFree_iff
#print axioms exact_reads_samples
#print axioms run_sampled
#print axioms retime_exact_iff

end Mettapedia.Machines.ProgramVisibilityFreshness
