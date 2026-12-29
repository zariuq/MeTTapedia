module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ProgramPaths

/-!
# Which steps of others spoil a condition

The conditions of a transform are asked one after the other. Each can read the space and write in it, and which question
comes next depends on the answers before it. A firing is one step, as if all this happened at the moment when the
transform fires. So the question is what others may do between the first condition and the firing.

What the conditions have asked for is put together in one commit (`StoreHandler.rule`): the occurrences that they took
or looked at, and each region that they saw as a whole, also one in which they found nothing. What they made themselves
is not among it (`StoreHandler.disjoint_madeOf_uses`). A step of somebody else **meets** this (`Commit.Meets`) if it
takes one of these occurrences, or takes or makes one in such a region.

## Results

* **Validity** (`StoreHandler.runs_of_unmet`): if no step of others since then meets what was asked, the same path runs
  in the space as it is now, with the same answers and the same writes. For one step this is exact
  (`enabled_fire_iff_not_meets`). For several it is enough and not needed: a change that was undone does not matter
  (`Controls.undone_change`). The exact condition is `StoreHandler.replay`. This speaks of the very occurrences that
  were asked for. If one is gone and another copy is there, the conditions can have the same answers with that one
  (`matchesBag_composite_iff`).
* **The writes are kept back until the firing** (`StoreHandler.one_step_of_keptBack`): the conditions were asked at
  different moments, each in the space of that moment with the writes of the conditions before it. If no step of others
  met what had been asked for by then, all of them have these answers together in the space as it is now, and the firing
  is one step there.
* **The writes are in the space at once**: then others can take what the conditions have brought. In a region that the
  conditions asked about, this meets what they asked for, like any other change there (`loans_fail_of_taken`). Elsewhere
  it leaves what they asked for as it was (`loans_of_unmet`), but conditions and firing are no step any more that ends
  in the present space (`StoreHandler.existsUnique_run_iff_left`). They can still be one step before the later ones, if
  the firing is independent of these (`StoreHandler.condition_and_firing_before_later_steps`). If others did neither,
  conditions and firing are one step now (`StoreHandler.one_step_of_left`).
* **Grouping does not matter** (`StoreHandler.runs_group`, `StoreHandler.asks_group`): two ways to put conditions
  together have the same answers, the same writes, and ask for the same. So a condition that reads a counter and a later
  one that advances it are one condition that does both (`Controls.read_then_advance`). Checked by itself the first one
  would be spoiled by the second (`Controls.read_checked_alone`).

The examples end with a way to ask for less: what a question has read stops being a condition once it has taken
something there. It accepts firings that no order explains (`Controls.no_order_explains`).

What a transform relies on that could not fire, and what wakes it, is the subject of `Liveness.FailedAttempts`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x y z

/-! ## Steps that meet what a commit asked for -/

section Meets

variable {O : Type u} [DecidableEq O] {R : Type v} {label : O → R}

/-- `d` **meets** what `w` asked for: it takes an occurrence that `w` takes or keeps, or it takes or makes one in a
region that `w` saw as a whole. -/
def Commit.Meets (label : O → R) (d w : Commit O R) : Prop :=
  ¬ Disjoint d.taken w.uses ∨ WritesInto label d w

instance (label : O → R) (d w : Commit O R) : Decidable (Commit.Meets label d w) := by
  unfold Commit.Meets WritesInto
  infer_instance

/-- **After one step** a commit is still enabled exactly when the step does not meet what it asked for. The two make
different identities. -/
theorem enabled_fire_iff_not_meets {space : Finset O} {c d : Commit O R} (enabled : Enabled label space c)
    (step : Enabled label space d) (new : Disjoint c.made d.made) :
    Enabled label (fire space d) c ↔ ¬ Commit.Meets label d c := by
  rw [enabled_fire_iff enabled step]
  unfold Clash Spoils Commit.Meets Commit.uses
  rw [Finset.disjoint_union_right, disjoint_comm (a := c.taken)]
  tauto

/-- **After several steps** it is still enabled if none of them meets what it asked for. -/
theorem Enabled.of_unmet {w : Commit O R} {space : Finset O} {ds : List (Commit O R)}
    (enabled : Enabled label space w) (others : Executable label space ds)
    (new : ∀ d ∈ ds, Disjoint w.made d.made) (unmet : ∀ d ∈ ds, ¬ Commit.Meets label d w) :
    Enabled label (fireList space ds) w := by
  induction others with
  | nil => exact enabled
  | cons here _ ih =>
    exact ih ((enabled_fire_iff_not_meets enabled here (new _ List.mem_cons_self)).mpr
        (unmet _ List.mem_cons_self))
      (fun d member => new d (List.mem_cons_of_mem _ member))
      fun d member => unmet d (List.mem_cons_of_mem _ member)

/-- **A path that ran in a space runs after the steps of others too**, if none of these meets what it asked for. -/
theorem Executable.of_unmet {space : Finset O} {ds path : List (Commit O R)} (ran : Executable label space path)
    (others : Executable label space ds) (fresh : GloballyFresh space (ds ++ path))
    (unmet : ∀ d ∈ ds, ¬ Commit.Meets label d (composite label path)) :
    Executable label (fireList space ds) path := by
  obtain ⟨new, apart⟩ := fresh
  obtain ⟨_, own, between⟩ := List.pairwise_append.mp apart
  have freshOwn : GloballyFresh space path := ⟨fun c member => new c (List.mem_append_right _ member), own⟩
  have h := neverReused_of_executable ran freshOwn
  refine (executable_iff h).mpr ⟨Finset.disjoint_left.mpr fun o spent present => ?_, ?_⟩
  · obtain ⟨c, inPath, made⟩ := mem_madeOf.mp (mem_spentOf.mp spent).1
    rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ present) with old | byOthers
    · exact Finset.disjoint_left.mp (freshOwn.1 c inPath) made old
    · obtain ⟨d, inOthers, madeToo⟩ := mem_madeOf.mp byOthers
      exact Finset.disjoint_left.mp (between d inOthers c inPath) madeToo made
  · refine (enabled_composite h ran).of_unmet others
      (fun d member => Finset.disjoint_left.mpr fun o made madeToo => ?_) unmet
    rw [composite_made h] at made
    obtain ⟨c, inPath, inC⟩ := mem_madeOf.mp (Finset.mem_sdiff.mp made).1
    exact Finset.disjoint_left.mp (between d member c inPath) madeToo inC

/-- The loans of a path ask for no more than the path did. What it took is gone, and nobody can take it. -/
theorem Commit.Meets.of_loans {d w : Commit O R} (meets : Commit.Meets label d (w.loans label)) :
    Commit.Meets label d w := by
  rcases meets with taken | ⟨q, member, written⟩
  · refine .inl fun apart => taken (apart.mono_right ?_)
    simp only [Commit.uses, Commit.loans, Finset.empty_union]
    exact Finset.subset_union_right
  · obtain ⟨asked, here, rfl⟩ := List.mem_map.mp member
    exact .inr ⟨asked, here, written⟩

/-- **Who takes something in a region that was asked about spoils the condition**, also if the conditions had brought it
themselves. -/
theorem loans_fail_of_taken {w d : Commit O R} {space : Finset O} (loans : Enabled label space (w.loans label))
    (step : Enabled label space d) {q : PredicateQuery O R} (asked : q ∈ w.queries) {o : O} (taken : o ∈ d.taken)
    (inside : q.region (label o) = true) : ¬ Enabled label (fire space d) (w.loans label) := fun still =>
  (enabled_fire_iff_not_meets loans step (Finset.disjoint_empty_left _)).mp still
    (.inr ⟨q.across label w, List.mem_map.mpr ⟨q, asked, rfl⟩, o, Finset.mem_union_left _ taken, inside⟩)

/-- To move a query across two commits, their order does not matter. -/
theorem PredicateQuery.across_comm (q : PredicateQuery O R) (c d : Commit O R) :
    (q.across label c).across label d = (q.across label d).across label c :=
  PredicateQuery.ext_seen rfl fun o => by
    simp only [PredicateQuery.mem_across_seen, PredicateQuery.across_region]
    tauto

/-- The loans of a path hold after its next step. -/
theorem Enabled.loans_andThen {space : Finset O} {w d : Commit O R} (proper : w.Proper)
    (order : Commit.Precedes w d) (loans : Enabled label space (w.loans label)) (enabled : Enabled label space d) :
    Enabled label (fire space d) ((w.andThen label d).loans label) := by
  rw [Commit.enabled_loans_iff] at loans ⊢
  constructor
  · intro o member
    rw [mem_fire]
    left
    rcases Commit.mem_andThen_kept.mp member with ⟨kept, untaken⟩ | ⟨kept, _⟩
    · exact ⟨loans.1 kept, untaken⟩
    · exact ⟨enabled.kept_subset kept, fun taken => Finset.disjoint_left.mp enabled.apart taken kept⟩
  · intro q member
    rw [Commit.across_andThen order proper,
      PredicateQuery.holds_fire_iff_across _ label enabled.taken_subset enabled.fresh]
    rw [Commit.andThen_queries, List.mem_append, List.mem_map] at member
    rcases member with own | ⟨later, asked, rfl⟩
    · rw [PredicateQuery.across_comm q d w, PredicateQuery.across_across]
      exact loans.2 q own
    · rw [PredicateQuery.across_comm (later.across label w) d w, PredicateQuery.across_across,
        PredicateQuery.across_across]
      exact enabled.queries_hold later asked

/-! ## A path among the steps of others -/

section Owners

variable {ι : Type w} [DecidableEq ι]

/-- No step of another owner meets what `i` had asked for by then. -/
def UnmetByOthers (label : O → R) (i : ι) (run : List (ι × Commit O R)) : Prop :=
  ∀ earlier y later, run = earlier ++ y :: later → y.1 ≠ i →
    ¬ Commit.Meets label y.2 (composite label (stepsOf i earlier))

omit [DecidableEq O] in
private theorem stepsOf_snoc_own (i : ι) (run : List (ι × Commit O R)) (d : Commit O R) :
    stepsOf i (run ++ [(i, d)]) = stepsOf i run ++ [d] := by simp [stepsOf]

omit [DecidableEq O] in
private theorem stepsOf_snoc_other {i j : ι} (other : j ≠ i) (run : List (ι × Commit O R)) (d : Commit O R) :
    stepsOf i (run ++ [(j, d)]) = stepsOf i run := by simp [stepsOf, other]

omit [DecidableEq O] in
private theorem othersOf_append (i : ι) (first second : List (ι × Commit O R)) :
    othersOf i (first ++ second) = othersOf i first ++ othersOf i second := by simp [othersOf]

/-! ### Its writes are kept back until the end -/

/-- **`i` asks one question after the other while others go on, and keeps its writes back.** Each question is asked in
the space that the others have left by then, with the writes that `i` has made before. The others see nothing of these.
-/
structure KeptBack (label : O → R) (start : Finset O) (i : ι) (run : List (ι × Commit O R)) : Prop where
  others : Executable label start (othersOf i run)
  asked : ∀ earlier c later, run = earlier ++ (i, c) :: later →
    Enabled label (fireList (fireList start (othersOf i earlier)) (stepsOf i earlier)) c

/-- What `i` makes is new in the space that the others have left. -/
theorem fresh_after_others {start : Finset O} {i : ι} {run : List (ι × Commit O R)}
    (fresh : GloballyFresh start (run.map Prod.snd)) :
    GloballyFresh (fireList start (othersOf i run)) (stepsOf i run) := by
  refine ⟨fun c mine => Finset.disjoint_left.mpr fun o made present => ?_,
    fresh.2.sublist (stepsOf_sublist i run)⟩
  rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ present) with old | byOthers
  · exact Finset.disjoint_left.mp (fresh.1 c ((stepsOf_sublist i run).subset mine)) made old
  · obtain ⟨_, inOthers, madeToo⟩ := mem_madeOf.mp byOthers
    obtain ⟨⟨j, e⟩, inRun, rfl⟩ := List.mem_map.mp inOthers
    obtain ⟨inRun, other⟩ := List.mem_filter.mp inRun
    exact Finset.disjoint_left.mp (rel_of_mem_of_pairwise (fun apart => apart.symm) (List.pairwise_map.mp fresh.2)
      (mem_stepsOf.mp mine) inRun fun same => of_decide_eq_true other (congrArg Prod.fst same).symm) made madeToo

/-- **What was asked at different moments holds together in the space as it is now**, if no step of others has met what
had been asked for by then: there the whole path runs again. -/
theorem KeptBack.executable {start : Finset O} {i : ι} {run : List (ι × Commit O R)}
    (kept : KeptBack label start i run) (fresh : GloballyFresh start (run.map Prod.snd))
    (unmet : UnmetByOthers label i run) :
    Executable label (fireList start (othersOf i run)) (stepsOf i run) := by
  induction run using List.reverseRecOn with
  | nil => exact .nil _
  | append_singleton run x ih =>
    obtain ⟨owner, d⟩ := x
    have others := kept.others
    rw [othersOf_append] at others
    rw [List.map_append, List.map_cons, List.map_nil] at fresh
    obtain ⟨apartRun, _, apartLast⟩ := List.pairwise_append.mp fresh.2
    have freshRun : GloballyFresh start (run.map Prod.snd) :=
      ⟨fun c member => fresh.1 c (List.mem_append_left _ member), apartRun⟩
    have before := ih ⟨(executable_append_iff.mp others).1, fun earlier c later eq =>
        kept.asked earlier c (later ++ [(owner, d)]) (by rw [eq]; simp)⟩ freshRun
      fun earlier y later eq other => unmet earlier y (later ++ [(owner, d)]) (by rw [eq]; simp) other
    by_cases mine : owner = i
    · subst mine
      have rest : othersOf owner (run ++ [(owner, d)]) = othersOf owner run := by simp [othersOf]
      rw [stepsOf_snoc_own, rest]
      exact executable_snoc_iff.mpr ⟨before, kept.asked run d [] rfl⟩
    · have last : othersOf i [(owner, d)] = [d] := by simp [othersOf, mine]
      rw [last] at others
      rw [stepsOf_snoc_other mine, othersOf_append, last, fireList_append]
      have inLast : d ∈ [d] := List.mem_singleton_self d
      have new : Disjoint d.made (fireList start (othersOf i run)) := by
        refine Finset.disjoint_left.mpr fun o made present => ?_
        rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ present) with old | byOthers
        · exact Finset.disjoint_left.mp (fresh.1 d (List.mem_append_right _ inLast)) made old
        · obtain ⟨e, inOthers, madeToo⟩ := mem_madeOf.mp byOthers
          exact Finset.disjoint_left.mp (apartLast e (othersOf_subset i run e inOthers) d inLast) madeToo made
      have own := fresh_after_others (i := i) freshRun
      refine before.of_unmet (.cons (executable_snoc_iff.mp others).2 (.nil _))
        ⟨List.forall_mem_cons.mpr ⟨new, own.1⟩, List.pairwise_cons.mpr ⟨fun c member =>
          (apartLast c ((stepsOf_sublist i run).subset member) d inLast).symm, own.2⟩⟩ fun c member => ?_
      rw [List.mem_singleton.mp member]
      exact unmet run (owner, d) [] rfl mine

/-! ### Its writes are in the space at once -/

/-- No step of another owner takes what `i` had brought by then. -/
def LeftByOthers (label : O → R) (i : ι) (run : List (ι × Commit O R)) : Prop :=
  ∀ earlier y later, run = earlier ++ y :: later → y.1 ≠ i →
    Disjoint y.2.taken (composite label (stepsOf i earlier)).made

/-- **What was asked for is found as it was**, if no step of others has met it. What others took of what `i` had
brought elsewhere is no matter here. -/
theorem loans_of_unmet {start : Finset O} {i : ι} {run : List (ι × Commit O R)}
    (ran : Executable label start (run.map Prod.snd)) (fresh : GloballyFresh start (run.map Prod.snd))
    (unmet : UnmetByOthers label i run) :
    Enabled label (fireList start (run.map Prod.snd)) ((composite label (stepsOf i run)).loans label) := by
  induction run using List.reverseRecOn with
  | nil => exact enabled_idle label start
  | append_singleton run x ih =>
    obtain ⟨owner, d⟩ := x
    rw [List.map_append, List.map_cons, List.map_nil] at ran fresh ⊢
    have h := neverReused_of_executable ran fresh
    obtain ⟨ranRun, enabled⟩ := executable_snoc_iff.mp ran
    have loans := ih ranRun
      ⟨fun c member => fresh.1 c (List.mem_append_left _ member), (List.pairwise_append.mp fresh.2).1⟩
      fun earlier y later eq other => unmet earlier y (later ++ [(owner, d)]) (by rw [eq]; simp) other
    rw [fireList_append, fireList_cons, fireList_nil]
    by_cases mine : owner = i
    · subst mine
      have path : NeverReused (stepsOf owner run ++ [d]) :=
        h.sublist ((stepsOf_sublist owner run).append (List.Sublist.refl [d]))
      rw [stepsOf_snoc_own, composite_append path, composite_singleton]
      exact loans.loans_andThen (composite_proper path.append_left)
        (composite_precedes path.append_left fun c member =>
          (List.pairwise_append.mp path.order).2.2 c member d (List.mem_singleton_self d)) enabled
    · rw [stepsOf_snoc_other mine]
      exact (enabled_fire_iff_not_meets loans enabled (Finset.disjoint_empty_left _)).mpr
        fun meets => unmet run (owner, d) [] rfl mine meets.of_loans

/-- **What was brought is still there**, if no step of others has taken it. -/
theorem products_of_left {start : Finset O} {i : ι} {run : List (ι × Commit O R)}
    (ran : Executable label start (run.map Prod.snd)) (fresh : GloballyFresh start (run.map Prod.snd))
    (left : LeftByOthers label i run) :
    (composite label (stepsOf i run)).made ⊆ fireList start (run.map Prod.snd) := by
  induction run using List.reverseRecOn with
  | nil => exact Finset.empty_subset _
  | append_singleton run x ih =>
    obtain ⟨owner, d⟩ := x
    rw [List.map_append, List.map_cons, List.map_nil] at ran fresh ⊢
    have h := neverReused_of_executable ran fresh
    have there := ih (executable_snoc_iff.mp ran).1
      ⟨fun c member => fresh.1 c (List.mem_append_left _ member), (List.pairwise_append.mp fresh.2).1⟩
      fun earlier y later eq other => left earlier y (later ++ [(owner, d)]) (by rw [eq]; simp) other
    rw [fireList_append, fireList_cons, fireList_nil]
    intro o member
    rw [mem_fire]
    by_cases mine : owner = i
    · subst mine
      have path : NeverReused (stepsOf owner run ++ [d]) :=
        h.sublist ((stepsOf_sublist owner run).append (List.Sublist.refl [d]))
      rw [stepsOf_snoc_own, composite_append path, composite_singleton] at member
      rcases Commit.mem_andThen_made.mp member with ⟨made, untaken⟩ | made
      · exact .inl ⟨there made, untaken⟩
      · exact .inr made
    · rw [stepsOf_snoc_other mine] at member
      exact .inl ⟨there member, fun taken =>
        Finset.disjoint_left.mp (left run (owner, d) [] rfl mine) taken member⟩

/-- **What was brought is still there exactly when no step of others has taken it**: what is taken never comes back. -/
theorem products_iff_left {start : Finset O} {i : ι} {run : List (ι × Commit O R)}
    (ran : Executable label start (run.map Prod.snd)) (fresh : GloballyFresh start (run.map Prod.snd)) :
    (composite label (stepsOf i run)).made ⊆ fireList start (run.map Prod.snd) ↔ LeftByOthers label i run := by
  refine ⟨?_, products_of_left ran fresh⟩
  rintro there earlier y later rfl other
  refine Finset.disjoint_left.mpr fun o taken brought => ?_
  have h := neverReused_of_executable ran fresh
  have path := h.sublist (stepsOf_sublist i (earlier ++ y :: later))
  have steps : stepsOf i (earlier ++ y :: later) = stepsOf i earlier ++ stepsOf i later := by
    simp [stepsOf, other]
  rw [steps] at path
  rw [composite_made path.append_left] at brought
  obtain ⟨made, own⟩ := Finset.mem_sdiff.mp brought
  have gone : o ∉ takenOf (stepsOf i later) := fun again => by
    obtain ⟨c, inLater, inC⟩ := mem_takenOf.mp again
    rw [List.map_append, List.map_cons] at h
    have order := (List.pairwise_cons.mp h.append_right.order).1 c
      ((stepsOf_sublist i later).subset inLater)
    exact Finset.disjoint_left.mp order.gone taken (Finset.mem_union_left _ inC)
  have still : o ∈ fireList start ((earlier ++ y :: later).map Prod.snd) := there (by
    rw [steps, composite_made path, Finset.mem_sdiff]
    refine ⟨?_, fun again => ?_⟩
    · rw [madeOf_append]
      exact Finset.mem_union_left _ made
    · obtain ⟨c, member, inC⟩ := mem_takenOf.mp again
      rcases List.mem_append.mp member with before | after
      · exact own (mem_takenOf.mpr ⟨c, before, inC⟩)
      · exact gone (mem_takenOf.mpr ⟨c, after, inC⟩))
  exact Finset.disjoint_left.mp (disjoint_takenOf_fireList ran fresh)
    (mem_takenOf.mpr ⟨y.2, by simp, taken⟩) still

end Owners

end Meets

/-! ## The conditions of a transform -/

namespace StoreHandler

variable {O : Type u} [DecidableEq O] {L : Type v} {Q : Type w} {R : Q → Type x} {A : Type y} {B C : Type z}
  {H : StoreHandler O L R} {space : Finset O} {p : Computation Q R A} {xs : Transcript R} {a : A}

/-- What the conditions made themselves is not among what they asked for. -/
theorem disjoint_madeOf_uses (h : NeverReused (H.steps xs)) :
    Disjoint (madeOf (H.steps xs)) (H.rule xs).uses := by
  rw [rule, Commit.uses, composite_taken h, composite_kept h]
  refine Finset.disjoint_left.mpr fun o made used => ?_
  rcases Finset.mem_union.mp used with taken | kept
  · exact (Finset.mem_sdiff.mp taken).2 made
  · exact (Finset.mem_sdiff.mp kept).2 (Finset.mem_union_left _ made)

/-- **Validity.** The conditions ran in `space` with the answer `a`, and then others took the steps `ds`. If none of
these meets what was asked, then the same path runs in the space as it is now: with the same replies and so with the
same writes, and its answer there is `a` again. -/
theorem runs_of_unmet {ds : List (Commit O L)} {b : A} (ran : H.Runs space p xs a)
    (others : Executable H.label space ds) (fresh : GloballyFresh space (ds ++ H.steps xs))
    (unmet : ∀ d ∈ ds, ¬ Commit.Meets H.label d (H.rule xs)) :
    H.Runs (fireList space ds) p xs b ↔ a = b :=
  ⟨fun again => ((carry_iff ran.authorized).mp again.authorized).1, fun same =>
    ⟨same ▸ ran.authorized, ran.executable.of_unmet others fresh unmet⟩⟩

/-- **A firing is one step, as if its conditions were asked in their order at the moment when it takes place.** They
were asked at different moments while others went on, and their writes were kept back until now. If no step of others
met what had been asked for by then, they have the same answers and the same writes in the space as it is now, and are
one step there. -/
theorem one_step_of_keptBack {ι : Type*} [DecidableEq ι] {start : Finset O} {i : ι} {run : List (ι × Commit O L)}
    (found : Authorized H.allow p xs a) (path : stepsOf i run = H.steps xs) (kept : KeptBack H.label start i run)
    (fresh : GloballyFresh start (run.map Prod.snd)) (unmet : UnmetByOthers H.label i run) :
    H.Runs (fireList start (othersOf i run)) p xs a ∧
      Enabled H.label (fireList start (othersOf i run)) (H.rule xs) ∧
      fire (fireList start (othersOf i run)) (H.rule xs) =
        fireList (fireList start (othersOf i run)) (H.steps xs) := by
  have runs := kept.executable fresh unmet
  have new := fresh_after_others (i := i) fresh
  rw [path] at runs new
  exact ⟨⟨found, runs⟩, enabled_composite (neverReused_of_executable runs new) runs, fire_composite runs⟩

/-- **What counts when the conditions have written already.** There is a space from which they alone lead to the present
one, and only one, exactly when what they asked for is found as it was and nobody else took what they had brought. -/
theorem existsUnique_run_iff_left {ι : Type*} [DecidableEq ι] {start : Finset O} {i : ι}
    {run : List (ι × Commit O L)} (found : Authorized H.allow p xs a) (path : stepsOf i run = H.steps xs)
    (ran : Executable H.label start (run.map Prod.snd)) (fresh : GloballyFresh start (run.map Prod.snd)) :
    (∃! before, H.Runs before p xs a ∧ fireList before (H.steps xs) = fireList start (run.map Prod.snd)) ↔
      Enabled H.label (fireList start (run.map Prod.snd)) ((H.rule xs).loans H.label) ∧
        LeftByOthers H.label i run := by
  rw [H.existsUnique_run_iff found ran fresh (path ▸ stepsOf_sublist i run), rule, ← path,
    products_iff_left ran fresh]

/-- **Conditions and firing are one step** of the space in which the firing takes place, if no step of others met what
the conditions had asked for by then, and none took what they had brought. -/
theorem one_step_of_left {ι : Type*} [DecidableEq ι] {start : Finset O} {i : ι} {run : List (ι × Commit O L)}
    {f : Commit O L} (found : Authorized H.allow p xs a) (path : stepsOf i run = H.steps xs)
    (ran : Executable H.label start (run.map Prod.snd ++ [f]))
    (fresh : GloballyFresh start (run.map Prod.snd ++ [f])) (unmet : UnmetByOthers H.label i run)
    (left : LeftByOthers H.label i run) :
    ∃! before, (H.Runs before p xs a ∧ fireList before (H.steps xs) = fireList start (run.map Prod.snd)) ∧
      Enabled H.label before (composite H.label (H.steps xs ++ [f])) ∧
      fire before (composite H.label (H.steps xs ++ [f])) = fireList start (run.map Prod.snd ++ [f]) := by
  have ranRun := (executable_snoc_iff.mp ran).1
  have freshRun : GloballyFresh start (run.map Prod.snd) :=
    ⟨fun c member => fresh.1 c (List.mem_append_left _ member), (List.pairwise_append.mp fresh.2).1⟩
  have loans := loans_of_unmet ranRun freshRun unmet
  have products := products_of_left ranRun freshRun left
  rw [path] at loans products
  exact H.condition_and_firing_one_step found ran fresh (path ▸ stepsOf_sublist i run) loans products

/-! ### Grouping -/

/-- **Grouping conditions does not matter for the answers and the writes**: `(p; k); l` and `p; (k; l)` have the same
paths, in every space. -/
theorem runs_group {k : A → Computation Q R B} {l : B → Computation Q R C} {c : C} :
    H.Runs space (bind (bind p k) l) xs c ↔ H.Runs space (bind p fun a => bind (k a) l) xs c := by
  rw [bind_assoc]

/-- What two parts of a path ask for together. -/
theorem asks_append {us vs : Transcript R} (h : NeverReused (H.steps (us ++ vs))) :
    H.rule (us ++ vs) = (H.rule us).andThen H.label (H.rule vs) := by
  rw [steps_append] at h
  rw [rule, steps_append]
  exact composite_append h

/-- **Grouping conditions does not matter for what they ask for**: from the parts of a path one comes to the same in
both ways, to what the whole path asks for. -/
theorem asks_group {us vs ws : Transcript R} (h : NeverReused (H.steps (us ++ vs ++ ws))) :
    ((H.rule us).andThen H.label (H.rule vs)).andThen H.label (H.rule ws) = H.rule (us ++ vs ++ ws) ∧
      (H.rule us).andThen H.label ((H.rule vs).andThen H.label (H.rule ws)) = H.rule (us ++ vs ++ ws) := by
  have first : NeverReused (H.steps (us ++ vs)) := by
    rw [steps_append] at h
    exact h.append_left
  have second : NeverReused (H.steps (vs ++ ws)) := by
    rw [List.append_assoc, steps_append] at h
    exact h.append_right
  constructor
  · rw [asks_append h, asks_append first]
  · rw [List.append_assoc, asks_append (by rwa [← List.append_assoc]), asks_append second]

end StoreHandler

/-! ## Examples -/

namespace Controls

open Commit

/-! ### What was asked for -/

/-- The region of the odd numbers. In these examples an occurrence is a number, and its own label. -/
abbrev odd (n : ℕ) : Bool := n % 2 == 1

/-- It makes the number `n`. -/
abbrev makes (n : ℕ) : Commit ℕ ℕ := makeOne n

/-- It takes the number `n`. -/
abbrev takes (n : ℕ) : Commit ℕ ℕ := takeOne n

/-- It saw all odd numbers, and there was none. -/
def noOdd : Commit ℕ ℕ := ⟨∅, ∅, ∅, [⟨odd, ∅⟩]⟩

/-- It saw all odd numbers, and this was `7`. -/
def onlySeven : Commit ℕ ℕ := ⟨∅, ∅, ∅, [⟨odd, {7}⟩]⟩

/-- **What was looked for and not found is asked for as well**: to make an odd number meets it, to make an even one
does not. -/
theorem not_found_is_asked :
    Enabled id {2} noOdd ∧ Meets id (makes 7) noOdd ∧ ¬ Enabled id (fire {2} (makes 7)) noOdd ∧
      ¬ Meets id (makes 4) noOdd ∧ Enabled id (fire {2} (makes 4)) noOdd := by
  decide +kernel

/-- **A change that was undone does not matter.** Both steps meet what was asked for, and in the end it is as it was. -/
theorem undone_change :
    Executable id {2} [makes 7, takes 7] ∧ Meets id (makes 7) noOdd ∧ Meets id (takes 7) noOdd ∧
      Enabled id (fireList {2} [makes 7, takes 7]) noOdd := by
  decide +kernel

/-- **The own writes are no condition.** The conditions see no odd number, make `7`, and see it when they look again.
What they ask for, twice, is a space without odd numbers. -/
theorem own_write_is_no_condition :
    Executable id {2} [noOdd, makes 7, onlySeven] ∧
      (composite id [noOdd, makes 7, onlySeven]).uses = ∅ ∧
      (composite id [noOdd, makes 7, onlySeven]).made = {7} ∧
      (composite id [noOdd, makes 7, onlySeven]).queries.map PredicateQuery.seen = [∅, ∅] := by
  decide +kernel

/-- Owner `0` sees no odd number, and then makes `8` and keeps it back. Meanwhile owner `1` makes `6` and takes `2`. -/
def meanwhile : List (ℕ × Commit ℕ ℕ) := [(0, noOdd), (1, makes 6), (0, makes 8), (1, takes 2)]

/-- **Asked at different moments.** Nothing that owner `1` did meets what owner `0` had asked for, and so all of it
holds in the space that owner `1` has left. If owner `1` then makes `7`, this meets it, and it does not hold. -/
theorem asked_at_different_moments :
    KeptBack id {2} 0 meanwhile ∧ UnmetByOthers id 0 meanwhile ∧
      Executable id (fireList {2} (othersOf 0 meanwhile)) (stepsOf 0 meanwhile) ∧
      Meets id (makes 7) (composite id (stepsOf 0 meanwhile)) ∧
      ¬ Executable id (fireList {2} (othersOf 0 (meanwhile ++ [(1, makes 7)])))
        (stepsOf 0 (meanwhile ++ [(1, makes 7)])) := by
  have kept : KeptBack id {2} 0 meanwhile := by
    refine ⟨by decide +kernel, fun earlier c later eq => ?_⟩
    match earlier, eq with
    | [], eq => cases eq; decide +kernel
    | [_], eq => cases eq
    | [_, _], eq => cases eq; decide +kernel
    | [_, _, _], eq => cases eq
    | _ :: _ :: _ :: _ :: earlier, eq =>
      have := congrArg List.length eq
      simp [meanwhile] at this
  have unmet : UnmetByOthers id 0 meanwhile := by
    intro earlier y later eq other
    match earlier, eq with
    | [], eq => cases eq; exact absurd rfl other
    | [_], eq => cases eq; decide +kernel
    | [_, _], eq => cases eq; exact absurd rfl other
    | [_, _, _], eq => cases eq; decide +kernel
    | _ :: _ :: _ :: _ :: earlier, eq =>
      have := congrArg List.length eq
      simp [meanwhile] at this
  exact ⟨kept, unmet, kept.executable ⟨by decide +kernel, by decide +kernel⟩ unmet, by decide +kernel,
    by decide +kernel⟩

/-- The conditions see no odd number and make `7` and `8`. -/
def twoNotes : List (Commit ℕ ℕ) := [noOdd, makes 7, makes 8]

/-- **What others take of it.** To take `7` meets what the conditions asked for, since it is odd. To take `8` does not,
but then the conditions are no block at the end any more. -/
theorem own_products_taken :
    Executable id {2} twoNotes ∧ Meets id (takes 7) (composite id twoNotes) ∧
      ¬ Enabled id (fireList {2} (twoNotes ++ [takes 7])) ((composite id twoNotes).loans id) ∧
      ¬ Meets id (takes 8) (composite id twoNotes) ∧
      Enabled id (fireList {2} (twoNotes ++ [takes 8])) ((composite id twoNotes).loans id) ∧
      ¬ (composite id twoNotes).made ⊆ fireList {2} (twoNotes ++ [takes 8]) := by
  decide +kernel

/-! ### Grouping: a counter -/

/-- **To read a counter and then to advance it is one condition that advances it**: they ask for the same and write the
same, for every value. -/
theorem read_then_advance (n : ℕ) :
    counter.rule [⟨false, n⟩, ⟨true, n⟩] = counter.rule [⟨true, n⟩] ∧
      counter.rule [⟨true, n⟩] = ⟨{n}, ∅, {n + 1}, []⟩ := by
  constructor
  · refine Commit.ext_members ?_ ?_ ?_ rfl <;> intro o <;>
      simp [StoreHandler.rule, StoreHandler.steps, counter, keepOne, tick, idle]
  · refine Commit.ext_members ?_ ?_ ?_ rfl <;> intro o <;>
      simp [StoreHandler.rule, StoreHandler.steps, counter, tick, idle]

/-- **Checked by itself, the condition that read is spoiled by the one that writes.** At the end the value that it saw
is gone, though nobody else did anything. -/
theorem read_checked_alone :
    Executable id {0} (counter.steps [⟨false, 0⟩, ⟨true, 0⟩]) ∧
      Meets id (counter.step true 0) (counter.rule [⟨false, 0⟩]) ∧
      ¬ Enabled id (fireList {0} (counter.steps [⟨false, 0⟩, ⟨true, 0⟩])) (counter.rule [⟨false, 0⟩]) ∧
      Enabled id (fireList {0} (counter.steps [⟨false, 0⟩, ⟨true, 0⟩]))
        ((counter.rule [⟨false, 0⟩, ⟨true, 0⟩]).loans id) := by
  decide +kernel

/-! ### To ask for less -/

/-- **What a question has read stops being a condition once it has taken something there.** -/
def forgetful {O : Type*} [DecidableEq O] {R : Type*} (label : O → R) (w : Commit O R) : Commit O R :=
  { w with queries := w.queries.filter fun q => decide (∀ o ∈ w.taken, q.region (label o) = false) }

/-- Where the conditions took nothing in a region that they asked about, this changes nothing. -/
theorem forgetful_eq {O : Type*} [DecidableEq O] {R : Type*} {label : O → R} {w : Commit O R}
    (outside : ∀ q ∈ w.queries, ∀ o ∈ w.taken, q.region (label o) = false) : forgetful label w = w := by
  unfold forgetful
  rw [List.filter_eq_self.mpr fun q member => decide_eq_true (outside q member)]

/-- Of the numbers `0` and `1` both have to be there. Then it takes `x` and makes `out`. -/
def ifBothTake (x out : ℕ) : Commit ℕ ℕ := ⟨{x}, ∅, {out}, [⟨fun n => decide (n < 2), {0, 1}⟩]⟩

/-- **No order explains it.** Two firings find both numbers, and each takes another one. Who forgets what he has read
accepts the first of them after the second. In no order can both fire, and what they asked for tells so: each meets the
other. -/
theorem no_order_explains :
    Enabled id {0, 1} (ifBothTake 0 10) ∧ Enabled id {0, 1} (ifBothTake 1 11) ∧
      Executable id {0, 1} [ifBothTake 1 11, forgetful id (ifBothTake 0 10)] ∧
      fireList {0, 1} [ifBothTake 1 11, forgetful id (ifBothTake 0 10)] = {10, 11} ∧
      ¬ Executable id {0, 1} [ifBothTake 0 10, ifBothTake 1 11] ∧
      ¬ Executable id {0, 1} [ifBothTake 1 11, ifBothTake 0 10] ∧
      Meets id (ifBothTake 1 11) (ifBothTake 0 10) ∧ Meets id (ifBothTake 0 10) (ifBothTake 1 11) := by
  decide +kernel

/-- **It matters that the other firing asks for something too.** If it takes its number without a question, who forgets
what he has read still accepts a firing that was not possible at that moment. But now the result has an explanation: the
firing first, and then the other one. -/
theorem another_order_explains :
    Executable id {0, 1} [takes 1, forgetful id (ifBothTake 0 10)] ∧
      ¬ Executable id {0, 1} [takes 1, ifBothTake 0 10] ∧
      Executable id {0, 1} [ifBothTake 0 10, takes 1] ∧
      fireList {0, 1} [ifBothTake 0 10, takes 1] = fireList {0, 1} [takes 1, forgetful id (ifBothTake 0 10)] := by
  decide +kernel

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
