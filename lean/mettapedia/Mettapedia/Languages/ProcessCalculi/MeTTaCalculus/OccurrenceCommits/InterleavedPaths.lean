module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.PathComposition

/-!
# A path whose steps are interleaved with the steps of others

The steps of a path need not follow one another at once. Other processes may take, make and look
between them, and only at the end somebody relies on what the path found: another commit fires
because of it. What has to be checked then is part of the composite of the path.

* `Commit.loans`: what the path has only borrowed, as it must be found at its end. The occurrences
  that its composite keeps are still there, and its queries still have the answer they had, up to
  what the path itself wrote.
* What the path took it owns, and nothing has to be checked: no other step of the run takes it
  (`takenOf_disjoint`).

A region that the path asked about has to look as the path left it. So what the path made there
belongs to its loans too, and they fail when somebody else takes it
(`Controls.asked_then_made`, `Controls.made_then_seen`). Of what it made elsewhere the loans say
nothing.

## Results

A run is a sequence of commits with fresh identities, executable from some store.

* **The path is one block at the end of the run** exactly when its loans hold there and what its
  composite makes is still there (`existsUnique_start_iff_loans`): then there is exactly one store
  from which the path alone runs to the present one, and the path together with a commit that fires
  now is one step of their composite from that store (`path_and_firing_one_step`).
* **When a product is gone**, because somebody else took it, there is no such store
  (`Controls.no_store_without_the_path`), though the loans can still hold.
* **The others first.** If no other step used what the path had left by then, or asked about a
  region where the path had left a change, the others can run alone, then the path as one block, to
  the same end (`serial_run`). Otherwise the one store from which the path runs to the present one
  need not be one that the others reach (`Controls.store_without_the_path_not_reached`).
* **The others last.** If the firing is independent of the steps that came after the path, it can
  take place before them, even if they used what the path made. The loans and the products of the
  path have to be there before those steps, and need not be there at the end. Path and firing are
  then one step of their composite, and those steps follow it to the same end
  (`path_and_firing_before_later_steps`). So it is with a clock from which one after the other takes
  the time and makes the next (`Controls.three_ticks`).

Each of the two forms has a sufficient condition, and a run can have neither: the path makes
something, another step turns it into something else, and the firing takes that
(`Controls.no_serial_form`). Then the loans say that what the path borrowed is there when the firing
happens, and no more.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

universe u v w

variable {O : Type u} [DecidableEq O] {R : Type v}

/-! ## What a path has borrowed -/

namespace Commit

/-- **What a path with composite `w` has borrowed**, as it must be found at the end of the path:
what `w` keeps, and every region that `w` asked about as `w` left it. In such a region the products
of the path have to be there as well. -/
def loans (label : O → R) (w : Commit O R) : Commit O R where
  taken := ∅
  kept := w.kept
  made := ∅
  queries := w.queries.map (PredicateQuery.across label w)

theorem enabled_loans_iff {label : O → R} {store : Finset O} {w : Commit O R} :
    Enabled label store (w.loans label) ↔
      w.kept ⊆ store ∧ ∀ q ∈ w.queries, (q.across label w).Holds label store := by
  constructor
  · intro h
    exact ⟨h.kept_subset, fun q member => h.queries_hold _ (List.mem_map.mpr ⟨q, member, rfl⟩)⟩
  · rintro ⟨kept, queries⟩
    refine ⟨Finset.empty_subset _, kept, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      fun r member => ?_⟩
    obtain ⟨q, inW, rfl⟩ := List.mem_map.mp member
    exact queries q inW

/-- A commit can be led back exactly when its loans hold, what it made is there and what it took
is not. -/
theorem enabled_reverse_iff {label : O → R} {store : Finset O} {w : Commit O R}
    (proper : w.Proper) :
    Enabled label store (w.reverse label) ↔
      Enabled label store (w.loans label) ∧ w.made ⊆ store ∧ Disjoint w.taken store := by
  rw [enabled_loans_iff]
  constructor
  · intro h
    exact ⟨⟨h.kept_subset, fun q member => h.queries_hold _ (List.mem_map.mpr ⟨q, member, rfl⟩)⟩,
      h.taken_subset, h.fresh⟩
  · rintro ⟨⟨kept, queries⟩, made, gone⟩
    refine ⟨made, kept, Finset.disjoint_left.mpr fun o inMade => ((proper.notMem o).2 inMade).2,
      gone, fun r member => ?_⟩
    obtain ⟨q, inW, rfl⟩ := List.mem_map.mp member
    exact queries q inW

/-- What a reading step has borrowed is all of it. -/
theorem ReadOnly.loans_eq {label : O → R} {w : Commit O R} (reads : w.ReadOnly) :
    w.loans label = w :=
  ext_members (by simp [loans, reads.taken]) (fun _ => .rfl) (by simp [loans, reads.made]) (by
    rw [loans, List.map_congr_left fun q _ => reads.across_eq q, List.map_id'])

end Commit

/-- Right after a commit its loans hold. -/
theorem Enabled.loans {label : O → R} {store : Finset O} {w : Commit O R}
    (enabled : Enabled label store w) : Enabled label (fire store w) (w.loans label) :=
  ((Commit.enabled_reverse_iff enabled.proper).mp (Commit.enabled_reverse enabled)).1

/-- The loans as a guard: at a store where they hold, a commit is enabled together with them, and has
its own effect. This speaks of one store, and says nothing of the run that led there. -/
theorem enabled_loans_andThen {label : O → R} {store : Finset O} {w f : Commit O R}
    (loans : Enabled label store (w.loans label)) (enabled : Enabled label store f) :
    Enabled label store ((w.loans label).andThen label f) ∧
      fire store ((w.loans label).andThen label f) = fire store f := by
  have still : fire store (w.loans label) = store := by simp [fire, Commit.loans]
  have order : Commit.Precedes (w.loans label) f :=
    ⟨Finset.disjoint_empty_left _, Finset.disjoint_left.mpr fun o made named =>
      Finset.disjoint_left.mp enabled.fresh made (loans.kept_subset (by
        simpa [Commit.loans, Commit.uses] using named))⟩
  refine ⟨Commit.enabled_andThen order loans (by rwa [still]), ?_⟩
  rw [Commit.fire_andThen label f loans.fresh, still]

/-! ## Runs with fresh identities -/

/-- What a step of a run took never comes back. -/
theorem disjoint_takenOf_fireList {label : O → R} {store : Finset O} {run : List (Commit O R)}
    (ran : Executable label store run) (fresh : GloballyFresh store run) :
    Disjoint (takenOf run) (fireList store run) := by
  induction ran with
  | nil => exact Finset.disjoint_empty_left _
  | @cons store c rest enabled after ih =>
    refine Finset.disjoint_left.mpr fun o taken present => ?_
    rcases Finset.mem_union.mp taken with inC | inRest
    · rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ rest present) with old | made
      · exact Finset.disjoint_left.mp (disjoint_taken_fire enabled) inC old
      · obtain ⟨d, member, inD⟩ := mem_madeOf.mp made
        exact Finset.disjoint_left.mp (fresh.1 d (List.mem_cons_of_mem _ member)) inD
          (enabled.taken_subset inC)
    · exact Finset.disjoint_left.mp (ih fresh.tail) inRest present

section Block

variable {label : O → R} {start : Finset O} {run path : List (Commit O R)}

/-- **When a path is one block at the end of a run.** The steps of `path` ran in their order among
the other steps of `run`. There is a store from which the path alone runs to the end of the run
exactly when the path's loans hold at the end and what its composite makes is still there; and
there is only one such store. -/
theorem existsUnique_start_iff_loans (ran : Executable label start run)
    (fresh : GloballyFresh start run) (part : path.Sublist run) :
    (∃! before, Executable label before path ∧ fireList before path = fireList start run) ↔
      Enabled label (fireList start run) ((composite label path).loans label) ∧
        (composite label path).made ⊆ fireList start run := by
  have h := (neverReused_of_executable ran fresh).sublist part
  have gone : Disjoint (takenOf path) (fireList start run) :=
    Finset.disjoint_left.mpr fun o taken present => by
      obtain ⟨c, member, inC⟩ := mem_takenOf.mp taken
      exact Finset.disjoint_left.mp (disjoint_takenOf_fireList ran fresh)
        (mem_takenOf.mpr ⟨c, part.subset member, inC⟩) present
  rw [existsUnique_start_iff h (gone.mono_left Finset.inter_subset_right),
    Commit.enabled_reverse_iff (composite_proper h)]
  refine and_congr_right fun _ => and_iff_left (gone.mono_left fun o taken => ?_)
  exact ((mem_composite h o).1.mp taken).1

/-- **Path and firing are one step of their composite**, taken from the one store from which the
path runs to the present one. -/
theorem path_and_firing_one_step {f : Commit O R} (ran : Executable label start (run ++ [f]))
    (fresh : GloballyFresh start (run ++ [f])) (part : path.Sublist run)
    (loans : Enabled label (fireList start run) ((composite label path).loans label))
    (products : (composite label path).made ⊆ fireList start run) :
    ∃! before, (Executable label before path ∧ fireList before path = fireList start run) ∧
      Enabled label before (composite label (path ++ [f])) ∧
      fire before (composite label (path ++ [f])) = fireList start (run ++ [f]) := by
  obtain ⟨ranRun, ranFiring⟩ := executable_append_iff.mp ran
  have freshRun : GloballyFresh start run :=
    ⟨fun c member => fresh.1 c (List.mem_append_left _ member),
      (List.pairwise_append.mp fresh.2).1⟩
  obtain ⟨before, ⟨executable, same⟩, only⟩ :=
    (existsUnique_start_iff_loans ranRun freshRun part).mpr ⟨loans, products⟩
  have whole : Executable label before (path ++ [f]) :=
    executable_append_iff.mpr ⟨executable, by rwa [same]⟩
  have h := (neverReused_of_executable ran fresh).sublist (part.append (List.Sublist.refl [f]))
  refine ⟨before, ⟨⟨executable, same⟩, enabled_composite h whole, ?_⟩, fun other h =>
    only other h.1⟩
  rw [fire_composite whole, fireList_append, same, fireList_append]

/-- **A firing can take place before the steps that it is independent of.** They may have used what
the steps before them made. -/
theorem firing_before_later_steps {early late : List (Commit O R)} {f : Commit O R}
    (ran : Executable label start (early ++ late ++ [f]))
    (independent : ∀ c ∈ late, TraceIndependent label c f) :
    Executable label start (early ++ [f] ++ late) ∧
      fireList start (early ++ [f] ++ late) = fireList start (early ++ late ++ [f]) := by
  rw [List.append_assoc] at ran ⊢
  obtain ⟨first, second⟩ := executable_append_iff.mp ran
  obtain ⟨moved, same⟩ := (bubble (q := []) independent).executable second
  rw [List.append_nil] at moved same
  refine ⟨executable_append_iff.mpr ⟨first, moved⟩, ?_⟩
  rw [List.append_assoc, fireList_append, fireList_append (first := early)]
  exact same

/-- **Path and firing before the later steps.** The steps `late` ran after the path, and the firing is
independent of each of them, though they may have used what the path made. If the loans and the
products of the path are there before `late`, then path and firing are one step of their composite,
and `late` runs after it to the end of the run. -/
theorem path_and_firing_before_later_steps {early late : List (Commit O R)} {f : Commit O R}
    (ran : Executable label start (early ++ late ++ [f]))
    (fresh : GloballyFresh start (early ++ late ++ [f])) (part : path.Sublist early)
    (independent : ∀ c ∈ late, TraceIndependent label c f)
    (loans : Enabled label (fireList start early) ((composite label path).loans label))
    (products : (composite label path).made ⊆ fireList start early) :
    ∃! before, (Executable label before path ∧ fireList before path = fireList start early) ∧
      Enabled label before (composite label (path ++ [f])) ∧
      Executable label (fire before (composite label (path ++ [f]))) late ∧
      fireList (fire before (composite label (path ++ [f]))) late =
        fireList start (early ++ late ++ [f]) := by
  obtain ⟨moved, same⟩ := firing_before_later_steps ran independent
  obtain ⟨first, second⟩ := executable_append_iff.mp moved
  have sub : (early ++ [f]).Sublist (early ++ late ++ [f]) :=
    (List.sublist_append_left early late).append (List.Sublist.refl [f])
  obtain ⟨before, ⟨block, enabled, reached⟩, only⟩ :=
    path_and_firing_one_step first
      ⟨fun c member => fresh.1 c (sub.subset member), fresh.2.sublist sub⟩ part loans products
  refine ⟨before, ⟨block, enabled, ?_, ?_⟩, fun other h => ?_⟩
  · rwa [reached]
  · rw [reached, ← same, fireList_append (first := early ++ [f])]
  · exact start_unique h.1.1 block.1 (h.1.2.trans block.2.symm)

end Block

/-! ## Several owners -/

section Owners

variable {ι : Type w} [DecidableEq ι]

/-- The steps of one owner in a run, in their order. -/
def stepsOf (i : ι) (run : List (ι × Commit O R)) : List (Commit O R) :=
  (run.filter (·.1 = i)).map Prod.snd

/-- The steps of all others, in their order. -/
def othersOf (i : ι) (run : List (ι × Commit O R)) : List (Commit O R) :=
  (run.filter (·.1 ≠ i)).map Prod.snd

omit [DecidableEq O] in
theorem stepsOf_sublist (i : ι) (run : List (ι × Commit O R)) :
    (stepsOf i run).Sublist (run.map Prod.snd) :=
  List.filter_sublist.map _

omit [DecidableEq O] in
theorem mem_stepsOf {i : ι} {run : List (ι × Commit O R)} {c : Commit O R} :
    c ∈ stepsOf i run ↔ (i, c) ∈ run := by
  simp [stepsOf]

omit [DecidableEq O] in
theorem othersOf_subset (i : ι) (run : List (ι × Commit O R)) :
    ∀ c ∈ othersOf i run, c ∈ run.map Prod.snd :=
  (List.filter_sublist.map _).subset

/-- **Nothing is owned twice**: what the steps of one owner take, no step of another owner takes. -/
theorem takenOf_disjoint {run : List (ι × Commit O R)} (h : NeverReused (run.map Prod.snd))
    {i j : ι} (different : i ≠ j) :
    Disjoint (takenOf (stepsOf i run)) (takenOf (stepsOf j run)) := by
  have pairs : run.Pairwise fun x y => Disjoint x.2.taken y.2.taken :=
    (List.pairwise_map.mp h.order).imp fun order =>
      order.gone.mono_right Finset.subset_union_left
  refine Finset.disjoint_left.mpr fun o first second => ?_
  obtain ⟨c, inI, takenC⟩ := mem_takenOf.mp first
  obtain ⟨d, inJ, takenD⟩ := mem_takenOf.mp second
  exact Finset.disjoint_left.mp (rel_of_mem_of_pairwise (fun apart => apart.symm) pairs
    (mem_stepsOf.mp inI) (mem_stepsOf.mp inJ) fun same => different (congrArg Prod.fst same))
    takenC takenD

/-- No step of another owner used what the path of `i` had left by then, or asked about a region in
which the path had left a change. What the path had undone again by then does not count: the
condition is on the composite of the steps that `i` had made. -/
def HiddenFromOthers (label : O → R) (i : ι) (run : List (ι × Commit O R)) : Prop :=
  ∀ earlier y later, run = earlier ++ y :: later → y.1 ≠ i →
    Disjoint (composite label (stepsOf i earlier)).made y.2.uses ∧
      ∀ q ∈ y.2.queries, regionOf label (composite label (stepsOf i earlier)).writes q.region = ∅

/-- At every moment of such a run, the others alone could have come to a store from which the
composite of the path leads to the present one. -/
private theorem others_then_composite {label : O → R} {start : Finset O} {i : ι}
    (run : List (ι × Commit O R)) (ran : Executable label start (run.map Prod.snd))
    (fresh : GloballyFresh start (run.map Prod.snd)) (hidden : HiddenFromOthers label i run) :
    Executable label start (othersOf i run) ∧
      (composite label (stepsOf i run)).taken ⊆ fireList start (othersOf i run) ∧
      Disjoint (composite label (stepsOf i run)).made (fireList start (othersOf i run)) ∧
      fire (fireList start (othersOf i run)) (composite label (stepsOf i run)) =
        fireList start (run.map Prod.snd) := by
  induction run using List.reverseRecOn with
  | nil => exact ⟨.nil _, by simp [stepsOf, Commit.idle], by simp [stepsOf, Commit.idle],
      by simp [stepsOf, othersOf, Commit.idle, fire]⟩
  | append_singleton run x ih =>
    obtain ⟨owner, d⟩ := x
    rw [List.map_append, List.map_cons, List.map_nil] at ran fresh ⊢
    have h := neverReused_of_executable ran fresh
    obtain ⟨ranRun, enabled⟩ := executable_snoc_iff.mp ran
    obtain ⟨start_new, made_apart⟩ := fresh
    obtain ⟨apartRun, _, apartLast⟩ := List.pairwise_append.mp made_apart
    have hiddenRun : HiddenFromOthers label i run := fun earlier y later eq other =>
      hidden earlier y (later ++ [(owner, d)]) (by rw [eq]; simp) other
    have before (c : Commit O R) (member : c ∈ run.map Prod.snd) : Commit.Precedes c d :=
      (List.pairwise_append.mp h.order).2.2 c member d (List.mem_singleton_self d)
    obtain ⟨others, taken, made, result⟩ := ih ranRun
      ⟨fun c member => start_new c (List.mem_append_left _ member), apartRun⟩ hiddenRun
    have pathReused : NeverReused (stepsOf i run) := h.append_left.sublist (stepsOf_sublist i run)
    have newMade : Disjoint d.made (fireList start (othersOf i run)) :=
      Finset.disjoint_left.mpr fun o inD present => by
        rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ present) with old | inOthers
        · exact Finset.disjoint_left.mp
            (start_new d (List.mem_append_right _ (List.mem_singleton_self d))) inD old
        · obtain ⟨c, member, inC⟩ := mem_madeOf.mp inOthers
          exact Finset.disjoint_left.mp (apartLast c (othersOf_subset i run c member) d
            (List.mem_singleton_self d)) inC inD
    have orderPath : Commit.Precedes (composite label (stepsOf i run)) d :=
      composite_precedes pathReused fun c member =>
        before c ((stepsOf_sublist i run).subset member)
    by_cases mine : owner = i
    · subst mine
      have steps : stepsOf owner (run ++ [(owner, d)]) = stepsOf owner run ++ [d] := by
        simp [stepsOf]
      have rest : othersOf owner (run ++ [(owner, d)]) = othersOf owner run := by
        simp [othersOf]
      have whole : composite label (stepsOf owner run ++ [d]) =
          (composite label (stepsOf owner run)).andThen label d := by
        rw [composite_append (h.sublist ((stepsOf_sublist owner run).append (List.Sublist.refl _))),
          composite_singleton]
      rw [steps, rest, whole, Commit.fire_andThen label d made, result, fireList_append]
      refine ⟨others, fun o member => ?_, Finset.disjoint_left.mpr fun o member present => ?_, rfl⟩
      · rcases Commit.mem_andThen_taken.mp member with inPath | ⟨inD, notMade⟩
        · exact taken inPath
        · have present := enabled.taken_subset inD
          rw [← result] at present
          rcases mem_fire.mp present with ⟨old, _⟩ | fromPath
          · exact old
          · exact absurd fromPath notMade
      · rcases Commit.mem_andThen_made.mp member with ⟨inPath, _⟩ | inD
        · exact Finset.disjoint_left.mp made inPath present
        · exact Finset.disjoint_left.mp newMade inD present
    · have steps : stepsOf i (run ++ [(owner, d)]) = stepsOf i run := by
        simp [stepsOf, mine]
      have rest : othersOf i (run ++ [(owner, d)]) = othersOf i run ++ [d] := by
        simp [othersOf, mine]
      obtain ⟨notUsed, unseen⟩ := hidden run (owner, d) [] rfl mine
      have asked (o : O) (used : o ∈ d.uses) (present : o ∈ fireList start (run.map Prod.snd)) :
          o ∈ fireList start (othersOf i run) := by
        rw [← result] at present
        rcases mem_fire.mp present with ⟨old, _⟩ | fromPath
        · exact old
        · exact absurd used (Finset.disjoint_left.mp notUsed fromPath)
      have still : Enabled label (fireList start (othersOf i run)) d := by
        refine ⟨fun o inD => asked o (Finset.mem_union_left _ inD) (enabled.taken_subset inD),
          fun o inD => asked o (Finset.mem_union_right _ inD) (enabled.kept_subset inD),
          enabled.apart, newMade, fun q member => ?_⟩
        have holds := enabled.queries_hold q member
        rw [← result, q.holds_fire_iff_across label taken made] at holds
        have same : q.across label (composite label (stepsOf i run)) = q := by
          refine PredicateQuery.ext_seen rfl fun o => ?_
          rw [PredicateQuery.mem_across_seen]
          have nothing : ¬ ((o ∈ (composite label (stepsOf i run)).taken ∨
              o ∈ (composite label (stepsOf i run)).made) ∧ q.region (label o) = true) := by
            rintro ⟨written, inside⟩
            exact Finset.notMem_empty o
              (unseen q member ▸ mem_regionOf.mpr ⟨Commit.mem_writes.mpr written, inside⟩)
          simp [nothing]
        rwa [same] at holds
      have gone (o : O) := orderPath.notMem o
      rw [steps, rest, fireList_append, fireList_append]
      refine ⟨executable_snoc_iff.mpr ⟨others, still⟩, fun o inPath => ?_,
        Finset.disjoint_left.mpr fun o inPath present => ?_, ?_⟩
      · exact mem_fire.mpr (Or.inl ⟨taken inPath, ((gone o).1 inPath).1⟩)
      · rcases mem_fire.mp present with ⟨old, _⟩ | inD
        · exact Finset.disjoint_left.mp made inPath old
        · exact ((gone o).2 inD).2 inPath
      · change fire (fire (fireList start (othersOf i run)) d) _ = fire _ d
        rw [← result]
        ext o
        have := gone o
        have := notUsed.notMem_of_mem_left_finset (a := o)
        simp only [mem_fire, Commit.mem_uses] at *
        grind

/-- **The serial form of a run.** If the others saw nothing of the path and the path's loans hold at
the end, the others can run alone, the path after them as one block, and the end is the same. -/
theorem serial_run {label : O → R} {start : Finset O} {run : List (ι × Commit O R)} {i : ι}
    (ran : Executable label start (run.map Prod.snd))
    (fresh : GloballyFresh start (run.map Prod.snd)) (hidden : HiddenFromOthers label i run)
    (loans : Enabled label (fireList start (run.map Prod.snd))
      ((composite label (stepsOf i run)).loans label)) :
    Executable label start (othersOf i run ++ stepsOf i run) ∧
      fireList start (othersOf i run ++ stepsOf i run) = fireList start (run.map Prod.snd) := by
  obtain ⟨others, taken, made, result⟩ := others_then_composite run ran fresh hidden
  have h := (neverReused_of_executable ran fresh).sublist (stepsOf_sublist i run)
  have proper := composite_proper (label := label) h
  rw [← result, Commit.enabled_loans_iff] at loans
  have enabled : Enabled label (fireList start (othersOf i run))
      (composite label (stepsOf i run)) := by
    refine ⟨taken, fun o kept => ?_, proper.apart, made, fun q member => ?_⟩
    · rcases mem_fire.mp (loans.1 kept) with ⟨old, _⟩ | inMade
      · exact old
      · exact absurd kept ((proper.notMem o).2 inMade).2
    · have holds := loans.2 q member
      rwa [PredicateQuery.holds_fire_iff_across _ label taken made,
        PredicateQuery.across_across] at holds
  have new : Disjoint (madeOf (stepsOf i run)) (fireList start (othersOf i run)) :=
    Finset.disjoint_left.mpr fun o inPath present => by
      obtain ⟨c, member, inC⟩ := mem_madeOf.mp inPath
      rcases Finset.mem_union.mp (fireList_subset_union_madeOf _ _ present) with old | inOthers
      · exact Finset.disjoint_left.mp (fresh.1 c ((stepsOf_sublist i run).subset member)) inC old
      · obtain ⟨d, inRest, inD⟩ := mem_madeOf.mp inOthers
        obtain ⟨⟨owner, e⟩, inRun, rfl⟩ := List.mem_map.mp inRest
        obtain ⟨inRun, different⟩ := List.mem_filter.mp inRun
        have pairs : run.Pairwise fun x y => Disjoint x.2.made y.2.made :=
          (List.pairwise_map (f := Prod.snd) (R := fun c d : Commit O R => Disjoint c.made d.made)).mp
            fresh.2
        exact Finset.disjoint_left.mp (rel_of_mem_of_pairwise (fun apart => apart.symm) pairs
          (mem_stepsOf.mp member) inRun fun same =>
            of_decide_eq_true different (congrArg Prod.fst same).symm) inC inD
  have path := (enabled_composite_iff h (new.mono_left Finset.inter_subset_left)).mp enabled
  refine ⟨executable_append_iff.mpr ⟨others, path⟩, ?_⟩
  rw [fireList_append, ← fire_composite path, result]

end Owners

/-! ## Controls -/

namespace Controls

open Commit

/-- One tick of a clock: the time `a` is taken and the time `b` is made. -/
def tick (a b : ℕ) : Commit ℕ ℕ := ⟨{a}, ∅, {b}, []⟩

/-- **A store without the path need not exist.** The path made `0` and somebody took it. The path
borrowed nothing, so its loans hold; and no store leads by the path alone to the end of the run. -/
theorem no_store_without_the_path :
    Executable id ∅ [makeOne 0, (takeOne 0 : Commit ℕ ℕ)] ∧
      Enabled id (fireList ∅ [makeOne 0, (takeOne 0 : Commit ℕ ℕ)])
        ((composite id [(makeOne 0 : Commit ℕ ℕ)]).loans id) ∧
      ¬ ∃ before, Executable id before [(makeOne 0 : Commit ℕ ℕ)] ∧
        fireList before [(makeOne 0 : Commit ℕ ℕ)] =
          fireList ∅ [makeOne 0, (takeOne 0 : Commit ℕ ℕ)] := by
  refine ⟨by decide, by decide, fun ⟨before, _, same⟩ => ?_⟩
  have here : (0 : ℕ) ∈ fireList before [(makeOne 0 : Commit ℕ ℕ)] :=
    made_subset_fire (c := (makeOne 0 : Commit ℕ ℕ)) (Finset.mem_singleton_self 0)
  rw [same] at here
  exact absurd here (by decide)

/-- Somebody reads `0` and makes `1`. -/
def readsAndMakes : Commit ℕ ℕ := ⟨∅, {0}, {1}, []⟩

/-- **The store without the path need not be reached by the others.** The path makes `0`; another
step reads it and makes `1`. At the end the path is one block that starts from `{1}`. Without the
path nobody makes `1`. -/
theorem store_without_the_path_not_reached :
    Executable id ∅ [makeOne 0, readsAndMakes] ∧
      Executable id {1} [(makeOne 0 : Commit ℕ ℕ)] ∧
      fireList {1} [(makeOne 0 : Commit ℕ ℕ)] = fireList ∅ [makeOne 0, readsAndMakes] ∧
      ¬ Executable id ∅ [readsAndMakes] := by
  decide

/-- **What the path undid is not seen.** The first owner makes `0` and takes it again, and then the
second sees an empty store. No step of the first is independent of that query, but the composite of
both leaves nothing. So the second can run first. -/
theorem undone_before_the_look :
    HiddenFromOthers id 0 [(0, makeOne 0), (0, takeOne 0), (1, seesNothing)] ∧
      Executable id ∅ [seesNothing, makeOne 0, takeOne 0] := by
  refine ⟨fun earlier y later eq other => ?_, by decide⟩
  match earlier, eq with
  | [], eq => cases eq; exact absurd rfl other
  | [_], eq => cases eq; exact absurd rfl other
  | [_, _], eq => cases eq; decide
  | _ :: _ :: _ :: earlier, eq =>
    have := congrArg List.length eq
    simp at this

/-- **What the loans refuse, first case.** The path sees an empty store and makes `0`; then somebody
takes `0`. The loans hold right after the path and fail at the end. Yet a firing that has nothing to
do with the taker, here one that makes `9`, could take place before it. -/
theorem asked_then_made :
    Enabled id (fireList ∅ [seesNothing, makeOne 0])
        ((composite id [seesNothing, makeOne 0]).loans id) ∧
      ¬ Enabled id (fireList ∅ [seesNothing, makeOne 0, takeOne 0])
        ((composite id [seesNothing, makeOne 0]).loans id) ∧
      Executable id ∅ ([seesNothing, makeOne 0] ++ [makeOne 9] ++ [takeOne 0]) := by
  decide

/-- It sees that the store is `0` and nothing else. -/
def seesZero : Commit ℕ ℕ := ⟨∅, ∅, ∅, [⟨fun _ => true, {0}⟩]⟩

/-- **What the loans refuse, second case.** The path makes `0` and then looks: what it made is part of
what it saw. Then somebody takes `0`, and again a firing that makes `9` could take place before. -/
theorem made_then_seen :
    Enabled id (fireList ∅ [makeOne 0, seesZero])
        ((composite id [makeOne 0, seesZero]).loans id) ∧
      ¬ Enabled id (fireList ∅ [makeOne 0, seesZero, takeOne 0])
        ((composite id [makeOne 0, seesZero]).loans id) ∧
      Executable id ∅ ([makeOne 0, seesZero] ++ [makeOne 9] ++ [takeOne 0]) := by
  decide

/-- **Three ticks of one clock.** Three owners take the time and make the next, one after the other,
and then the first one fires and makes `9`. At the end its time is gone, so its path is no block
there. But its firing has nothing to do with the later ticks: path and firing are one step from the
start, and the other ticks follow to the same end. -/
theorem three_ticks :
    Executable id {0} ([tick 0 1] ++ [tick 1 2, tick 2 3] ++ [makeOne 9]) ∧
      ¬ (composite id [tick 0 1]).made ⊆ fireList {0} ([tick 0 1] ++ [tick 1 2, tick 2 3]) ∧
      (∀ c ∈ [tick 1 2, tick 2 3], TraceIndependent id c (makeOne 9)) ∧
      Enabled id {0} (composite id ([tick 0 1] ++ [makeOne 9])) ∧
      Executable id (fire {0} (composite id ([tick 0 1] ++ [makeOne 9]))) [tick 1 2, tick 2 3] ∧
      fireList (fire {0} (composite id ([tick 0 1] ++ [makeOne 9]))) [tick 1 2, tick 2 3] =
        fireList {0} ([tick 0 1] ++ [tick 1 2, tick 2 3] ++ [makeOne 9]) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  unfold TraceIndependent Independent Clash Spoils WritesInto Commit.uses
  decide

/-- **A run without a serial form.** The path of the first owner turns `0` into `1`, the second owner
turns `1` into `2`, and the firing of the first turns `2` into `3`. The three steps run in this order
and in no other, so path and firing never stand together. -/
theorem no_serial_form :
    Executable id {0} [tick 0 1, tick 1 2, tick 2 3] ∧
      ∀ order : List (Commit ℕ ℕ), order.Perm [tick 0 1, tick 1 2, tick 2 3] →
        Executable id {0} order → order = [tick 0 1, tick 1 2, tick 2 3] := by
  refine ⟨by decide, fun order same ran => ?_⟩
  obtain _ | ⟨a, rest⟩ := order
  · simpa using same.length_eq
  obtain ⟨first, ran⟩ := executable_cons_iff.mp ran
  have isFirst : a = tick 0 1 := by
    rcases (by simpa using same.subset List.mem_cons_self :
      a = tick 0 1 ∨ a = tick 1 2 ∨ a = tick 2 3) with rfl | rfl | rfl
    · rfl
    · exact absurd first (by decide)
    · exact absurd first (by decide)
  subst isFirst
  have same := same.cons_inv
  obtain _ | ⟨b, rest⟩ := rest
  · simpa using same.length_eq
  obtain ⟨second, ran⟩ := executable_cons_iff.mp ran
  have isSecond : b = tick 1 2 := by
    rcases (by simpa using same.subset List.mem_cons_self : b = tick 1 2 ∨ b = tick 2 3)
      with rfl | rfl
    · rfl
    · exact absurd second (by decide)
  subst isSecond
  rw [List.perm_singleton.mp same.cons_inv]

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
