module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ConditionValidity
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SearchAnswers
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.ReactiveTransitions
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Liveness.ParkedWakeups

/-!
# What a failed attempt relies on, and what wakes the transform

A waiting transform was tried and could not fire. Its conditions were asked one after the other, each perhaps with
several answers, and some of them wrote in the space; all this was given up with the attempt. Meanwhile others went on.
When has the transform to be tried again?

A failed attempt relies on **looks** at the space (`StoreHandler.Refutation`), in all its alternatives. A look relies on
two things (`Look`): some occurrences are there, and in some regions there is nothing else than what it saw. To search
for something in vain relies on the second. What stood in the way is the first. A question for an exact number relies on
both.

## Results

* **Waking** (`StoreHandler.Refutation.met_of_runs`): if the transform can fire now, then a step since one of these
  looks has met it (`Look.MetBy`): it has taken an occurrence that the look relied on, or made one in such a region. For
  each look and one step this is exact (`Look.holdsAt_fire_iff`). What the attempt took or made itself is no matter.
* **Each look counts from its own moment on**, and not from the end of the attempt
  (`Controls.tried_at_different_moments`).
* **Every failure relies on such looks** (`StoreHandler.Listing.exists_refutation_iff`), if for each request a list of
  all its replies can be found by looking.
* **The region index** of `ParkedWakeups` wakes the transform in time, if all that the looks rely on lies in its region
  (`StoreHandler.Refutation.region_woken`). For a transform that only searches for something it is enough to watch what
  is made (`StoreHandler.Refutation.woken_by_make`). An index that knows the looks wakes less often
  (`Controls.wakes_less_often`).

What an attempt has written is given up here. For transforms whose questions leave their changes in the space see
`GSLT.Coordination.InteractionLaws.HoldingAnew.MayRest`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra

universe u v w x y

/-! ## Looks at the space -/

section Looks

variable {O : Type u} [DecidableEq O] {R : Type v} {label : O → R}

/-- **What a program relies on when it has looked at the space**, after the steps `own` that it had made itself by then:
the occurrences `there` are there, and in each of the regions there is nothing else than what it saw. -/
structure Look (O : Type u) (R : Type v) where
  own : List (Commit O R)
  there : Finset O
  nothingElse : List (PredicateQuery O R)

namespace Look

/-- One can rely on it in a space, after the same steps. -/
def HoldsAt (label : O → R) (space : Finset O) (w : Look O R) : Prop :=
  w.there ⊆ fireList space w.own ∧
    ∀ q ∈ w.nothingElse, regionOf label (fireList space w.own) q.region ⊆ q.seen

/-- A step of others **meets** a look if it takes one of these occurrences, and the program had not made it itself, or
if it makes one in such a region. -/
def MetBy (label : O → R) (w : Look O R) (d : Commit O R) : Prop :=
  (∃ o ∈ d.taken, o ∈ w.there ∧ o ∉ madeOf w.own) ∨ ∃ q ∈ w.nothingElse, ∃ o ∈ d.made, q.region (label o) = true

instance (label : O → R) (space : Finset O) (w : Look O R) : Decidable (w.HoldsAt label space) := by
  unfold HoldsAt
  infer_instance

instance (label : O → R) (w : Look O R) (d : Commit O R) : Decidable (w.MetBy label d) := by
  unfold MetBy
  infer_instance

/-- The same look, with one more step before it. -/
def after (d : Commit O R) (w : Look O R) : Look O R := { w with own := d :: w.own }

/-- Whether an occurrence is there after some steps does not depend on the space, if one of them made it. -/
private theorem mem_fireList_of {own : List (Commit O R)} {o : O} :
    ∀ {space other : Finset O}, o ∈ fireList space own → (o ∈ madeOf own ∨ (o ∈ space → o ∈ other)) →
      o ∈ fireList other own := by
  induction own with
  | nil => exact fun here or => (or.resolve_left (Finset.notMem_empty o)) here
  | cons c rest ih =>
    intro space other here or
    refine ih (space := fire space c) here ?_
    by_cases later : o ∈ madeOf rest
    · exact .inl later
    · refine .inr fun before => mem_fire.mpr ?_
      by_cases made : o ∈ c.made
      · exact .inr made
      · obtain ⟨there, untaken⟩ := (mem_fire.mp before).resolve_right made
        refine .inl ⟨(or.resolve_left fun member => ?_) there, untaken⟩
        obtain ⟨d, inPath, inD⟩ := mem_madeOf.mp member
        rcases List.mem_cons.mp inPath with rfl | inRest
        · exact made inD
        · exact later (mem_madeOf.mpr ⟨d, inRest, inD⟩)

private theorem mem_fireList_of_untaken {path : List (Commit O R)} {o : O} (untaken : ∀ d ∈ path, o ∉ d.taken) :
    ∀ {space : Finset O}, o ∈ space → o ∈ fireList space path := by
  induction path with
  | nil => exact id
  | cons d rest ih =>
    exact fun here => ih (fun e member => untaken e (List.mem_cons_of_mem _ member))
      (mem_fire.mpr (.inl ⟨here, untaken d List.mem_cons_self⟩))

/-- The less there is in a region, the less there is after some steps. -/
private theorem regionOf_fireList_mono {region : R → Bool} (own : List (Commit O R)) :
    ∀ {space other : Finset O}, regionOf label space region ⊆ regionOf label other region →
      regionOf label (fireList space own) region ⊆ regionOf label (fireList other own) region := by
  induction own with
  | nil => exact id
  | cons c rest ih =>
    refine fun less => ih ?_
    rw [regionOf_fire, regionOf_fire]
    exact Finset.union_subset_union_left (Finset.sdiff_subset_sdiff less subset_rfl)

/-- **One can rely on a look until a step meets it.** -/
theorem holdsAt_of_unmet {w : Look O R} {space : Finset O} {since : List (Commit O R)} (held : w.HoldsAt label space)
    (unmet : ∀ d ∈ since, ¬ w.MetBy label d) : w.HoldsAt label (fireList space since) := by
  refine ⟨fun o relied => mem_fireList_of (held.1 relied) ((em (o ∈ madeOf w.own)).imp_right fun others =>
    mem_fireList_of_untaken fun d member taken => unmet d member (.inl ⟨o, taken, relied, others⟩)),
    fun q asked => (regionOf_fireList_mono w.own (regionOf_fireList_subset_of_no_make (fun d member o made => ?_)
      space)).trans (held.2 q asked)⟩
  by_contra inside
  exact unmet d member (.inr ⟨q, asked, o, made, by simpa using inside⟩)

/-- What a path takes was there at its start, or is made on it. -/
private theorem mem_or_made_of_taken {path : List (Commit O R)} {space : Finset O} {o : O}
    (ran : Executable label space path) (taken : o ∈ takenOf path) : o ∈ space ∨ o ∈ madeOf path := by
  induction ran with
  | nil => exact absurd taken (Finset.notMem_empty o)
  | @cons space c rest enabled _ ih =>
    obtain ⟨d, member, inD⟩ := mem_takenOf.mp taken
    rcases List.mem_cons.mp member with rfl | later
    · exact .inl (enabled.taken_subset inD)
    · rcases ih (mem_takenOf.mpr ⟨d, later, inD⟩) with here | made
      · rcases mem_fire.mp here with ⟨before, _⟩ | made
        · exact .inl before
        · exact .inr (mem_madeOf.mpr ⟨c, List.mem_cons_self, made⟩)
      · obtain ⟨e, inRest, inE⟩ := mem_madeOf.mp made
        exact .inr (mem_madeOf.mpr ⟨e, List.mem_cons_of_mem _ inRest, inE⟩)

/-- **For one step this is exact**: one can rely on the look again exactly when the step does not meet it. What the look
saw was there, and the step makes something new. -/
theorem holdsAt_fire_iff {w : Look O R} {space : Finset O} {d : Commit O R} (held : w.HoldsAt label space)
    (seen : ∀ q ∈ w.nothingElse, q.seen ⊆ fireList space w.own) (ran : Executable label space w.own)
    (step : Enabled label space d) (new : Disjoint d.made (madeOf w.own)) :
    w.HoldsAt label (fire space d) ↔ ¬ w.MetBy label d := by
  refine ⟨?_, fun unmet =>
    w.holdsAt_of_unmet (since := [d]) held fun e member => by rwa [List.mem_singleton.mp member]⟩
  rintro holds (⟨o, taken, relied, others⟩ | ⟨q, asked, o, made, inside⟩)
  · rcases mem_fire.mp ((Finset.mem_union.mp (fireList_subset_union_madeOf _ _ (holds.1 relied))).resolve_right
      others) with ⟨_, untaken⟩ | made
    · exact untaken taken
    · exact Finset.disjoint_left.mp step.fresh made (step.taken_subset taken)
  · have absent : o ∉ space ∧ o ∉ madeOf w.own :=
      ⟨Finset.disjoint_left.mp step.fresh made, Finset.disjoint_left.mp new made⟩
    have there : o ∈ fireList (fire space d) w.own := mem_fireList_of_untaken
      (fun e member taken => (mem_or_made_of_taken ran (mem_takenOf.mpr ⟨e, member, taken⟩)).elim absent.1 absent.2)
      (mem_fire.mpr (.inr made))
    have before := seen q asked (holds.2 q asked (mem_regionOf.mpr ⟨there, inside⟩))
    exact (Finset.mem_union.mp (fireList_subset_union_madeOf _ _ before)).elim absent.1 absent.2

/-- What one can rely on after a step that only reads: what it kept or saw is there, and nothing else is in its
regions. -/
def ofStep (c : Commit O R) : Look O R := ⟨[], c.kept ∪ seenOf c.queries, c.queries⟩

theorem holdsAt_ofStep_iff {c : Commit O R} (reads : c.ReadOnly)
    (inside : ∀ q ∈ c.queries, ∀ o ∈ q.seen, q.region (label o) = true) {space : Finset O} :
    (ofStep c).HoldsAt label space ↔ Enabled label space c := by
  constructor
  · rintro ⟨there, nothing⟩
    refine ⟨by rw [reads.taken]; exact Finset.empty_subset _, Finset.union_subset_left there,
      by rw [reads.taken]; exact Finset.disjoint_empty_left _, by rw [reads.made]; exact Finset.disjoint_empty_left _,
      fun q asked => (nothing q asked).antisymm fun o seen => mem_regionOf.mpr ⟨?_, inside q asked o seen⟩⟩
    exact there (Finset.mem_union_right _ (mem_seenOf.mpr ⟨q, asked, seen⟩))
  · exact fun enabled => ⟨Finset.union_subset enabled.kept_subset enabled.seenOf_subset,
      fun q asked => (enabled.queries_hold q asked).subset⟩

omit [DecidableEq O] in
/-- What a query has seen lies in its region. -/
theorem inside_of_enabled {c : Commit O R} {space : Finset O} (enabled : Enabled label space c) :
    ∀ q ∈ c.queries, ∀ o ∈ q.seen, q.region (label o) = true := fun q asked o seen => by
  have whole : regionOf label space q.region = q.seen := enabled.queries_hold q asked
  rw [← whole] at seen
  exact (mem_regionOf.mp seen).2

end Look

end Looks

/-! ## Attempts -/

namespace StoreHandler

variable {O : Type u} [DecidableEq O] {L : Type v} {Q : Type w} {R : Q → Type x} {A : Type y}
  {H : StoreHandler O L R} {space : Finset O} {p : Computation Q R A} {xs : Transcript R} {a : A}

/-- **What a failed attempt relies on**: looks at the space. For each request the looks `here` have shown that no
replies but `rs` are offered. After each of these the rest of the program has no answer either, by looks after the step
of this reply. The steps are given up with the attempt. -/
inductive Refutation (H : StoreHandler O L R) : Computation Q R A → List (Look O L) → Prop
  | ask {q : Q} {k : R q → Computation Q R A} {here : List (Look O L)} (rs : List (R q))
      (looks : R q → List (Look O L))
      (all : ∀ space r, (∀ w ∈ here, w.HoldsAt H.label space) → H.Offered space q r → r ∈ rs)
      (each : ∀ r ∈ rs, Refutation H (k r) (looks r)) :
      Refutation H (perform q k) (here ++ rs.flatMap fun r => (looks r).map (Look.after (H.step q r)))

variable {ws : List (Look O L)}

/-- **It is enough**: where one can rely on all its looks, the program has no answer. -/
theorem Refutation.no_answer (refutation : H.Refutation p ws) (there : ∀ w ∈ ws, w.HoldsAt H.label space) :
    ∀ xs a, ¬ H.Runs space p xs a := by
  induction refutation generalizing space with
  | @ask q k here rs looks all each ih =>
    rintro xs a run
    obtain ⟨r, ys, rfl, may, step, rest⟩ := H.runs_perform.mp run
    have inList := all space r (fun w member => there w (List.mem_append_left _ member)) ⟨may, step⟩
    exact ih r inList (fun w member => there (w.after (H.step q r)) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r, inList, List.mem_map.mpr ⟨w, member, rfl⟩⟩))) ys a rest

/-- **Waking.** A transform was tried and could not fire. Its looks were made at different moments: `before w` is the
space that the others had left when it looked, and `since w` is what they have done since then. If the transform can
fire now, then one of these steps has met this look. -/
theorem Refutation.met_of_runs {now : Finset O} (refutation : H.Refutation p ws) (before : Look O L → Finset O)
    (since : Look O L → List (Commit O L)) (held : ∀ w ∈ ws, w.HoldsAt H.label (before w))
    (present : ∀ w ∈ ws, fireList (before w) (since w) = now) (fires : H.Runs now p xs a) :
    ∃ w ∈ ws, ∃ d ∈ since w, w.MetBy H.label d := by
  by_contra! unmet
  exact refutation.no_answer (fun w member =>
    present w member ▸ Look.holdsAt_of_unmet (held w member) (unmet w member)) xs a fires

/-- **The region index wakes the transform in time**, if all that the looks rely on lies in the region of the transform,
and the index knows of the transform when it looks. -/
theorem Refutation.region_woken {parked : Liveness.Parked O L} {now : Finset O} (refutation : H.Refutation p ws)
    (before : Look O L → Finset O) (since : Look O L → List (Commit O L))
    (held : ∀ w ∈ ws, w.HoldsAt H.label (before w)) (present : ∀ w ∈ ws, fireList (before w) (since w) = now)
    (relied : ∀ w ∈ ws, ∀ o ∈ w.there, o ∉ madeOf w.own → parked.region (H.label o) = true)
    (asked : ∀ w ∈ ws, ∀ q ∈ w.nothingElse, ∀ r, q.region r = true → parked.region r = true)
    (fires : H.Runs now p xs a) : ∃ w ∈ ws, ∃ d ∈ since w, Liveness.regionIndex H.label parked d := by
  obtain ⟨w, look, d, later, ⟨o, taken, there, others⟩ | ⟨q, inLook, o, made, inside⟩⟩ :=
    refutation.met_of_runs before since held present fires
  · exact ⟨w, look, d, later, o, Finset.mem_union_left _ taken, relied w look o there others⟩
  · exact ⟨w, look, d, later, o, Finset.mem_union_right _ made, asked w look q inLook _ inside⟩

/-- **What is made is enough to wake it**, if no look relies on anything being there, except what the attempt had made
itself. So it is with a transform that only searches for something. -/
theorem Refutation.woken_by_make {parked : Liveness.Parked O L} {now : Finset O} (refutation : H.Refutation p ws)
    (before : Look O L → Finset O) (since : Look O L → List (Commit O L))
    (held : ∀ w ∈ ws, w.HoldsAt H.label (before w)) (present : ∀ w ∈ ws, fireList (before w) (since w) = now)
    (searches : ∀ w ∈ ws, w.there ⊆ madeOf w.own)
    (asked : ∀ w ∈ ws, ∀ q ∈ w.nothingElse, ∀ r, q.region r = true → parked.region r = true)
    (fires : H.Runs now p xs a) : ∃ w ∈ ws, ∃ d ∈ since w, Liveness.makesIndex H.label parked d := by
  obtain ⟨w, look, d, later, ⟨o, _, there, others⟩ | ⟨q, inLook, o, made, inside⟩⟩ :=
    refutation.met_of_runs before since held present fires
  · exact absurd (searches w look there) others
  · exact ⟨w, look, d, later, o, made, asked w look q inLook _ inside⟩

/-- **Every failure relies on looks**, if each request has a list of its replies in each space. -/
theorem Listing.exists_refutation_iff {earlier : ∀ q, R q → R q → Prop} (E : H.Listing earlier) (total : E.Total) :
    (∃ ws, H.Refutation p ws ∧ ∀ w ∈ ws, w.HoldsAt H.label space) ↔ ∀ xs a, ¬ H.Runs space p xs a := by
  refine ⟨fun ⟨_, refutation, there⟩ => refutation.no_answer there, ?_⟩
  induction p using program_induction generalizing space with
  | answer a => exact fun fails => absurd (H.runs_pure.mpr ⟨rfl, rfl⟩) (fails [] a)
  | request q k ih =>
    intro fails
    obtain ⟨rs, allowed, enabled⟩ := total space q
    have each (r : R q) (inList : r ∈ rs) :
        ∃ ws, H.Refutation (k r) ws ∧ ∀ w ∈ ws, w.HoldsAt H.label (fire space (H.step q r)) := by
      obtain ⟨may, step⟩ := (E.complete space q rs allowed enabled r).mp inList
      exact ih r fun ys a rest => fails _ a (H.runs_perform.mpr ⟨r, ys, rfl, may, step, rest⟩)
    have exact_look (other : Finset O) : (Look.ofStep (E.step q rs)).HoldsAt H.label other ↔
        Enabled H.label other (E.step q rs) :=
      Look.holdsAt_ofStep_iff (E.reads q rs allowed) (Look.inside_of_enabled enabled)
    choose! looks found using each
    refine ⟨_, .ask (here := [Look.ofStep (E.step q rs)]) rs looks (fun other r there offered =>
      (E.complete other q rs allowed ((exact_look other).mp (there _ (List.mem_singleton_self _))) r).mpr offered)
      fun r inList => (found r inList).1, fun w member => ?_⟩
    rcases List.mem_append.mp member with first | later
    · rw [List.mem_singleton.mp first]
      exact (exact_look space).mpr enabled
    · obtain ⟨r, inList, inLooks⟩ := List.mem_flatMap.mp later
      obtain ⟨v, here, rfl⟩ := List.mem_map.mp inLooks
      exact (found r inList).2 v here

end StoreHandler

/-! ## Examples -/

namespace Controls

open Commit

/-- The reply to `none` is an odd number. The reply to `some n` only confirms. -/
abbrev Reply : Option ℕ → Type
  | none => ℕ
  | some _ => PUnit

/-- Two kinds of requests: `none` takes an odd number, and `some n` makes the number `n`. -/
def notes : StoreHandler ℕ ℕ Reply where
  label := id
  allow
    | none, n => odd n = true
    | some _, _ => True
  step
    | none, n => takes n
    | some n, _ => makes n

/-- Smaller numbers are tried first. -/
def smaller : ∀ q, Reply q → Reply q → Prop
  | none, n, m => n < m
  | some _, _, _ => False

/-- All replies of a request: the odd numbers that are there, or whether the number `n` can be made. -/
def listNotes : notes.Listing smaller where
  allow
    | none, os => (∀ o ∈ os, odd o = true) ∧ os.Pairwise (· < ·)
    | some _, us => us = [] ∨ us = [⟨⟩]
  step
    | none, os => ⟨∅, ∅, ∅, [⟨odd, os.toFinset⟩]⟩
    | some n, [] => keepOne n
    | some n, _ :: _ => ⟨∅, ∅, ∅, [⟨fun m => m == n, ∅⟩]⟩
  reads
    | none, _, _ => ⟨rfl, rfl⟩
    | some _, [], _ => ⟨rfl, rfl⟩
    | some _, _ :: _, _ => ⟨rfl, rfl⟩
  complete := by
    rintro space (_ | n) rs allowed enabled r
    · have whole : regionOf id space odd = rs.toFinset := enabled.queries_hold ⟨odd, rs.toFinset⟩ (by simp)
      have member : r ∈ rs ↔ r ∈ regionOf id space odd := by rw [whole, List.mem_toFinset]
      rw [member, mem_regionOf]
      exact ⟨fun ⟨there, isOdd⟩ => ⟨isOdd, by constructor <;> simp [notes, takeOne, there]⟩,
        fun ⟨isOdd, enabled⟩ => ⟨enabled.taken_subset (by simp [notes, takeOne]), isOdd⟩⟩
    · rcases allowed with rfl | rfl
      · have there : n ∈ space := enabled.kept_subset (by simp [keepOne])
        exact ⟨fun impossible => absurd impossible List.not_mem_nil,
          fun ⟨_, enabled⟩ => absurd there (Finset.disjoint_left.mp enabled.fresh (by simp [notes, makeOne]))⟩
      · have absent : regionOf id space (fun m => m == n) = ∅ :=
          enabled.queries_hold ⟨fun m => m == n, ∅⟩ (by simp)
        have new : n ∉ space := fun there =>
          Finset.notMem_empty n (absent ▸ mem_regionOf.mpr ⟨there, by simp⟩)
        exact ⟨fun _ => ⟨trivial, by constructor <;> simp [notes, makeOne, new]⟩,
          fun _ => List.mem_singleton_self _⟩
  sorted
    | none, _, allowed => allowed.2
    | some _, _, allowed => by rcases allowed with rfl | rfl <;> simp

/-- So every failure of a transform with these requests relies on looks (`StoreHandler.Listing.exists_refutation_iff`).
-/
theorem listNotes_total : listNotes.Total := by
  rintro space (_ | n)
  · refine ⟨(regionOf id space odd).sort (· ≤ ·), ⟨fun o member => ?_, ?_⟩, ?_⟩
    · exact (mem_regionOf.mp ((Finset.mem_sort _).mp member)).2
    · exact Finset.sortedLT_sort _ |>.pairwise
    · constructor <;> simp [listNotes, PredicateQuery.Holds, notes]
  · by_cases there : n ∈ space
    · exact ⟨[], .inl rfl, by constructor <;> simp [listNotes, notes, keepOne, there]⟩
    · refine ⟨[⟨⟩], .inr rfl, ?_⟩
      constructor <;> simp [listNotes, notes, PredicateQuery.Holds, regionOf, there]

/-- The transform makes the note `4`, then takes an odd number, which is its answer. -/
def noteThenTake : Computation (Option ℕ) Reply ℕ :=
  perform (some 4) fun _ => perform none pure

/-- With its own `4` there, it found no odd number. For its first condition there is nothing to rely on: it has one
reply at most. -/
def noteLooks : List (Look ℕ ℕ) := [⟨[makes 4], ∅, [⟨odd, ∅⟩]⟩]

/-- **A transform that waits.** At `{2}` it cannot fire, since there is no odd number. When somebody makes `6` and takes
`2`, it still cannot fire. When somebody makes `7`, this meets what it relied on, and it can. -/
theorem waits_for_an_odd_number :
    notes.Refutation noteThenTake noteLooks ∧ (∀ w ∈ noteLooks, w.HoldsAt id {2}) ∧
      (∀ w ∈ noteLooks, ∀ d ∈ [makes 6, takes 2], ¬ w.MetBy id d) ∧
      (∀ xs a, ¬ notes.Runs (fireList {2} [makes 6, takes 2]) noteThenTake xs a) ∧
      (∃ w ∈ noteLooks, w.MetBy id (makes 7)) ∧
      notes.Runs (fireList {2} [makes 7]) noteThenTake [⟨some 4, ⟨⟩⟩, ⟨none, (7 : ℕ)⟩] 7 := by
  have refutation : notes.Refutation noteThenTake noteLooks :=
    .ask (q := some 4) (here := []) [⟨⟩] (fun _ => [⟨[], ∅, [⟨odd, ∅⟩]⟩])
      (fun _ _ _ _ => List.mem_singleton_self _) fun _ _ =>
      .ask (q := none) (here := [⟨[], ∅, [⟨odd, ∅⟩]⟩]) [] (fun _ => [])
        (fun space (n : ℕ) there offered => absurd ((there _ (List.mem_singleton_self _)).2 _
          (List.mem_singleton_self _) (mem_regionOf.mpr ⟨offered.2.taken_subset (Finset.mem_singleton_self n),
            offered.1⟩)) (Finset.notMem_empty n)) (by simp)
  have there : ∀ w ∈ noteLooks, w.HoldsAt id {2} := by decide +kernel
  have unmet : ∀ w ∈ noteLooks, ∀ d ∈ [makes 6, takes 2], ¬ w.MetBy id d := by decide +kernel
  refine ⟨refutation, there, unmet, fun xs a fires => ?_, by decide +kernel, ?_⟩
  · obtain ⟨w, look, d, later, met⟩ :=
      refutation.met_of_runs (fun _ => {2}) (fun _ => [makes 6, takes 2]) there (fun _ _ => rfl) fires
    exact unmet w look d later met
  · exact notes.runs_perform.mpr ⟨⟨⟩, _, rfl, trivial, by decide +kernel,
      notes.runs_perform.mpr ⟨(7 : ℕ), _, rfl, show odd 7 = true by decide, by decide +kernel,
        notes.runs_pure.mpr ⟨rfl, rfl⟩⟩⟩

/-- The transform takes an odd number and makes the next one, which must not be there yet. -/
def raise : Computation (Option ℕ) Reply ℕ :=
  perform none fun (n : ℕ) => perform (some (n + 1)) fun _ => pure n

/-- There are no other odd numbers than `1` and `3`. -/
def onlyOneAndThree : Look ℕ ℕ := ⟨[], ∅, [⟨odd, {1, 3}⟩]⟩

/-- With `n` taken, the next number is there. -/
def nextIsThere (n : ℕ) : Look ℕ ℕ := ⟨[takes n], {n + 1}, []⟩

/-- **Tried at different moments.** At `{1, 2, 3, 4}` the transform tries `1` in vain. Then somebody takes `2`. Then it
tries `3` in vain, and the attempt is over. Now it can fire with `1`. Only the look for `1` tells so, and only if it is
watched from its own moment on: since the end of the attempt nothing has happened, and the last look is not met. On the
other hand, to take `3` meets nothing: that only leaves the transform with less to try. -/
theorem tried_at_different_moments :
    notes.Refutation raise [onlyOneAndThree, nextIsThere 1, nextIsThere 3] ∧
      onlyOneAndThree.HoldsAt id {1, 2, 3, 4} ∧ (nextIsThere 1).HoldsAt id {1, 2, 3, 4} ∧
      (nextIsThere 3).HoldsAt id (fireList {1, 2, 3, 4} [takes 2]) ∧
      notes.Runs (fireList {1, 2, 3, 4} [takes 2]) raise [⟨none, (1 : ℕ)⟩, ⟨some 2, ⟨⟩⟩] 1 ∧
      (nextIsThere 1).MetBy id (takes 2) ∧ ¬ (nextIsThere 3).MetBy id (takes 2) ∧
      ∀ w ∈ [onlyOneAndThree, nextIsThere 1, nextIsThere 3], ¬ w.MetBy id (takes 3) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · exact StoreHandler.Refutation.ask (H := notes) (q := none) (here := [onlyOneAndThree]) [(1 : ℕ), (3 : ℕ)]
      (fun n : ℕ => [⟨[], {n + 1}, []⟩])
      (fun space (n : ℕ) there offered => by
        have seen := (there _ (List.mem_singleton_self _)).2 _ (List.mem_singleton_self _)
          (mem_regionOf.mpr ⟨offered.2.taken_subset (Finset.mem_singleton_self n), offered.1⟩)
        simpa using seen) fun (n : ℕ) _ =>
      StoreHandler.Refutation.ask (H := notes) (q := some (n + 1)) (here := [⟨[], {n + 1}, []⟩]) [] (fun _ => [])
        (fun space _ there offered => absurd ((there _ (List.mem_singleton_self _)).1 (Finset.mem_singleton_self _))
          (Finset.disjoint_left.mp offered.2.fresh (Finset.mem_singleton_self (n + 1)))) (by simp)
  · exact notes.runs_perform.mpr ⟨(1 : ℕ), _, rfl, show odd 1 = true by decide, by decide +kernel,
      notes.runs_perform.mpr ⟨⟨⟩, _, rfl, trivial, by decide +kernel, notes.runs_pure.mpr ⟨rfl, rfl⟩⟩⟩

/-- A transform that needs an odd number, and then a number above `100`. -/
def oddThenLarge : Liveness.Parked ℕ ℕ := ⟨∅, fun n => odd n || decide (100 < n), false⟩

/-- **An index that knows what was relied on wakes less often.** The transform found no odd number, and so it did not
search for the other one. To make `200` is a write in its region, but does not meet its look. -/
theorem wakes_less_often :
    Liveness.regionIndex id oddThenLarge (makes 200) ∧ ¬ Look.MetBy id ⟨[], ∅, [⟨odd, ∅⟩]⟩ (makes 200) ∧
      Liveness.regionIndex id oddThenLarge (makes 7) ∧ Look.MetBy id ⟨[], ∅, [⟨odd, ∅⟩]⟩ (makes 7) :=
  ⟨⟨200, by simp [makes, makeOne], by decide⟩, by decide +kernel, ⟨7, by simp [makes, makeOne], by decide⟩,
    by decide +kernel⟩

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
