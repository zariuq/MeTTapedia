module

public import Mettapedia.GSLT.Coordination.InteractionLaws.TakenOnce

/-!
# What a step needs, and what it leaves

A step needs what it takes and what it reads. What follows is about one thing and all the steps that need it.

* **All or nothing** (`Finds.all_there`, `Finds.waits`). A step that needs several things has them all, or it isn't
  made. A join that lacks one of its messages takes none of the others.
* **One thing, one use** (`Finds.one_use`). A thing that is there once serves one take, and no read beside it: two
  patterns of a receiver do not take the same message, and none reads what another takes. Whether two reads may share
  a thing is a choice: they may not under `FindsEach` (`FindsEach.reads_apart`), and may under `Finds`.
* **A read leaves what it reads** (`read_stays`). After a take nobody uses the thing any more, before it any number
  may read it (`Spends.no_use_after_take`, from the bound `Spends.room`). What isn't there and isn't made, nobody uses
  (`Spends.unused`).
* **Who can still do what** (`enabled_after`, `Open.still_possible`). A rule is possible after a run if the run left
  enough of what it needs and brought nothing it excludes; for firings on a bag exactly then
  (`Exact.enabled_after_iff`). So whoever waits is in nobody's way: a rule that was ready and is no longer possible was
  overtaken by a step that took one of its needs (`Open.overtaken`), and not by a join that waits or by a reader
  (`Open.after_reader`).
* **The alternative that is there** (`only_alternative`). If of the alternatives of a choice only one has what it needs,
  then that one is possible and no other. For this the system must answer, but it need not be open.

A join must be one step. Two receivers that collect the same two messages one after the other, in opposite order, can
block each other for ever; as joins they cannot (`Controls.grabbing_blocks`, `Controls.joins_do_not_block`).

Reads that leave the item are those of U. Montanari and F. Rossi, *Contextual nets*, Acta Informatica 32, 1995; two
heads of a rule that match different constraints, see T. Frühwirth, *Theory and practice of Constraint Handling Rules*,
Journal of Logic Programming 37, 1998. Joins that take all their messages in one step are those of C. Fournet and
G. Gonthier, *The reflexive chemical abstract machine and the join-calculus*, POPL 1996.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

namespace Interaction

variable {State : Type u} {Thing : Type v} [DecidableEq Thing] {S : Interaction State Thing}

/-- The steps of the interaction are steps of these rules. -/
def Follows (S : Interaction State Thing) (rules : Rule Thing → Prop) : Prop :=
  ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t → rules ρ

omit [DecidableEq Thing] in
theorem Follows.run {rules : Rule Thing → Prop} (follows : S.Follows rules) {s t : State} {steps : List (Rule Thing)}
    (run : S.Run s steps t) : ∀ ρ ∈ steps, rules ρ := fun _ member =>
  let ⟨_, _, step⟩ := run.step_of_mem member
  follows step

theorem ofRules_follows (rules : Rule Thing → Prop) : (ofRules rules).Follows rules := fun _ _ _ step => step.1

/-! ## One step -/

/-- **All or nothing**: each thing that a step needs is there. -/
theorem Finds.all_there (finds : S.Finds) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t) {x : Thing}
    (need : x ∈ ρ.redex) : x ∈ S.holds s := by
  obtain ⟨takes, reads⟩ := finds step
  rcases Multiset.mem_add.mp need with take | read
  · exact Multiset.mem_of_le takes take
  · exact Multiset.mem_of_le (Multiset.sub_le_self _ _) (reads x read)

/-- **Whoever lacks one of the things it needs waits**, and so takes none of the others. -/
theorem Finds.waits (finds : S.Finds) {s : State} {ρ : Rule Thing} {x : Thing} (need : x ∈ ρ.redex)
    (missing : x ∉ S.holds s) : ∀ t, ¬ S.Step s ρ t := fun _ step => missing (finds.all_there step need)

/-- What a step uses of a thing: as many as it takes, and one more if it also reads it. -/
def uses (ρ : Rule Thing) (x : Thing) : ℕ := ρ.take.count x + if x ∈ ρ.keep then 1 else 0

theorem uses_pos_iff {ρ : Rule Thing} {x : Thing} : 0 < uses ρ x ↔ x ∈ ρ.redex := by
  rw [Rule.redex, Multiset.mem_add, uses, ← Multiset.count_pos (s := ρ.take)]
  split <;> simp_all

/-- **One thing, one use**: a step uses no more of a thing than is there. -/
theorem Finds.one_use (finds : S.Finds) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t) (x : Thing) :
    uses ρ x ≤ (S.holds s).count x := by
  obtain ⟨takes, reads⟩ := finds step
  have fits := Multiset.count_le_of_le x takes
  unfold uses
  split
  case isTrue read =>
    have beside := Multiset.count_pos.mpr (reads x read)
    rw [Multiset.count_sub] at beside
    omega
  case isFalse => omega

/-- A thing that is there once is not taken twice by one step, nor read beside the take. -/
theorem Finds.not_used_twice (finds : S.Finds) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t) {x : Thing}
    (one : (S.holds s).count x ≤ 1) : ρ.take.count x ≤ 1 ∧ ¬ (x ∈ ρ.take ∧ x ∈ ρ.keep) := by
  have few := finds.one_use step x
  unfold uses at few
  refine ⟨by omega, fun ⟨taken, read⟩ => ?_⟩
  have := Multiset.count_pos.mpr taken
  rw [ite_eq_left read] at few
  omega

/-- **Where each read finds a thing of its own**, a step reads and takes no more of a thing than is there. -/
theorem FindsEach.reads_apart (each : S.FindsEach) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t) (x : Thing) :
    ρ.take.count x + ρ.keep.count x ≤ (S.holds s).count x := by
  simpa only [Rule.redex, Multiset.count_add] using Multiset.count_le_of_le x (each step)

/-- **A read leaves what it reads.** It must be there beside what is taken, and what is not taken must stay. -/
theorem read_stays (finds : S.Finds) {x : Thing} (leaves : S.Leaves (x = ·)) {s t : State} {ρ : Rule Thing}
    (step : S.Step s ρ t) (read : x ∈ ρ.keep) : x ∈ S.holds t := by
  have there := finds.one_use step x
  have kept : (S.holds s).count x + ρ.make.count x ≤ (S.holds t).count x + ρ.take.count x := leaves step
  rw [uses, ite_eq_left read] at there
  exact Multiset.count_pos.mp (by omega)

/-! ## A run -/

/-- **Room for each use**: what a step uses of a thing, and what the steps before it took, is at most what was there at
the start and what those steps made. -/
theorem Spends.room {x : Thing} (spends : S.Spends (x = ·)) (finds : S.Finds) {s t : State}
    {before after : List (Rule Thing)} {ρ : Rule Thing} (run : S.Run s (before ++ ρ :: after) t) :
    taken (x = ·) before + uses ρ x ≤ (S.holds s).count x + made (x = ·) before := by
  obtain ⟨m, first, rest⟩ := Run.append_iff.mp run
  obtain ⟨_, step, _⟩ := Run.cons_iff.mp rest
  have spent : (S.holds m).count x + taken (x = ·) before ≤ (S.holds s).count x + made (x = ·) before :=
    spends.run first
  have := finds.one_use step x
  omega

/-- **After a take nobody uses the thing any more**: neither takes it nor reads it. It was there once and isn't made
again. -/
theorem Spends.no_use_after_take {x : Thing} (spends : S.Spends (x = ·)) (finds : S.Finds) {s t : State}
    {steps : List (Rule Thing)} (run : S.Run s steps t) (one : (S.holds s).count x ≤ 1)
    (notAgain : ∀ ρ ∈ steps, x ∉ ρ.make) : steps.Pairwise fun ρ ρ' => x ∈ ρ.take → x ∉ ρ'.redex := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj less takes needs
  have split : steps = steps.take j ++ steps[j] :: steps.drop (j + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have room := spends.room finds (split ▸ run)
  have nothing : made (x = ·) (steps.take j) = 0 := made_eq_zero_iff.mpr fun ρ member makes =>
    notAgain ρ (List.mem_of_mem_take member) (makes_eq_iff.mp makes)
  have earlier : steps[i] ∈ steps.take j := List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
  have took : 0 < (steps[i]).take.countP (x = ·) := take_count_pos_iff.mpr (takes_eq_iff.mpr takes)
  have := take_count_le_taken (p := (x = ·)) earlier
  have := uses_pos_iff.mpr needs
  omega

/-- **What isn't there and isn't made, nobody uses.** -/
theorem Spends.unused {p : Thing → Prop} [DecidablePred p] (spends : ∀ x, p x → S.Spends (x = ·)) (finds : S.Finds)
    {s t : State} {steps : List (Rule Thing)} (run : S.Run s steps t) (absent : ∀ x ∈ S.holds s, ¬ p x)
    (unmade : ∀ ρ ∈ steps, ¬ Makes p ρ) : ∀ ρ ∈ steps, ∀ x ∈ ρ.redex, ¬ p x := by
  intro ρ member x needs satisfies
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  subst split
  have room := (spends x satisfies).room finds run
  have nothing : made (x = ·) before = 0 := made_eq_zero_iff.mpr fun σ earlier makes =>
    unmade σ (List.mem_append_left _ earlier) ⟨x, makes_eq_iff.mp makes, satisfies⟩
  have none := Multiset.count_eq_zero_of_notMem fun there => absent x there satisfies
  have := uses_pos_iff.mpr needs
  omega

/-- **A rule is enabled after a run** if the run left enough of what it needs, and of what it excludes no more than it
uses itself. -/
theorem enabled_after {ρ : Rule Thing} (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·))
    (spends : ∀ x, ρ.closed x = true → S.Spends (x = ·)) {s t : State} {steps : List (Rule Thing)}
    (run : S.Run s steps t)
    (enough : ∀ x ∈ ρ.redex, ρ.redex.count x + taken (x = ·) steps ≤ (S.holds s).count x + made (x = ·) steps)
    (absent : ∀ x, ρ.closed x = true →
      (S.holds s).count x + made (x = ·) steps ≤ ρ.redex.count x + taken (x = ·) steps) :
    ρ.Enabled (S.holds t) := by
  constructor
  · rw [Multiset.le_iff_count]
    intro x
    by_cases need : x ∈ ρ.redex
    · have kept : (S.holds s).count x + made (x = ·) steps ≤ (S.holds t).count x + taken (x = ·) steps :=
        (leaves x need).run run
      have := enough x need
      omega
    · rw [Multiset.count_eq_zero_of_notMem need]
      exact Nat.zero_le _
  · intro x member
    by_contra excluded
    have closed : ρ.closed x = true := by simpa using excluded
    have spent : (S.holds t).count x + taken (x = ·) steps ≤ (S.holds s).count x + made (x = ·) steps :=
      (spends x closed).run run
    have := absent x closed
    have more := Multiset.count_pos.mpr member
    rw [Multiset.count_sub] at more
    omega

/-- For firings on a bag it is enabled **exactly** then. -/
theorem Exact.enabled_after_iff (exact : S.Exact) {ρ : Rule Thing} {s t : State} {steps : List (Rule Thing)}
    (run : S.Run s steps t) : ρ.Enabled (S.holds t) ↔
      (∀ x ∈ ρ.redex, ρ.redex.count x + taken (x = ·) steps ≤ (S.holds s).count x + made (x = ·) steps) ∧
        ∀ x, ρ.closed x = true →
          (S.holds s).count x + made (x = ·) steps ≤ ρ.redex.count x + taken (x = ·) steps := by
  constructor
  · rintro ⟨there, avoids⟩
    have count : ∀ x, (S.holds t).count x + taken (x = ·) steps = (S.holds s).count x + made (x = ·) steps := fun x =>
      le_antisymm ((exact.spends (x = ·)).run run) ((exact.leaves (x = ·)).run run)
    refine ⟨fun x _ => ?_, fun x closed => ?_⟩
    · have := count x
      have := Multiset.count_le_of_le x there
      omega
    · have := count x
      by_contra more
      have : x ∈ S.holds t - ρ.redex := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
      simp [avoids x this] at closed
  · exact fun conditions => enabled_after (fun x _ => exact.leaves _) (fun x _ => exact.spends _) run conditions.1
      conditions.2

/-- **What is still possible after a run.** -/
theorem Open.still_possible {rules : Rule Thing → Prop} (possible : S.Open rules) {ρ : Rule Thing} (rule : rules ρ)
    (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) (spends : ∀ x, ρ.closed x = true → S.Spends (x = ·)) {s t : State}
    {steps : List (Rule Thing)} (run : S.Run s steps t)
    (enough : ∀ x ∈ ρ.redex, ρ.redex.count x + taken (x = ·) steps ≤ (S.holds s).count x + made (x = ·) steps)
    (absent : ∀ x, ρ.closed x = true →
      (S.holds s).count x + made (x = ·) steps ≤ ρ.redex.count x + taken (x = ·) steps) : ∃ u, S.Step t ρ u :=
  possible rule (enabled_after leaves spends run enough absent)

/-- **A rule that was ready is possible after every run that took none of its needs and made nothing it excludes.** -/
theorem Open.undisturbed {rules : Rule Thing → Prop} (possible : S.Open rules) {ρ : Rule Thing} (rule : rules ρ)
    (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) (spends : ∀ x, ρ.closed x = true → S.Spends (x = ·)) {s t : State}
    {steps : List (Rule Thing)} (run : S.Run s steps t) (ready : ρ.Enabled (S.holds s))
    (untaken : ∀ σ ∈ steps, ∀ x ∈ ρ.redex, x ∉ σ.take) (unmade : ∀ σ ∈ steps, ∀ x ∈ σ.make, ρ.closed x = false) :
    ∃ u, S.Step t ρ u := by
  refine possible.still_possible rule leaves spends run (fun x need => ?_) fun x closed => ?_
  · rw [taken_eq_zero_iff.mpr fun σ member takes => untaken σ member x need (takes_eq_iff.mp takes)]
    have := Multiset.count_le_of_le x ready.1
    omega
  · rw [made_eq_zero_iff.mpr fun σ member makes => by simp [unmade σ member x (makes_eq_iff.mp makes)] at closed]
    by_contra more
    have : x ∈ S.holds s - ρ.redex := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
    simp [ready.2 x this] at closed

/-- **Who is overtaken.** A rule that excludes nothing was ready, and after the run it is no longer possible. Then a
step of the run took one of the things it needs. So neither a join that waits nor a reader is ever in its way: it made
no step, or its step took nothing of the kind. -/
theorem Open.overtaken {rules : Rule Thing → Prop} (possible : S.Open rules) {ρ : Rule Thing} (rule : rules ρ)
    (positive : ρ.Positive) (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) {s t : State} {steps : List (Rule Thing)}
    (run : S.Run s steps t) (ready : ρ.Enabled (S.holds s)) (stuck : ∀ u, ¬ S.Step t ρ u) :
    ∃ σ ∈ steps, ∃ x ∈ ρ.redex, x ∈ σ.take := by
  by_contra none
  push Not at none
  obtain ⟨u, step⟩ := possible.undisturbed rule leaves (fun x closed => by simp [positive x] at closed) run ready none
    fun _ _ x _ => positive x
  exact stuck u step

/-- **After a reader**, whoever was ready is still possible: also another reader, and whoever takes what was read. What
the reader takes itself must not be among the needs of the other. -/
theorem Open.after_reader {rules : Rule Thing → Prop} (possible : S.Open rules) {ρ σ : Rule Thing} (rule : rules ρ)
    (rule' : rules σ) (positive : ρ.Positive) (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) {s : State}
    (ready : ρ.Enabled (S.holds s)) (ready' : σ.Enabled (S.holds s)) (apart : ∀ x ∈ ρ.redex, x ∉ σ.take) :
    ∃ t, S.Run s [σ, ρ] t := by
  obtain ⟨m, first⟩ := possible rule' ready'
  obtain ⟨t, second⟩ := possible.undisturbed rule leaves (fun x closed => by simp [positive x] at closed)
    (.cons first (.nil m)) ready (by simpa using apart) fun _ _ x _ => positive x
  exact ⟨t, .cons first (.cons second (.nil t))⟩

/-- **The alternative that is there.** If one alternative of a choice has what it needs, and each other lacks something,
then that one is possible and no other. The system must answer the choice; which alternatives it would prefer doesn't
matter. -/
theorem only_alternative {alternatives : Rule Thing → Prop} (answers : S.Answers alternatives) (finds : S.Finds)
    {s : State} {ρ : Rule Thing} (rule : alternatives ρ) (ready : ρ.Enabled (S.holds s))
    (others : ∀ σ, alternatives σ → σ ≠ ρ → ∃ x ∈ σ.redex, x ∉ S.holds s) :
    (∃ t, S.Step s ρ t) ∧ ∀ σ t, alternatives σ → S.Step s σ t → σ = ρ := by
  have only : ∀ σ t, alternatives σ → S.Step s σ t → σ = ρ := fun σ t rule' step => by
    by_contra differ
    obtain ⟨x, need, missing⟩ := others σ rule' differ
    exact finds.waits need missing t step
  obtain ⟨σ, t, rule', step⟩ := answers rule ready
  exact ⟨⟨t, only σ t rule' step ▸ step⟩, only⟩

end Interaction

/-! ## What happens without the conditions -/

namespace Controls

open Interaction SmallWorld SmallWorld.Item

/-- The second receiver reads the early message; the first takes it (`byFirst`). -/
def seenBySecond : Rule Item := sees second early gotSecond

/-- The first receiver takes both messages at once. -/
def bothByFirst : Rule Item := joins first gotFirst

/-- **With the conditions**: a join takes both messages, and while one is missing it leaves the other to whoever wants
it. -/
theorem join_waits : sound.Step {early, late, first} bothByFirst {gotFirst} ∧
    (∀ t, ¬ sound.Step {early, first, second} bothByFirst t) ∧
      sound.Step {early, first, second} bySecond {first, gotSecond} :=
  ⟨⟨trivial, by decide, by decide⟩, (sound_exact.finds).waits (x := late) (by decide) (by decide),
    ⟨trivial, by decide, by decide⟩⟩

/-! ### One step -/

/-- **With the conditions**: a read leaves the message, so reader and taker both get it if the reader comes first; the
other way round only the taker does. -/
theorem reader_and_taker :
    sound.Run {early, first, second} [seenBySecond, byFirst] {gotSecond, gotFirst} ∧
      (∀ t, ¬ sound.Step {gotFirst, second} seenBySecond t) ∧
      sound.Step {early, first, second} byFirst {gotFirst, second} :=
  ⟨.cons (m := {early, first, gotSecond}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)),
    fun _ step => absurd step.2.1 (by decide), ⟨trivial, by decide, by decide⟩⟩

/-- **Without `Finds`, for what is taken**: on credit, a join takes the message that isn't there. -/
theorem all_there_needs_finds : ∃ S : Interaction (Multiset Item) Item, (∀ x, S.Spends (x = ·)) ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.AsksNow ∧ ∃ s ρ t, S.Step s ρ t ∧ ¬ ∀ x ∈ ρ.redex, x ∈ S.holds s := by
  have meets := onCredit_meets (rules := fun _ : Rule Item => True)
  exact ⟨_, fun x => (meets.1 _).1, fun x => (meets.1 _).2, meets.2.2.1, {early, first},
    ⟨{first, early, late}, 0, {gotFirst, late}, fun _ => false⟩, {gotFirst},
    ⟨trivial, by decide, by decide, by decide, by decide⟩, by decide⟩

/-- **Without `Finds`, for what is read**: a step takes the only message and reads it too. -/
theorem one_use_needs_finds : ∃ S : Interaction (Multiset Item) Item, (∀ x, S.Spends (x = ·)) ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.AsksNow ∧ (∀ s ρ t, S.Step s ρ t → ρ.take ≤ S.holds s) ∧
      ∃ s ρ t, S.Step s ρ t ∧ (S.holds s).count early ≤ 1 ∧ early ∈ ρ.take ∧ early ∈ ρ.keep := by
  have meets := fromMemory_meets (rules := fun _ : Rule Item => True)
  exact ⟨_, fun x => (meets.1 _).1, fun x => (meets.1 _).2, meets.2.2.1, meets.2.1, {early, first},
    ⟨{first, early}, {early}, {gotFirst}, fun _ => false⟩, {gotFirst},
    ⟨trivial, by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Reads the early message twice. -/
def readsTwice : Rule Item := ⟨{first}, {early, early}, {gotFirst}, fun _ => false⟩

/-- **Two reads of one message**: a system in which reads may share does it, and it finds what it takes and reads. One
in which each read finds a thing of its own doesn't. So the difference between the two is the condition `FindsEach`, and
no law decides it. -/
theorem two_reads_of_one_message : ∃ S : Interaction (Multiset Item) Item, S.Finds ∧ (∀ x, S.Spends (x = ·)) ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.AsksNow ∧ S.Step {early, first} readsTwice {early, gotFirst} ∧
      ∀ t, ¬ sound.Step {early, first} readsTwice t := by
  have meets := sharing_meets (rules := fun _ : Rule Item => True)
  exact ⟨_, meets.2.1, fun x => (meets.1 _).1, fun x => (meets.1 _).2, meets.2.2.1,
    ⟨trivial, by decide, by decide, by decide, by decide⟩, fun _ step => absurd step.2.1 (by decide)⟩

/-- **Without `Leaves`** what was read is gone: the message is dropped on the way back. -/
theorem read_stays_needs_leaves : ∃ S : Interaction (Multiset Item) Item, S.FindsEach ∧ (∀ x, S.Spends (x = ·)) ∧
    S.AsksNow ∧ ∃ s ρ t, S.Step s ρ t ∧ early ∈ ρ.keep ∧ early ∉ S.holds t := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {early}
  exact ⟨_, meets.2.2.1, fun x => meets.1 _, meets.2.2.2.1, {early, second}, seenBySecond, {gotSecond},
    ⟨trivial, by decide, by decide⟩, by decide, by decide⟩

/-- **Without `Finds`** a read of a message that isn't there leaves none. -/
theorem read_stays_needs_finds : ∃ S : Interaction (Multiset Item) Item, (∀ x, S.Leaves (x = ·)) ∧
    (∀ x, S.Spends (x = ·)) ∧ S.AsksNow ∧ ∃ s ρ t, S.Step s ρ t ∧ early ∈ ρ.keep ∧ early ∉ S.holds t := by
  have meets := fromMemory_meets (rules := fun _ : Rule Item => True)
  exact ⟨_, fun x => (meets.1 _).2, fun x => (meets.1 _).1, meets.2.2.1, {second}, seenBySecond, {gotSecond},
    ⟨trivial, by decide, by decide, by decide⟩, by decide, by decide⟩

/-! ### A run -/

/-- What `no_use_after_take` says of the early message. -/
abbrev NoneAfter (steps : List (Rule Item)) : Prop :=
  steps.Pairwise fun ρ ρ' => early ∈ ρ.take → early ∉ ρ'.redex

/-- **Without `Spends`** the second receiver reads what the first took. -/
theorem no_use_after_take_needs_spends : ∃ S : Interaction (Multiset Item) Item, S.FindsEach ∧
    S.Leaves (early = ·) ∧ ∃ s steps t, S.Run s steps t ∧ (S.holds s).count early ≤ 1 ∧
      (∀ ρ ∈ steps, early ∉ ρ.make) ∧ ¬ NoneAfter steps := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun ρ => if early ∈ ρ.take then {early} else 0
  exact ⟨_, meets.2.2.1, meets.2.1 _, {early, first, second}, [byFirst, seenBySecond], {gotFirst, early, gotSecond},
    .cons (m := {gotFirst, early, second}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide⟩

/-- **Without `Finds`** the second receiver reads the message from memory after the first took it. -/
theorem no_use_after_take_needs_finds : ∃ S : Interaction (Multiset Item) Item, S.Spends (early = ·) ∧
    S.Leaves (early = ·) ∧ ∃ s steps t, S.Run s steps t ∧ (S.holds s).count early ≤ 1 ∧
      (∀ ρ ∈ steps, early ∉ ρ.make) ∧ ¬ NoneAfter steps := by
  have meets := fromMemory_meets (rules := fun _ : Rule Item => True)
  exact ⟨_, (meets.1 _).1, (meets.1 _).2, {early, first, second}, [byFirst, seenBySecond], {gotFirst, gotSecond},
    .cons (m := {gotFirst, second}) ⟨trivial, by decide, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide⟩

/-- **With two equal messages** one is taken and the other read. -/
theorem no_use_after_take_needs_one : ∃ s steps t, sound.Run s steps t ∧ (∀ ρ ∈ steps, early ∉ ρ.make) ∧
    ¬ NoneAfter steps :=
  ⟨{early, early, first, second}, [byFirst, seenBySecond], {gotFirst, early, gotSecond},
    .cons (m := {gotFirst, early, second}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide⟩

/-- **If the message is sent again**, the second receiver reads it after the first took it. -/
theorem no_use_after_take_needs_notAgain : ∃ s steps t, sound.Run s steps t ∧ (sound.holds s).count early ≤ 1 ∧
    ¬ NoneAfter steps :=
  ⟨{early, first, second}, [passesOn, seenBySecond], {gotFirst, early, gotSecond},
    .cons (m := {gotFirst, second, early}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide⟩

/-! ### Who can still do what -/

/-- No step took anything that the rule needs. -/
abbrev NobodyTook (ρ : Rule Item) (steps : List (Rule Item)) : Prop := ∀ σ ∈ steps, ∀ x ∈ ρ.redex, x ∉ σ.take

/-- **Without `Leaves`** the message is lost, and nobody took it. -/
theorem overtaken_needs_leaves : ∃ S : Interaction (Multiset Item) Item, S.Open (fun _ => True) ∧ S.FindsEach ∧
    (∀ x, S.Spends (x = ·)) ∧ S.AsksNow ∧ ∃ s steps t, S.Run s steps t ∧ byFirst.Enabled (S.holds s) ∧
      (∀ u, ¬ S.Step t byFirst u) ∧ NobodyTook byFirst steps := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {early}
  exact ⟨_, meets.2.2.2.2, meets.2.2.1, fun x => meets.1 _, meets.2.2.2.1, {early, late, first, second},
    [gets second late gotSecond], {first, gotSecond}, .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide,
    fun _ step => absurd step.2.1 (by decide), by decide⟩

/-- **Without `Open`** a scheduler that never lets the first receiver have its turn: nobody took anything from it. -/
theorem overtaken_needs_open : ∃ S : Interaction (Multiset Item) Item, S.Exact ∧ ∃ s steps t, S.Run s steps t ∧
    byFirst.Enabled (S.holds s) ∧ (∀ u, ¬ S.Step t byFirst u) ∧ NobodyTook byFirst steps :=
  ⟨choosy (fun _ => True) fun _ ρ => first ∉ ρ.take, choosy_exact _, {early, first}, [], {early, first}, .nil _,
    by decide, fun _ step => absurd step.2.2.2 (by decide), by decide⟩

/-- **A rule that excludes something** can become impossible though nobody took what it needs: here an answer came that
it does not want to see. -/
theorem overtaken_needs_positive : ∃ ρ : Rule Item, ∃ s steps t, sound.Run s steps t ∧ ρ.Enabled (sound.holds s) ∧
    (∀ u, ¬ sound.Step t ρ u) ∧ NobodyTook ρ steps :=
  ⟨ifAbsent gotSecond first gotFirst, {early, first, second}, [bySecond], {first, gotSecond},
    .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, fun _ step => absurd step.2.1 (by decide), by decide⟩

/-- **Without `Spends`, and with an exclusion**: nobody made what is excluded, and yet it came. -/
theorem undisturbed_needs_spends : ∃ S : Interaction (Multiset Item) Item, S.Open (fun _ => True) ∧ S.FindsEach ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.AsksNow ∧ ∃ ρ s steps t, S.Run s steps t ∧ ρ.Enabled (S.holds s) ∧
      NobodyTook ρ steps ∧ (∀ σ ∈ steps, ∀ x ∈ σ.make, ρ.closed x = false) ∧
      ∀ u, ¬ S.Step t ρ u := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun _ => {late}
  exact ⟨_, meets.2.2.2.2, meets.2.2.1, fun x => meets.2.1 _, meets.2.2.2.1, ifAbsent late first gotFirst,
    {early, first, second}, [bySecond], {first, gotSecond, late}, .cons ⟨trivial, by decide, by decide⟩ (.nil _),
    by decide, by decide, by decide, fun _ step => absurd step.2.1 (by decide)⟩

/-- **A reader that takes a need of the other** is no mere reader: it takes the receiver's place. -/
theorem after_reader_needs_apart : ∃ ρ σ : Rule Item, ∃ s, ρ.Enabled (sound.holds s) ∧ σ.Enabled (sound.holds s) ∧
    ∀ t, ¬ sound.Run s [σ, ρ] t := by
  refine ⟨byFirst, sees first early gotSecond, {early, first}, by decide, by decide, fun t run => ?_⟩
  obtain ⟨m, one, rest⟩ := Run.cons_iff.mp run
  obtain ⟨_, two, _⟩ := Run.cons_iff.mp rest
  have after : m = {early, gotSecond} := one.2.2.trans (by decide)
  rw [after] at two
  exact absurd two.2.1 (by decide)

/-! ### A choice -/

/-- The choice of the first receiver between the early and the late message. -/
def choiceRules (ρ : Rule Item) : Prop := ρ = byFirst ∨ ρ = lateByFirst

/-- **With the conditions**: only the late message is there, and the choice takes it. -/
theorem the_late_one : (∃ t, (ofRules choiceRules).Step {late, first} lateByFirst t) ∧
    ∀ σ t, choiceRules σ → (ofRules choiceRules).Step {late, first} σ t → σ = lateByFirst :=
  only_alternative (ofRules_open _).answers (ofRules_exact _).finds (Or.inr rfl) (by decide) fun σ rule differ =>
    ⟨early, by rcases rule with rfl | rfl; exacts [by decide, absurd rfl differ], by decide⟩

/-- The choice of the first receiver between the late message, and the early one that it sends on. -/
def choicePassingOn (ρ : Rule Item) : Prop := ρ = lateByFirst ∨ ρ = passesOn

/-- **Without `Finds`** the other alternative goes ahead on credit: it takes a message that isn't there. -/
theorem only_alternative_needs_finds : ∃ S : Interaction (Multiset Item) Item,
    S.Open choicePassingOn ∧ S.AsksNow ∧ (∀ x, S.Spends (x = ·)) ∧ (∀ x, S.Leaves (x = ·)) ∧
      lateByFirst.Enabled (S.holds {late, first}) ∧ early ∈ passesOn.redex ∧ early ∉ S.holds {late, first} ∧
        choicePassingOn passesOn ∧ ∃ t, S.Step {late, first} passesOn t := by
  have meets := onCredit_meets (rules := choicePassingOn)
  exact ⟨_, meets.2.2.2, meets.2.2.1, fun x => (meets.1 _).1, fun x => (meets.1 _).2, by decide, by decide, by decide,
    Or.inr rfl, _, Or.inr rfl, by decide, by decide, by decide, rfl⟩

/-- **Without `Answers`** the choice may do nothing at all. -/
theorem only_alternative_needs_answers : ∃ S : Interaction (Multiset Item) Item, S.Exact ∧ choiceRules lateByFirst ∧
    lateByFirst.Enabled (S.holds {late, first}) ∧ ¬ ∃ t, S.Step {late, first} lateByFirst t :=
  ⟨choosy choiceRules fun _ _ => False, choosy_exact _, Or.inr rfl, by decide, fun ⟨_, step⟩ => step.2.2.2⟩

/-- **If the other alternative has what it needs too**, it may be the one. -/
theorem only_alternative_needs_others : lateByFirst.Enabled ((ofRules choiceRules).holds {early, late, first}) ∧
    ∃ t, (ofRules choiceRules).Step {early, late, first} byFirst t ∧ byFirst ≠ lateByFirst :=
  ⟨by decide, _, ⟨Or.inl rfl, by decide, rfl⟩, fun same => absurd (congrArg Rule.take same) (by decide)⟩

/-! ### A join is one step -/

/-- Two messages, two joins that need both of them, what each join holds when it has its first message, and what they
say when they have both. -/
inductive Join where
  | c
  | d
  | one
  | two
  | oneHoldsC
  | twoHoldsD
  | oneDone
  | twoDone
  deriving DecidableEq

open Join

/-- Each join takes its messages one after the other, in opposite order. -/
def grabs (ρ : Rule Join) : Prop :=
  ρ = ⟨{one, c}, 0, {oneHoldsC}, fun _ => false⟩ ∨ ρ = ⟨{oneHoldsC, d}, 0, {oneDone}, fun _ => false⟩ ∨
    ρ = ⟨{two, d}, 0, {twoHoldsD}, fun _ => false⟩ ∨ ρ = ⟨{twoHoldsD, c}, 0, {twoDone}, fun _ => false⟩

/-- Each join takes its messages in one step. -/
def joinsAtOnce (ρ : Rule Join) : Prop :=
  ρ = ⟨{one, c, d}, 0, {oneDone}, fun _ => false⟩ ∨ ρ = ⟨{two, c, d}, 0, {twoDone}, fun _ => false⟩

/-- **Receivers that hold what they have while they wait for the rest block each other**: both messages are taken,
nobody is done, and nothing is possible any more. Each step of them keeps every condition. -/
theorem grabbing_blocks : (∃ steps, (ofRules grabs).Run {one, two, c, d} steps {oneHoldsC, twoHoldsD}) ∧
    ∀ ρ t, ¬ (ofRules grabs).Step {oneHoldsC, twoHoldsD} ρ t := by
  refine ⟨⟨_, .cons (m := {oneHoldsC, two, d}) ⟨Or.inl rfl, by decide, by decide⟩
    (.cons ⟨Or.inr (Or.inr (Or.inl rfl)), by decide, by decide⟩ (.nil _))⟩, ?_⟩
  rintro ρ t ⟨rfl | rfl | rfl | rfl, enabled, _⟩ <;> revert enabled <;> decide

/-- **As joins they do not**: wherever a run comes to rest, one of them is done. -/
theorem joins_do_not_block {steps : List (Rule Join)} {t : Multiset Join}
    (run : (ofRules joinsAtOnce).Run {one, two, c, d} steps t) (rest : ∀ ρ u, ¬ (ofRules joinsAtOnce).Step t ρ u) :
    oneDone ∈ t ∨ twoDone ∈ t := by
  have exact := ofRules_exact joinsAtOnce
  obtain ⟨σ, member, _⟩ := (ofRules_open joinsAtOnce).overtaken (Or.inl rfl) (fun _ => rfl) (fun x _ => exact.leaves _)
    run (by decide) (rest _)
  have never : ∀ x : Join, x = oneDone ∨ x = twoDone → ∀ ρ ∈ steps, x ∉ ρ.take := by
    rintro x which ρ member'
    rcases (ofRules_follows joinsAtOnce).run run ρ member' with rfl | rfl <;> rcases which with rfl | rfl <;> decide
  have stays : ∀ x : Join, x = oneDone ∨ x = twoDone → x ∈ σ.make → x ∈ t := by
    intro x which makes
    have kept : ((ofRules joinsAtOnce).holds {one, two, c, d}).count x + made (x = ·) steps ≤
        ((ofRules joinsAtOnce).holds t).count x + taken (x = ·) steps := (exact.leaves (x = ·)).run run
    rw [taken_eq_zero_iff.mpr fun ρ member' takes => never x which ρ member' (takes_eq_iff.mp takes)] at kept
    have : made (x = ·) steps ≠ 0 := fun none =>
      made_eq_zero_iff.mp none σ member (makes_eq_iff.mpr makes)
    exact Multiset.count_pos.mp (show 0 < Multiset.count x t from by
      change _ ≤ Multiset.count x t + 0 at kept
      omega)
  rcases (ofRules_follows joinsAtOnce).run run σ member with rfl | rfl
  · exact Or.inl (stays _ (Or.inl rfl) (by decide))
  · exact Or.inr (stays _ (Or.inr rfl) (by decide))

end Controls

#print axioms Interaction.Finds.all_there
#print axioms Interaction.Finds.one_use
#print axioms Interaction.FindsEach.reads_apart
#print axioms Interaction.read_stays
#print axioms Interaction.Spends.room
#print axioms Interaction.Spends.no_use_after_take
#print axioms Interaction.Spends.unused
#print axioms Interaction.Exact.enabled_after_iff
#print axioms Interaction.Open.still_possible
#print axioms Interaction.Open.overtaken
#print axioms Interaction.Open.after_reader
#print axioms Interaction.only_alternative
#print axioms Controls.grabbing_blocks
#print axioms Controls.joins_do_not_block

end Mettapedia.GSLT.Coordination.InteractionLaws
