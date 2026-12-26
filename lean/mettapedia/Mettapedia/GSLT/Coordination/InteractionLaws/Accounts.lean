module

public import Mettapedia.GSLT.Causality.ResourceExploration
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.CommitProjection

/-!
# States that hold things, steps that say what they use

Mailboxes, stores of constraints, soups of processes and stores of waiting rules have different states. The
laws of interaction ask little of them, and the same of each: a state **holds** a bag of things (messages,
waiting receivers, tasks), and a step is described by a ground rule, which says what the step takes, what it
reads and leaves, what it makes, and what must not be there (`Equivalence.Rule`). `Interaction` is that and no
more. Equal things are counted, so the notion serves both readings of a net's tokens: things with an identity of
their own, of which there is never more than one, and things told apart only by what they say.

## Conditions

None of them is part of the notion; each law names the ones it needs. The first two are asked of the things
that satisfy some `p`, because a system may keep them for its receivers and not for its messages.

* `Spends p`: what a step takes is gone, and nothing comes from nowhere.
* `Leaves p`: what a step does not take stays, and what it makes arrives.
* `Finds`: what a step takes is there, and beside that also each thing it reads.
* `FindsEach`: moreover no two reads of a step share a thing.
* `AsksNow`: what must not be there is not there in the very state the step starts from.
* `Answers rules`: where one of these rules is enabled, a step of one of them is possible. It need not be the same one.
* `Open rules`: nothing else is asked. Where a rule is enabled, its own step is possible.

`exact_iff`: the first five together say precisely that each step is the firing of its rule on the bag. An
interaction may meet some and not others: a network that loses messages spends and does not leave, one that
repeats them leaves and does not spend. `EachConditionAlone` has a system for each condition that lacks it and
meets the others.

## Runs

`Spends.run` and `Leaves.run` are the two halves of the state equation of a net, over a run: what is there at
the end and what was taken, against what was there at the start and what was made. `bounded_iff` says how weak
the first condition is: the takes of every run are bounded by what was there and what was made exactly when some
count, never above what is there, is spent. For the steps on configurations of occurrences the two halves
together are the balance of a conserved charge (`ConstraintMultisetRewriting.Interface.ConservedCharge`).

## A system within another

A scheduler makes some of the steps that are possible, and a machine keeps more in its states than the things.
Either is **within** the system it realizes (`Within`), and meets every condition that this system meets, except
`Answers` and `Open`: a scheduler need not make every step that is possible. One that only chooses among them still
answers, though it isn't open; the oldest message first is such a choice.

## Where the notion meets others

* A set of rules on bags is an interaction that meets everything (`ofRules`, `ofRules_exact`,
  `ofRules_open`), and its steps are the reductions of those rules (`ofRules_step_iff`). An interaction whose
  steps are firings is within the one of its rules (`Exact.within`).
* A resource system, whose instances consume, read and produce, is such a set of rules (`resources_step_iff`).
* A system whose steps fire enabled commits on a store of occurrences meets the first five conditions, whether
  the things are the occurrences or what they are labelled with (`ofCommits_exact`). Its occurrences are there
  once each (`count_occurrence_le_one`).

## Literature

T. Murata, *Petri nets: Properties, analysis and applications*, Proceedings of the IEEE 77(4), 1989, §V.B (the
state equation); U. Montanari and F. Rossi, *Contextual nets*, Acta Informatica 32, 1995 (items read and not
consumed); R. J. van Glabbeek, *The individual and collective token interpretations of Petri nets*, CONCUR 2005;
G. Berry and G. Boudol, *The chemical abstract machine*, Theoretical Computer Science 96, 1992.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Commit Enabled fire labels)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence
  (Rule Avoids Reduces normalize ruleOf ruleOf_enabled labels_fire_eq_result queriesUsed_normalize
    enabled_normalize_iff)

universe u v w

/-- **States that hold things, steps that say what they use.** -/
structure Interaction (State : Type u) (Thing : Type v) where
  /-- The things that are there, equal ones counted. -/
  holds : State → Multiset Thing
  /-- The steps, each with the rule that says what it takes, reads, makes and excludes. -/
  Step : State → Rule Thing → State → Prop

/-! ## What the steps take and make -/

section Totals

variable {Thing : Type v} (p : Thing → Prop)

/-- The step takes a thing that satisfies `p`. -/
def Takes (ρ : Rule Thing) : Prop := ∃ x ∈ ρ.take, p x

/-- The step makes a thing that satisfies `p`. -/
def Makes (ρ : Rule Thing) : Prop := ∃ x ∈ ρ.make, p x

variable [DecidablePred p]

instance (ρ : Rule Thing) : Decidable (Takes p ρ) :=
  decidable_of_iff (0 < ρ.take.countP p) Multiset.countP_pos

instance (ρ : Rule Thing) : Decidable (Makes p ρ) :=
  decidable_of_iff (0 < ρ.make.countP p) Multiset.countP_pos

/-- How many of the things that satisfy `p` the steps take, together. -/
def taken (rules : List (Rule Thing)) : ℕ := (rules.map fun ρ => ρ.take.countP p).sum

/-- How many of the things that satisfy `p` the steps make, together. -/
def made (rules : List (Rule Thing)) : ℕ := (rules.map fun ρ => ρ.make.countP p).sum

@[simp] theorem taken_nil : taken p ([] : List (Rule Thing)) = 0 := rfl

@[simp] theorem made_nil : made p ([] : List (Rule Thing)) = 0 := rfl

@[simp] theorem taken_cons (ρ : Rule Thing) (rules : List (Rule Thing)) :
    taken p (ρ :: rules) = ρ.take.countP p + taken p rules := by simp [taken]

@[simp] theorem made_cons (ρ : Rule Thing) (rules : List (Rule Thing)) :
    made p (ρ :: rules) = ρ.make.countP p + made p rules := by simp [made]

theorem taken_append (first second : List (Rule Thing)) :
    taken p (first ++ second) = taken p first + taken p second := by simp [taken]

theorem made_append (first second : List (Rule Thing)) :
    made p (first ++ second) = made p first + made p second := by simp [made]

variable {p}

theorem take_count_eq_zero_iff {ρ : Rule Thing} : ρ.take.countP p = 0 ↔ ¬ Takes p ρ := by
  simp [Takes, Multiset.countP_eq_zero]

theorem take_count_pos_iff {ρ : Rule Thing} : 0 < ρ.take.countP p ↔ Takes p ρ := Multiset.countP_pos

theorem make_count_eq_zero_iff {ρ : Rule Thing} : ρ.make.countP p = 0 ↔ ¬ Makes p ρ := by
  simp [Makes, Multiset.countP_eq_zero]

theorem taken_eq_zero_iff {rules : List (Rule Thing)} : taken p rules = 0 ↔ ∀ ρ ∈ rules, ¬ Takes p ρ := by
  simp [taken, List.sum_eq_zero_iff, Takes, Multiset.countP_eq_zero]

theorem made_eq_zero_iff {rules : List (Rule Thing)} : made p rules = 0 ↔ ∀ ρ ∈ rules, ¬ Makes p ρ := by
  simp [made, List.sum_eq_zero_iff, Makes, Multiset.countP_eq_zero]

theorem takes_eq_iff {x : Thing} {ρ : Rule Thing} : Takes (x = ·) ρ ↔ x ∈ ρ.take := by simp [Takes]

theorem makes_eq_iff {x : Thing} {ρ : Rule Thing} : Makes (x = ·) ρ ↔ x ∈ ρ.make := by simp [Makes]

/-- What one step takes is at most what the run takes. -/
theorem take_count_le_taken {rules : List (Rule Thing)} {ρ : Rule Thing} (member : ρ ∈ rules) :
    ρ.take.countP p ≤ taken p rules :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := fun ρ : Rule Thing => ρ.take.countP p) member)

end Totals

namespace Interaction

variable {State : Type u} {Thing : Type v} (S : Interaction State Thing)

/-! ## Runs -/

/-- The runs, each with the rules of its steps in order. -/
inductive Run : State → List (Rule Thing) → State → Prop
  | nil (s : State) : Run s [] s
  | cons {s m t : State} {ρ : Rule Thing} {rules : List (Rule Thing)} :
      S.Step s ρ m → Run m rules t → Run s (ρ :: rules) t

variable {S}

theorem Run.nil_iff {s t : State} : S.Run s [] t ↔ s = t :=
  ⟨fun run => by cases run; rfl, fun same => same ▸ .nil s⟩

theorem Run.cons_iff {s t : State} {ρ : Rule Thing} {rules : List (Rule Thing)} :
    S.Run s (ρ :: rules) t ↔ ∃ m, S.Step s ρ m ∧ S.Run m rules t :=
  ⟨fun run => by cases run with | cons step rest => exact ⟨_, step, rest⟩, fun ⟨_, step, rest⟩ => .cons step rest⟩

theorem Run.append_iff {s t : State} {first second : List (Rule Thing)} :
    S.Run s (first ++ second) t ↔ ∃ m, S.Run s first m ∧ S.Run m second t := by
  induction first generalizing s with
  | nil => simp [Run.nil_iff]
  | cons ρ first ih =>
      simp only [List.cons_append, Run.cons_iff, ih]
      constructor
      · rintro ⟨m, step, m', run, rest⟩
        exact ⟨m', ⟨m, step, run⟩, rest⟩
      · rintro ⟨m', ⟨m, step, run⟩, rest⟩
        exact ⟨m, step, m', run, rest⟩

/-- Each step of a run is a step from some state of it. -/
theorem Run.step_of_mem {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t) {ρ : Rule Thing}
    (member : ρ ∈ rules) : ∃ s' t', S.Step s' ρ t' := by
  induction run with
  | nil => simp at member
  | cons step _ ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, _, step⟩
      · exact ih later

variable (S)

/-- A run that ends where nothing is possible any more. -/
def Ends (s : State) (rules : List (Rule Thing)) (t : State) : Prop := S.Run s rules t ∧ ∀ ρ u, ¬ S.Step t ρ u

/-! ## The conditions -/

section Counting

variable (p : Thing → Prop) [DecidablePred p]

/-- **What a step takes is gone, and nothing comes from nowhere**: afterwards there is at most what was there,
less what was taken, and what was made. -/
def Spends : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  (S.holds t).countP p + ρ.take.countP p ≤ (S.holds s).countP p + ρ.make.countP p

/-- **What a step does not take stays, and what it makes arrives.** -/
def Leaves : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  (S.holds s).countP p + ρ.make.countP p ≤ (S.holds t).countP p + ρ.take.countP p

end Counting

section Finding

variable [DecidableEq Thing]

/-- **What a step takes is there, and beside that also each thing it reads.** -/
def Finds : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  ρ.take ≤ S.holds s ∧ ∀ x ∈ ρ.keep, x ∈ S.holds s - ρ.take

/-- **What a step takes is there, and beside that a thing for each of its reads**: no two reads share one. -/
def FindsEach : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t → ρ.redex ≤ S.holds s

/-- **What must not be there is not there in the very state the step starts from**, except what the step itself
uses. -/
def AsksNow : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  Avoids (S.holds s - ρ.redex) ρ.closed

/-- **Somebody goes on**: where one of these rules is enabled, a step of one of them is possible. Which one, somebody
else may have chosen. -/
def Answers (rules : Rule Thing → Prop) : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄, rules ρ → ρ.Enabled (S.holds s) →
  ∃ σ t, rules σ ∧ S.Step s σ t

/-- **Nothing else is asked**: where one of these rules is enabled, its own step is possible. -/
def Open (rules : Rule Thing → Prop) : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄, rules ρ → ρ.Enabled (S.holds s) →
  ∃ t, S.Step s ρ t

/-- Each step is the firing of its rule on the bag that the state holds. -/
def Exact : Prop := ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
  ρ.Enabled (S.holds s) ∧ S.holds t = ρ.result (S.holds s)

variable {S}

theorem Open.of_le {rules fewer : Rule Thing → Prop} (possible : S.Open rules) (among : ∀ ρ, fewer ρ → rules ρ) :
    S.Open fewer := fun _ ρ rule ready => possible (among ρ rule) ready

/-- Whoever leaves everything open answers, whatever the rules in question are among those that are open. -/
theorem Open.answers {rules : Rule Thing → Prop} (possible : S.Open rules) : S.Answers rules := fun _ ρ rule ready =>
  let ⟨t, step⟩ := possible rule ready
  ⟨ρ, t, rule, step⟩

/-- **Open for each of the rules alone** is open for all of them. For `Answers` this fails: a set of rules may answer
while one of them never has its turn. -/
theorem open_iff_each {rules : Rule Thing → Prop} : S.Open rules ↔ ∀ ρ, rules ρ → S.Answers (· = ρ) := by
  constructor
  · intro possible ρ rule s σ same ready
    subst same
    obtain ⟨t, step⟩ := possible rule ready
    exact ⟨σ, t, rfl, step⟩
  · intro each s ρ rule ready
    obtain ⟨σ, t, same, step⟩ := each ρ rule rfl ready
    exact ⟨t, same ▸ step⟩

theorem FindsEach.finds (each : S.FindsEach) : S.Finds := by
  intro s ρ t step
  have there := each step
  refine ⟨(ρ.take_le_redex).trans there, fun x read => ?_⟩
  have : ρ.keep ≤ S.holds s - ρ.take := le_tsub_of_add_le_left there
  exact Multiset.mem_of_le this read

omit [DecidableEq Thing] in
theorem spends_of_le (below : ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
    S.holds t + ρ.take ≤ S.holds s + ρ.make) (p : Thing → Prop) [DecidablePred p] : S.Spends p := by
  intro s ρ t step
  simpa only [Multiset.countP_add] using Multiset.countP_le_of_le p (below step)

/-- **It is enough to count each thing alone.** If no thing of a kind comes without being made, then the kind as a whole
doesn't grow either without being made. -/
theorem spends_of_each {p : Thing → Prop} [DecidablePred p] (each : ∀ x, p x → S.Spends (x = ·)) : S.Spends p := by
  intro s ρ t step
  simp only [Multiset.countP_eq_card_filter, ← Multiset.card_add, ← Multiset.filter_add]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x => ?_)
  by_cases kind : p x
  · rw [Multiset.count_filter_of_pos kind, Multiset.count_filter_of_pos kind, Multiset.count_add, Multiset.count_add]
    exact each x kind step
  · rw [Multiset.count_filter_of_neg kind]
    exact Nat.zero_le _

omit [DecidableEq Thing] in
theorem leaves_of_le (above : ∀ ⦃s : State⦄ ⦃ρ : Rule Thing⦄ ⦃t : State⦄, S.Step s ρ t →
    S.holds s + ρ.make ≤ S.holds t + ρ.take) (p : Thing → Prop) [DecidablePred p] : S.Leaves p := by
  intro s ρ t step
  simpa only [Multiset.countP_add] using Multiset.countP_le_of_le p (above step)

theorem Exact.balance (exact : S.Exact) {s : State} {ρ : Rule Thing} {t : State} (step : S.Step s ρ t) :
    S.holds t + ρ.take = S.holds s + ρ.make := by
  obtain ⟨enabled, result⟩ := exact step
  have there : ρ.take ≤ S.holds s := (ρ.take_le_redex).trans enabled.1
  rw [result, Rule.result, add_right_comm, tsub_add_cancel_of_le there]

theorem Exact.spends (exact : S.Exact) (p : Thing → Prop) [DecidablePred p] : S.Spends p :=
  spends_of_le (fun _ _ _ step => (exact.balance step).le) p

theorem Exact.leaves (exact : S.Exact) (p : Thing → Prop) [DecidablePred p] : S.Leaves p :=
  leaves_of_le (fun _ _ _ step => (exact.balance step).ge) p

theorem Exact.findsEach (exact : S.Exact) : S.FindsEach := fun _ _ _ step => (exact step).1.1

theorem Exact.finds (exact : S.Exact) : S.Finds := exact.findsEach.finds

theorem Exact.asksNow (exact : S.Exact) : S.AsksNow := fun _ _ _ step => (exact step).1.2

/-- **The conditions together say that each step is the firing of its rule on the bag**, and nothing less does. -/
theorem exact_iff : S.Exact ↔
    (∀ x, S.Spends (x = ·)) ∧ (∀ x, S.Leaves (x = ·)) ∧ S.FindsEach ∧ S.AsksNow := by
  constructor
  · exact fun exact => ⟨fun x => exact.spends _, fun x => exact.leaves _, exact.findsEach, exact.asksNow⟩
  · rintro ⟨spends, leaves, each, asks⟩ s ρ t step
    refine ⟨⟨each step, asks step⟩, ?_⟩
    have there : ρ.take ≤ S.holds s := (ρ.take_le_redex).trans (each step)
    ext x
    have below : (S.holds t).count x + ρ.take.count x ≤ (S.holds s).count x + ρ.make.count x := spends x step
    have above : (S.holds s).count x + ρ.make.count x ≤ (S.holds t).count x + ρ.take.count x := leaves x step
    have less := Multiset.count_le_of_le x there
    rw [Rule.result, Multiset.count_add, Multiset.count_sub]
    omega

end Finding

/-! ## What a run can take, and what it must leave -/

section Runs

variable {S} {p : Thing → Prop} [DecidablePred p]

/-- **Over a run**: what is there at the end and what was taken is at most what was there at the start and what
was made. -/
theorem Spends.run (spends : S.Spends p) {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t) :
    (S.holds t).countP p + taken p rules ≤ (S.holds s).countP p + made p rules := by
  induction run with
  | nil s => simp
  | cons step _ ih =>
      have one := spends step
      simp only [taken_cons, made_cons]
      omega

/-- **Over a run**: what was there at the start and what was made is still there at the end or was taken. -/
theorem Leaves.run (leaves : S.Leaves p) {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t) :
    (S.holds s).countP p + made p rules ≤ (S.holds t).countP p + taken p rules := by
  induction run with
  | nil s => simp
  | cons step _ ih =>
      have one := leaves step
      simp only [taken_cons, made_cons]
      omega

/-- **How weak the condition is**: the takes of every run are bounded by what was there and what was made exactly
when some count, never above what is there, is spent by every step. -/
theorem bounded_iff (S : Interaction State Thing) (p : Thing → Prop) [DecidablePred p] :
    (∀ s rules t, S.Run s rules t → taken p rules ≤ (S.holds s).countP p + made p rules) ↔
      ∃ count : State → ℕ, (∀ s, count s ≤ (S.holds s).countP p) ∧
        ∀ s ρ t, S.Step s ρ t → count t + ρ.take.countP p ≤ count s + ρ.make.countP p := by
  constructor
  · intro bound
    let reach : State → Set ℕ := fun s => {n | ∃ rules t, S.Run s rules t ∧ n + made p rules ≤ taken p rules}
    have nonempty : ∀ s, (reach s).Nonempty := fun s => ⟨0, [], s, .nil s, by simp⟩
    have above : ∀ s, ∀ n ∈ reach s, n ≤ (S.holds s).countP p := by
      rintro s n ⟨rules, t, run, enough⟩
      have := bound s rules t run
      omega
    have bounded : ∀ s, BddAbove (reach s) := fun s => ⟨_, above s⟩
    refine ⟨fun s => sSup (reach s), fun s => above s _ (Nat.sSup_mem (nonempty s) (bounded s)), ?_⟩
    intro s ρ t step
    obtain ⟨rules, last, run, enough⟩ := Nat.sSup_mem (nonempty t) (bounded t)
    rcases Nat.lt_or_ge (sSup (reach t) + ρ.take.countP p) (ρ.make.countP p) with less | more
    · change sSup (reach t) + ρ.take.countP p ≤ _
      omega
    · have member : sSup (reach t) + ρ.take.countP p - ρ.make.countP p ∈ reach s := by
        refine ⟨ρ :: rules, last, .cons step run, ?_⟩
        simp only [taken_cons, made_cons]
        omega
      have := le_csSup (bounded s) member
      change sSup (reach t) + ρ.take.countP p ≤ sSup (reach s) + ρ.make.countP p
      omega
  · rintro ⟨count, below, spends⟩ s rules t run
    have : taken p rules ≤ count s + made p rules := by
      clear below
      induction run with
      | nil s => simp
      | cons step _ ih =>
          have one := spends _ _ _ step
          simp only [taken_cons, made_cons]
          omega
    have := below s
    omega

end Runs

/-! ## A system within another -/

section Inside

variable {State' : Type w}

/-- **A system within another**: its states, seen as states of the other, hold the same things, and its steps are
steps of the other. -/
structure Within (S' : Interaction State' Thing) (S : Interaction State Thing) (view : State' → State) : Prop where
  holds : ∀ s, S'.holds s = S.holds (view s)
  step : ∀ ⦃s : State'⦄ ⦃ρ : Rule Thing⦄ ⦃t : State'⦄, S'.Step s ρ t → S.Step (view s) ρ (view t)

variable {S' : Interaction State' Thing} {S} {view : State' → State} (within : Within S' S view)

include within

theorem Within.run {s t : State'} {rules : List (Rule Thing)} (run : S'.Run s rules t) :
    S.Run (view s) rules (view t) := by
  induction run with
  | nil s => exact .nil _
  | cons step _ ih => exact .cons (within.step step) ih

theorem Within.spends {p : Thing → Prop} [DecidablePred p] (spends : S.Spends p) : S'.Spends p := by
  intro s ρ t step
  rw [within.holds, within.holds]
  exact spends (within.step step)

theorem Within.leaves {p : Thing → Prop} [DecidablePred p] (leaves : S.Leaves p) : S'.Leaves p := by
  intro s ρ t step
  rw [within.holds, within.holds]
  exact leaves (within.step step)

theorem Within.findsEach (each : S.FindsEach) : S'.FindsEach := by
  intro s ρ t step
  rw [within.holds]
  exact each (within.step step)

variable [DecidableEq Thing]

theorem Within.finds (finds : S.Finds) : S'.Finds := by
  intro s ρ t step
  rw [within.holds]
  exact finds (within.step step)

theorem Within.asksNow (asks : S.AsksNow) : S'.AsksNow := by
  intro s ρ t step
  rw [within.holds]
  exact asks (within.step step)

theorem Within.exact (exact : S.Exact) : S'.Exact := by
  intro s ρ t step
  rw [within.holds, within.holds]
  exact _root_.id (exact (within.step step))

end Inside

/-! ## Sets of rules, and resource systems -/

section Rules

variable [DecidableEq Thing]

/-- The interaction of a set of rules on bags: the state is the bag, and a step is the firing of a rule that is
enabled. -/
def ofRules (rules : Rule Thing → Prop) : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.Enabled s ∧ t = ρ.result s

variable (rules : Rule Thing → Prop)

/-- Its steps are the reductions of the rules. -/
theorem ofRules_step_iff {s t : Multiset Thing} : Reduces rules s t ↔ ∃ ρ, (ofRules rules).Step s ρ t := Iff.rfl

theorem ofRules_exact : (ofRules rules).Exact := fun _ _ _ step => ⟨step.2.1, step.2.2⟩

theorem ofRules_open : (ofRules rules).Open rules := fun s ρ rule enabled => ⟨ρ.result s, rule, enabled, rfl⟩

theorem ofRules_rule {s t : Multiset Thing} {steps : List (Rule Thing)} (run : (ofRules rules).Run s steps t)
    {ρ : Rule Thing} (member : ρ ∈ steps) : rules ρ := by
  obtain ⟨_, _, step⟩ := run.step_of_mem member
  exact step.1

variable {S} {rules}

/-- **Every interaction whose steps are firings of its rules is within the rules' own.** -/
theorem Exact.within (exact : S.Exact) (only : ∀ s ρ t, S.Step s ρ t → rules ρ) :
    Within S (ofRules rules) S.holds :=
  ⟨fun _ => rfl, fun s ρ t step => ⟨only s ρ t step, (exact step).1, (exact step).2⟩⟩

/-- The rules of a resource system: what an instance consumes, reads and produces; nothing is excluded. -/
def resourceRules (R : Mettapedia.GSLT.Causality.ResourceInteraction.System.{v} Thing) (ρ : Rule Thing) : Prop :=
  ∃ site, ∃ i : R.Instance site, ρ = ⟨R.consume i, R.read i, R.produce i, fun _ => false⟩

/-- **The steps of a resource system are the steps of its rules.** -/
theorem resources_step_iff (R : Mettapedia.GSLT.Causality.ResourceInteraction.System.{v} Thing)
    (s t : Multiset Thing) : R.theory.rewrites s t ↔ ∃ ρ, (ofRules (resourceRules R)).Step s ρ t := by
  constructor
  · rintro ⟨site, i, enabled, rfl⟩
    exact ⟨_, ⟨site, i, rfl⟩, ⟨enabled, fun _ _ => rfl⟩, rfl⟩
  · rintro ⟨_, ⟨site, i, rfl⟩, enabled, rfl⟩
    exact ⟨site, i, enabled.1, rfl⟩

end Rules

/-! ## Commits on stores of occurrences -/

section Commits

variable {O : Type v} [DecidableEq O] {R : Type w} [DecidableEq R]

/-- The interaction of a system that fires commits on the occurrences it presents. The things are what the
occurrences are labelled with; with the label `id` they are the occurrences themselves. What a query of a commit
saw counts as read. -/
def ofCommits (label : O → R) (present : State → Finset O) (Fires : State → Commit O R → State → Prop) :
    Interaction State R where
  holds s := labels label (present s)
  Step s ρ t := ∃ c, Fires s c t ∧ ρ = ruleOf label (normalize c)

/-- **Each step of such a system is the firing of its rule on the bag**, if the commits that it fires are enabled. -/
theorem ofCommits_exact {label : O → R} {present : State → Finset O} {Fires : State → Commit O R → State → Prop}
    (sound : ∀ s c t, Fires s c t → Enabled label (present s) c ∧ present t = fire (present s) c) :
    (ofCommits label present Fires).Exact := by
  rintro s _ t ⟨c, fires, rfl⟩
  obtain ⟨enabled, after⟩ := sound s c t fires
  have normal := enabled_normalize_iff.mpr enabled
  refine ⟨ruleOf_enabled normal (queriesUsed_normalize c), ?_⟩
  change labels label (present t) = _
  rw [after]
  have fired := labels_fire_eq_result normal
  exact fired

omit [DecidableEq R] in
/-- An occurrence is there at most once. -/
theorem count_occurrence_le_one (store : Finset O) (o : O) : (labels id store).count o ≤ 1 := by
  rw [labels, Multiset.map_id]
  exact Multiset.nodup_iff_count_le_one.mp store.nodup o

end Commits

end Interaction

#print axioms Interaction.exact_iff
#print axioms Interaction.Spends.run
#print axioms Interaction.Leaves.run
#print axioms Interaction.bounded_iff
#print axioms Interaction.Within.run
#print axioms Interaction.Exact.within
#print axioms Interaction.resources_step_iff
#print axioms Interaction.ofCommits_exact

end Mettapedia.GSLT.Coordination.InteractionLaws
