module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses

/-!
# What must not be there

A step may ask that something isn't there. A default is for the case that there is no message now, and of two
processes that want to be alone each goes only where the mark of the other isn't. `Excludes ρ x` says that `x` must not
be there for a step of `ρ`, which doesn't use it itself.

* **A default only if there is nothing now** (`AsksNow.default_only_if_none`): in the state in which it is given, no
  alternative was possible. This is `AsksNow`; a system that remembers an earlier look gives the default beside a
  message (`Controls.default_needs_asksNow`).
* **And then at once** (`Answers.decides`): whoever asks gets an alternative or the default, and never waits.
* **Never both** (`AsksNow.never_both`). Two rules exclude each other's mark, and each makes its own in the step in
  which it goes. Then at most one of them goes, as long as nobody takes the marks. `AsksNow.once` is the same for one
  rule that excludes what it makes, `one_goes` says that one of the two does go, and `exactly_one_goes` is both
  together.
* **Why nothing happens** (`Answers.held_up`). Where nothing more happens and all that a rule uses is there, something
  is there that it excludes.

The mark must be made in the same step as the look. Two rules that only leave a task behind, which makes the mark later,
both find that no mark is there (`Controls.mark_too_late`). It helps to exclude the task as well: the laws ask for
things of a kind, and mark and task together are one (`Controls.mark_and_task`).

## A default is more than an absence

A default is for when an alternative **cannot be** (`orElse`). Where each alternative needs something that the default
excludes, this says nothing more than the exclusion (`orElse_step_iff`). For a join it does: no list of excluded things
says that two messages are not there **together** (`Controls.no_exclusion_for_a_join`).

Whoever excludes nothing has no default at all: what goes without a message goes beside one too
(`Open.goes_beside_more`). This is how the rho calculus and Rholang differ from Erlang and from our waiting rules; for
the rho calculus also no encoding helps that maps parallel parts to parallel parts
(`RhoCalculus.Weaknesses.Monotone.rho_cannot_encode_tryReceive`). Constraint Handling Rules have a default only by the
order in which their rules are tried (`ConstraintHandlingRules.Controls.default_by_order`).

Places that must be empty are the inhibitor arcs of Petri nets, T. Murata, *Petri nets: Properties, analysis and
applications*, Proceedings of the IEEE 77(4), 1989, §III.F. Rules that ask that a constraint is absent: P. Van Weert,
J. Sneyers, T. Schrijvers and B. Demoen, *Extending CHR with negation as absence*, CHR 2006.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

namespace Interaction

variable {State : Type u} {Thing : Type v} {S : Interaction State Thing}

/-- **`x` must not be there** for a step of `ρ`, and `ρ` doesn't use it itself. -/
def Excludes (ρ : Rule Thing) (x : Thing) : Prop := ρ.closed x = true ∧ x ∉ ρ.redex

instance [DecidableEq Thing] (ρ : Rule Thing) (x : Thing) : Decidable (Excludes ρ x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## In one state -/

section OneState

variable [DecidableEq Thing]

/-- What a step excludes isn't there. -/
theorem AsksNow.absent (asks : S.AsksNow) {s t : State} {ρ : Rule Thing} (step : S.Step s ρ t) {x : Thing}
    (excludes : Excludes ρ x) : x ∉ S.holds s := by
  intro there
  have beside : x ∈ S.holds s - ρ.redex := Multiset.count_pos.mp (by
    rw [Multiset.count_sub, Multiset.count_eq_zero_of_notMem excludes.2, Nat.sub_zero]
    exact Multiset.count_pos.mpr there)
  exact Bool.false_ne_true ((asks step x beside).symm.trans excludes.1)

/-- **A default only if there is nothing now.** The default excludes something that the alternative needs. Then in no
state both are possible. -/
theorem AsksNow.default_only_if_none (asks : S.AsksNow) (finds : S.Finds) {s t : State} {default : Rule Thing}
    (step : S.Step s default t) {ρ : Rule Thing} (missing : ∃ x ∈ ρ.redex, Excludes default x) :
    ∀ u, ¬ S.Step s ρ u :=
  let ⟨_, need, excludes⟩ := missing
  finds.waits need (asks.absent step excludes)

/-- **And then at once.** Whatever stands in the way of the default lets an alternative go. Then whoever asks isn't left
waiting. -/
theorem Answers.decides {rules : Rule Thing → Prop} (answers : S.Answers rules) {default : Rule Thing}
    (rule : rules default) {s : State} (asked : default.redex ≤ S.holds s)
    (complete : ∀ x ∈ S.holds s - default.redex, default.closed x = true →
      ∃ ρ, rules ρ ∧ ρ.Enabled (S.holds s)) : ∃ σ t, rules σ ∧ S.Step s σ t := by
  by_cases free : Avoids (S.holds s - default.redex) default.closed
  · exact answers rule ⟨asked, free⟩
  · simp only [Avoids, not_forall] at free
    obtain ⟨x, there, closed⟩ := free
    obtain ⟨ρ, rule', ready⟩ := complete x there (by simpa using closed)
    exact answers rule' ready

/-- **Why nothing happens.** Where nothing more happens and all that a rule uses is there, something is there that it
excludes. -/
theorem Answers.held_up {rules : Rule Thing → Prop} (answers : S.Answers rules) {t : State}
    (rest : ∀ σ u, rules σ → ¬ S.Step t σ u) {ρ : Rule Thing} (rule : rules ρ) (there : ρ.redex ≤ S.holds t) :
    ∃ x ∈ S.holds t - ρ.redex, ρ.closed x = true := by
  by_contra free
  push Not at free
  obtain ⟨σ, u, rule', step⟩ := answers rule ⟨there, fun x member => by simpa using free x member⟩
  exact rest σ u rule' step

/-- **Whoever excludes nothing has no default.** What is enabled in one state goes in each state that holds more, also
where the message is there. -/
theorem Open.goes_beside_more {rules : Rule Thing → Prop} (possible : S.Open rules) {ρ : Rule Thing} (rule : rules ρ)
    (positive : ρ.Positive) {there : Multiset Thing} (ready : ρ.Enabled there) {s : State} (more : there ≤ S.holds s) :
    ∃ t, S.Step s ρ t :=
  possible rule ⟨ready.1.trans more, fun x _ => positive x⟩

end OneState

/-! ## Over a run -/

section Runs

variable {p q : Thing → Prop} [DecidablePred p] [DecidablePred q] {s t : State} {steps : List (Rule Thing)}

/-- The step brings something that satisfies `p`: it makes more of it than it takes. -/
def Brings (p : Thing → Prop) [DecidablePred p] (ρ : Rule Thing) : Prop := ρ.take.countP p < ρ.make.countP p

instance (ρ : Rule Thing) : Decidable (Brings p ρ) := inferInstanceAs (Decidable (_ < _))

/-- **Something of a kind stays** if no step takes more of it than it makes. -/
theorem Leaves.not_fewer (leaves : S.Leaves p) (run : S.Run s steps t)
    (kept : ∀ ρ ∈ steps, ρ.take.countP p ≤ ρ.make.countP p) : (S.holds s).countP p ≤ (S.holds t).countP p := by
  induction run with
  | nil => exact le_rfl
  | cons step _ ih =>
      have one := leaves step
      have here := kept _ List.mem_cons_self
      have later := ih fun ρ member => kept ρ (List.mem_cons_of_mem _ member)
      omega

variable [DecidableEq Thing]

/-- **What a step brings holds up all who exclude it**, from then on, as long as no step takes more of it than it
makes. -/
theorem AsksNow.excluded_since (asks : S.AsksNow) (leaves : S.Leaves p) (run : S.Run s steps t)
    (kept : ∀ ρ ∈ steps, ρ.take.countP p ≤ ρ.make.countP p) :
    steps.Pairwise fun ρ σ => Brings p ρ → ¬ ∀ x, p x → Excludes σ x := by
  induction run with
  | nil => exact .nil
  | @cons s m t ρ rest step run ih =>
      have keptLater : ∀ σ ∈ rest, σ.take.countP p ≤ σ.make.countP p := fun σ member =>
        kept σ (List.mem_cons_of_mem _ member)
      refine .cons (fun σ member brings excludes => ?_) (ih keptLater)
      obtain ⟨before, after, split⟩ := List.append_of_mem member
      subst split
      obtain ⟨m', first, later⟩ := Run.append_iff.mp run
      obtain ⟨_, step', _⟩ := Run.cons_iff.mp later
      have one := leaves step
      have still := leaves.not_fewer first fun τ inside => keptLater τ (List.mem_append_left _ inside)
      have some : 0 < (S.holds m').countP p := by
        unfold Brings at brings
        omega
      obtain ⟨x, there, satisfies⟩ := Multiset.countP_pos.mp some
      exact asks.absent step' (excludes x satisfies) there

/-- **Never both.** Each of two rules brings a mark and excludes the mark of the other. As long as no step takes more
marks than it makes, only one of them goes. -/
theorem AsksNow.never_both (asks : S.AsksNow) (leaves : S.Leaves p) (leaves' : S.Leaves q) (run : S.Run s steps t)
    (kept : ∀ τ ∈ steps, τ.take.countP p ≤ τ.make.countP p ∧ τ.take.countP q ≤ τ.make.countP q) {ρ σ : Rule Thing}
    (brings : Brings p ρ) (brings' : Brings q σ) (excludes : ∀ x, p x → Excludes σ x)
    (excludes' : ∀ x, q x → Excludes ρ x) (differ : ρ ≠ σ) : ¬ (ρ ∈ steps ∧ σ ∈ steps) := by
  rintro ⟨here, here'⟩
  have since := asks.excluded_since leaves run fun τ member => (kept τ member).1
  have since' := asks.excluded_since leaves' run fun τ member => (kept τ member).2
  obtain ⟨i, less, rfl⟩ := List.getElem_of_mem here
  obtain ⟨j, less', rfl⟩ := List.getElem_of_mem here'
  rcases Nat.lt_trichotomy i j with first | rfl | second
  · exact List.pairwise_iff_getElem.mp since i j less less' first brings excludes
  · exact differ rfl
  · exact List.pairwise_iff_getElem.mp since' j i less' less second brings' excludes'

/-- **Once**: a rule that brings a mark and excludes it goes only once, as long as no step takes more marks than it
makes. -/
theorem AsksNow.once (asks : S.AsksNow) (leaves : S.Leaves p) (run : S.Run s steps t)
    (kept : ∀ τ ∈ steps, τ.take.countP p ≤ τ.make.countP p) {ρ : Rule Thing} (brings : Brings p ρ)
    (excludes : ∀ x, p x → Excludes ρ x) : steps.Pairwise fun σ σ' => ¬ (σ = ρ ∧ σ' = ρ) :=
  (asks.excluded_since leaves run kept).imp fun since ⟨first, second⟩ =>
    since (first ▸ brings) (second ▸ excludes)

/-- **One of them goes.** The first of two rules was ready. Every step that is neither of the two leaves it ready: it
takes nothing that the first uses and makes nothing that it excludes. Then in a run after which neither is possible, one
of the two went. -/
theorem one_goes {rules : Rule Thing → Prop} (answers : S.Answers rules) {ρ σ : Rule Thing} (rule : rules ρ)
    (leaves : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) (spends : ∀ x, ρ.closed x = true → S.Spends (x = ·))
    (run : S.Run s steps t) (ready : ρ.Enabled (S.holds s))
    (others : ∀ τ ∈ steps, τ ≠ ρ → τ ≠ σ → (∀ x ∈ ρ.redex, x ∉ τ.take) ∧ ∀ x ∈ τ.make, ρ.closed x = false)
    (rest : ∀ τ u, rules τ → ¬ S.Step t τ u) : ρ ∈ steps ∨ σ ∈ steps := by
  by_contra none
  push Not at none
  have still : ∀ τ ∈ steps, (∀ x ∈ ρ.redex, x ∉ τ.take) ∧ ∀ x ∈ τ.make, ρ.closed x = false := fun τ member =>
    others τ member (fun same => none.1 (same ▸ member)) (fun same => none.2 (same ▸ member))
  have ready' : ρ.Enabled (S.holds t) := by
    refine enabled_after leaves spends run (fun x need => ?_) fun x closed => ?_
    · rw [taken_eq_zero_iff.mpr fun τ member takes => (still τ member).1 x need (takes_eq_iff.mp takes)]
      have := Multiset.count_le_of_le x ready.1
      omega
    · rw [made_eq_zero_iff.mpr fun τ member makes => by simp [(still τ member).2 x (makes_eq_iff.mp makes)] at closed]
      by_contra more
      have : x ∈ S.holds s - ρ.redex := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
      simp [ready.2 x this] at closed
  obtain ⟨τ, u, rule', step⟩ := answers rule ready'
  exact rest τ u rule' step

/-- **Exactly one of the two goes**, in every run after which neither is possible. -/
theorem exactly_one_goes {rules : Rule Thing → Prop} (answers : S.Answers rules) (asks : S.AsksNow)
    (leaves : S.Leaves p) (leaves' : S.Leaves q) {ρ σ : Rule Thing} (rule : rules ρ)
    (keeps : ∀ x ∈ ρ.redex, S.Leaves (x = ·)) (spends : ∀ x, ρ.closed x = true → S.Spends (x = ·))
    (run : S.Run s steps t) (ready : ρ.Enabled (S.holds s))
    (kept : ∀ τ ∈ steps, τ.take.countP p ≤ τ.make.countP p ∧ τ.take.countP q ≤ τ.make.countP q)
    (brings : Brings p ρ) (brings' : Brings q σ) (excludes : ∀ x, p x → Excludes σ x)
    (excludes' : ∀ x, q x → Excludes ρ x) (differ : ρ ≠ σ)
    (others : ∀ τ ∈ steps, τ ≠ ρ → τ ≠ σ → (∀ x ∈ ρ.redex, x ∉ τ.take) ∧ ∀ x ∈ τ.make, ρ.closed x = false)
    (rest : ∀ τ u, rules τ → ¬ S.Step t τ u) : ρ ∈ steps ↔ σ ∉ steps := by
  have never := asks.never_both leaves leaves' run kept brings brings' excludes excludes' differ
  have one := one_goes answers rule keeps spends run ready others rest
  exact ⟨fun here there => never ⟨here, there⟩, fun none => one.resolve_right none⟩

end Runs

/-! ## Or else -/

section OrElse

variable [DecidableEq Thing]

/-- **Or else**: the firings of `rules`, and beside them a default, which is given only where none of the alternatives
is possible. -/
def orElse (rules alternatives : Rule Thing → Prop) (default : Rule Thing) : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := ρ.Enabled s ∧ t = ρ.result s ∧ (rules ρ ∨ ρ = default ∧ ∀ σ, alternatives σ → ¬ σ.Enabled s)

variable (rules alternatives : Rule Thing → Prop) (default : Rule Thing)

theorem orElse_exact : (orElse rules alternatives default).Exact := fun _ _ _ step => ⟨step.1, step.2.1⟩

/-- **Whoever asks gets an answer at once**: an alternative if one is possible, and otherwise the default. -/
theorem orElse_decides {s : Multiset Thing} (among : ∀ ρ, alternatives ρ → rules ρ) (asked : default.Enabled s) :
    (∃ ρ t, alternatives ρ ∧ (orElse rules alternatives default).Step s ρ t) ∨
      (orElse rules alternatives default).Step s default (default.result s) := by
  by_cases some : ∃ ρ, alternatives ρ ∧ ρ.Enabled s
  · obtain ⟨ρ, alternative, ready⟩ := some
    exact Or.inl ⟨ρ, _, alternative, ready, rfl, Or.inl (among ρ alternative)⟩
  · push Not at some
    exact Or.inr ⟨asked, rfl, Or.inr ⟨rfl, some⟩⟩

variable {rules alternatives default}

/-- **Only if there is nothing now**: where the default is given, no alternative is possible. -/
theorem orElse_only_if_none {s t : Multiset Thing} (own : ¬ rules default)
    (step : (orElse rules alternatives default).Step s default t) :
    ∀ ρ u, alternatives ρ → ¬ (orElse rules alternatives default).Step s ρ u := by
  obtain ⟨_, _, rule | ⟨_, none⟩⟩ := step
  · exact absurd rule own
  · exact fun ρ _ alternative possible => none ρ alternative possible.1

/-- **Where each alternative needs something that the default excludes**, this is the absence: the steps are the firings
of the rules and of the default. -/
theorem orElse_step_iff (missing : ∀ ρ, alternatives ρ → ∃ x ∈ ρ.redex, Excludes default x) {s t : Multiset Thing}
    {ρ : Rule Thing} : (orElse rules alternatives default).Step s ρ t ↔
      (ofRules fun σ => rules σ ∨ σ = default).Step s ρ t := by
  constructor
  · rintro ⟨ready, result, rule | ⟨rfl, _⟩⟩
    · exact ⟨Or.inl rule, ready, result⟩
    · exact ⟨Or.inr rfl, ready, result⟩
  · rintro ⟨rule | rfl, ready, result⟩
    · exact ⟨ready, result, Or.inl rule⟩
    · refine ⟨ready, result, Or.inr ⟨rfl, fun σ alternative possible => ?_⟩⟩
      obtain ⟨x, need, excludes⟩ := missing σ alternative
      exact (ofRules_exact (· = ρ)).asksNow.absent (s := s) (t := ρ.result s) ⟨rfl, ready, rfl⟩ excludes
        (Multiset.mem_of_le possible.1 need)

end OrElse

end Interaction

/-! ## What happens without the conditions -/

namespace Controls

open Interaction

/-! ### A default -/

/-- Somebody asks for a message, gets it, or goes on with nothing. -/
inductive Ask where
  | asks
  | message
  | got
  | nothing
  deriving DecidableEq

open Ask

/-- The message is there, and whoever asks takes it. -/
def takesIt : Rule Ask := ⟨{asks, message}, 0, {got}, fun _ => false⟩

/-- No message is there, and whoever asks goes on. -/
def goesOn : Rule Ask := ⟨{asks}, 0, {nothing}, fun x => decide (x = message)⟩

theorem goesOn_excludes : Excludes goesOn message := by decide

/-- **With the conditions**: without a message the default, beside one the message and not the default. -/
theorem message_or_default : let S : Interaction (Multiset Ask) Ask := ofRules fun _ => True
    S.Step {asks} goesOn {nothing} ∧ S.Step {asks, message} takesIt {got} ∧
      ∀ t, ¬ S.Step {asks, message} goesOn t :=
  ⟨⟨trivial, by decide, by decide⟩, ⟨trivial, by decide, by decide⟩, fun _ step => absurd step.2.1 (by decide)⟩

/-- **Without `AsksNow`** the default is given beside a message that has come since the last look. -/
theorem default_needs_asksNow : ∃ S : Interaction (Multiset Ask × Multiset Ask) Ask, S.FindsEach ∧
    (∀ x, S.Spends (x = ·)) ∧ (∀ x, S.Leaves (x = ·)) ∧ ∃ s t u, S.Step s goesOn t ∧ S.Step s takesIt u := by
  have meets := outOfDate_meets (rules := fun _ : Rule Ask => True)
  exact ⟨_, meets.2.1, fun x => (meets.1 _).1, fun x => (meets.1 _).2, ({asks}, {asks, message}), _, _,
    Or.inr ⟨trivial, by decide, Or.inl (by decide), rfl⟩, Or.inr ⟨trivial, by decide, Or.inl (by decide), rfl⟩⟩

/-- **Without `Finds`** the alternative reads a message from memory where the default finds none. -/
theorem default_needs_finds : ∃ S : Interaction (Multiset Ask) Ask, S.AsksNow ∧ (∀ x, S.Spends (x = ·)) ∧
    (∀ x, S.Leaves (x = ·)) ∧ ∃ ρ : Rule Ask, message ∈ ρ.redex ∧ ∃ s t u, S.Step s goesOn t ∧ S.Step s ρ u := by
  have meets := fromMemory_meets (rules := fun _ : Rule Ask => True)
  exact ⟨_, meets.2.2.1, fun x => (meets.1 _).1, fun x => (meets.1 _).2, ⟨{asks}, {message}, {got}, fun _ => false⟩,
    by decide, {asks}, _, _, ⟨trivial, by decide, by decide, rfl⟩, ⟨trivial, by decide, by decide, rfl⟩⟩

/-- **Without `Answers`** whoever asks may wait, though nothing is in the way. -/
theorem decides_needs_answers : ∃ S : Interaction (Multiset Ask) Ask, S.Exact ∧ goesOn.redex ≤ S.holds {asks} ∧
    (∀ x ∈ S.holds {asks} - goesOn.redex, goesOn.closed x = false) ∧ ∀ σ t, ¬ S.Step {asks} σ t :=
  ⟨choosy (fun _ => True) fun _ _ => False, choosy_exact _, by decide, by decide, fun _ _ step => step.2.2.2⟩

/-- **If the default excludes something that no alternative takes**, whoever asks waits beside it. -/
theorem decides_needs_complete : let rules : Rule Ask → Prop := (· = goesOn)
    (ofRules rules).Answers rules ∧ goesOn.redex ≤ (ofRules rules).holds {asks, message} ∧
      ∀ σ t, ¬ (ofRules rules).Step {asks, message} σ t :=
  ⟨(ofRules_open _).answers, by decide, fun σ _ ⟨rule, ready, _⟩ =>
    absurd (rule ▸ ready : goesOn.Enabled {asks, message}) (by decide)⟩

/-- **A rule that excludes something** doesn't go wherever there is more. -/
theorem beside_more_needs_positive : ∃ ρ : Rule Ask, ∃ s s' : Multiset Ask, ρ.Enabled s ∧ s ≤ s' ∧
    ∀ t, ¬ (ofRules fun _ => True).Step s' ρ t :=
  ⟨goesOn, {asks}, {asks, message}, by decide, by decide, fun _ step => absurd step.2.1 (by decide)⟩

/-- **No list of excluded things says that two messages aren't there together.** A default for a join would have to go
beside the one, and beside the other, and not beside both. -/
theorem no_exclusion_for_a_join : ¬ ∃ default : Rule SmallWorld.Item, default.redex = {.first} ∧
    ∀ s, .first ∈ s → (default.Enabled s ↔ ¬ (SmallWorld.joins .first .gotFirst).Enabled s) := by
  rintro ⟨default, uses, right⟩
  have beside : ∀ x : SmallWorld.Item, x = .early ∨ x = .late → default.closed x = false := by
    rintro x (rfl | rfl)
    · exact ((right {.first, .early} (by decide)).mpr (by decide)).2 _ (by rw [uses]; decide)
    · exact ((right {.first, .late} (by decide)).mpr (by decide)).2 _ (by rw [uses]; decide)
  refine (right {.first, .early, .late} (by decide)).mp ⟨by rw [uses]; decide, fun x there => beside x ?_⟩ (by decide)
  have rest : ({.first, .early, .late} : Multiset SmallWorld.Item) - {.first} = {.early, .late} := by decide
  rw [uses, rest] at there
  simpa using there

/-! ### Two who want to be alone -/

/-- Two who wait outside, the marks that they are inside, and tasks that will make the marks. -/
inductive Room where
  | left
  | right
  | leftIn
  | rightIn
  | leftComes
  | rightComes
  deriving DecidableEq

open Room

/-- Each goes in only while the other isn't inside, and makes its mark in this step. -/
def leftGoes : Rule Room := ⟨{left}, 0, {leftIn}, fun x => decide (x = rightIn)⟩
def rightGoes : Rule Room := ⟨{right}, 0, {rightIn}, fun x => decide (x = leftIn)⟩

abbrev all : Interaction (Multiset Room) Room := ofRules fun _ => True

theorem left_not_right : leftGoes ≠ rightGoes := fun same => absurd (congrArg Rule.take same) (by decide)

/-- **With the conditions**: either can be the one, and in every run that ends exactly one goes in. -/
theorem one_goes_in : let S : Interaction (Multiset Room) Room := ofRules fun ρ => ρ = leftGoes ∨ ρ = rightGoes
    S.Step {left, right} leftGoes {right, leftIn} ∧ S.Step {left, right} rightGoes {left, rightIn} ∧
      ∀ steps t, S.Ends {left, right} steps t → (leftGoes ∈ steps ↔ rightGoes ∉ steps) := by
  refine ⟨⟨Or.inl rfl, by decide, by decide⟩, ⟨Or.inr rfl, by decide, by decide⟩, fun steps t ⟨run, rest⟩ => ?_⟩
  have only := fun ρ => ofRules_rule (ρ := ρ) _ run
  refine exactly_one_goes (p := (leftIn = ·)) (q := (rightIn = ·)) (ofRules_open _).answers (ofRules_exact _).asksNow
    ((ofRules_exact _).leaves _) ((ofRules_exact _).leaves _) (Or.inl rfl) (fun _ _ => (ofRules_exact _).leaves _)
    (fun _ _ => (ofRules_exact _).spends _) run (by decide) (fun τ member => ?_) (by decide) (by decide)
    (by rintro _ rfl; decide) (by rintro _ rfl; decide) left_not_right (fun τ member other other' => ?_)
    fun τ u _ => rest τ u
  · rcases only τ member with rfl | rfl <;> decide
  · rcases only τ member with rfl | rfl
    · exact absurd rfl other
    · exact absurd rfl other'

/-- **Without `AsksNow`** both go in: each looks at a state that is out of date. -/
theorem never_both_needs_asksNow : ∃ S : Interaction (Multiset Room × Multiset Room) Room, S.FindsEach ∧
    (∀ x, S.Spends (x = ·)) ∧ (∀ x, S.Leaves (x = ·)) ∧ ∃ s t, S.Run s [leftGoes, rightGoes] t ∧
      S.holds t = {leftIn, rightIn} := by
  have meets := outOfDate_meets (rules := fun _ : Rule Room => True)
  exact ⟨_, meets.2.1, fun x => (meets.1 _).1, fun x => (meets.1 _).2, ({left, right}, {left, right}),
    ({left, right}, {leftIn, rightIn}), .cons (m := ({left, right}, {right, leftIn}))
      (Or.inr ⟨trivial, by decide, Or.inl (by decide), by decide⟩)
      (.cons (Or.inr ⟨trivial, by decide, Or.inl (by decide), by decide⟩) (.nil _)), rfl⟩

/-- **Without `Leaves`** both go in: the first mark is lost. -/
theorem never_both_needs_leaves : ∃ S : Interaction (Multiset Room) Room, S.FindsEach ∧ S.AsksNow ∧
    (∀ x, S.Spends (x = ·)) ∧ S.Leaves (rightIn = ·) ∧ ∃ s t, S.Run s [leftGoes, rightGoes] t := by
  have meets := losing_meets (rules := fun _ : Rule Room => True) fun _ => {leftIn}
  exact ⟨_, meets.2.2.1, meets.2.2.2.1, fun x => meets.1 _, meets.2.1 _ (fun _ => by decide), {left, right}, {rightIn},
    .cons (m := {right}) ⟨trivial, by decide, by decide⟩ (.cons ⟨trivial, by decide, by decide⟩ (.nil _))⟩

/-- **When the first has gone out again**, and taken its mark, the other goes in. -/
theorem never_both_needs_kept : ∃ out : Rule Room, leftIn ∈ out.take ∧
    all.Run {left, right} [leftGoes, out, rightGoes] {rightIn} :=
  ⟨⟨{leftIn}, 0, 0, fun _ => false⟩, by decide, .cons (m := {right, leftIn}) ⟨trivial, by decide, by decide⟩
    (.cons (m := {right}) ⟨trivial, by decide, by decide⟩ (.cons ⟨trivial, by decide, by decide⟩ (.nil _)))⟩

/-- **A rule that uses the mark itself** isn't held up by it. -/
theorem never_both_needs_unused : ∃ σ : Rule Room, σ.closed leftIn = true ∧ rightIn ∈ σ.make ∧
    all.Run {left, right} [leftGoes, σ] {leftIn, rightIn} :=
  ⟨⟨{right}, {leftIn}, {rightIn}, fun x => decide (x = leftIn)⟩, by decide, by decide,
    .cons (m := {right, leftIn}) ⟨trivial, by decide, by decide⟩ (.cons ⟨trivial, by decide, by decide⟩ (.nil _))⟩

/-- Each finds that the other isn't inside, and leaves a task, which makes the mark. -/
def leftAsks : Rule Room := ⟨{left}, 0, {leftComes}, fun x => decide (x = rightIn)⟩
def rightAsks : Rule Room := ⟨{right}, 0, {rightComes}, fun x => decide (x = leftIn)⟩
def leftArrives : Rule Room := ⟨{leftComes}, 0, {leftIn}, fun _ => false⟩
def rightArrives : Rule Room := ⟨{rightComes}, 0, {rightIn}, fun _ => false⟩

/-- **A mark that is made after the step comes too late.** Every condition is met, and both are inside. -/
theorem mark_too_late : all.Run {left, right} [leftAsks, rightAsks, leftArrives, rightArrives] {leftIn, rightIn} :=
  .cons (m := {right, leftComes}) ⟨trivial, by decide, by decide⟩
    (.cons (m := {leftComes, rightComes}) ⟨trivial, by decide, by decide⟩
      (.cons (m := {rightComes, leftIn}) ⟨trivial, by decide, by decide⟩
        (.cons ⟨trivial, by decide, by decide⟩ (.nil _))))

/-- Somebody comes in on the left, or is inside there. -/
abbrev OnTheLeft (x : Room) : Prop := x = leftIn ∨ x = leftComes
abbrev OnTheRight (x : Room) : Prop := x = rightIn ∨ x = rightComes

/-- Each also asks that the task of the other isn't there. -/
def leftAsksWell : Rule Room := ⟨{left}, 0, {leftComes}, fun x => decide (OnTheRight x)⟩
def rightAsksWell : Rule Room := ⟨{right}, 0, {rightComes}, fun x => decide (OnTheLeft x)⟩

/-- **Who excludes the task as well** is alone, though the mark is still made after the step. -/
theorem mark_and_task (rules : Rule Room → Prop) (only : ∀ ρ, rules ρ →
      ρ = leftAsksWell ∨ ρ = rightAsksWell ∨ ρ = leftArrives ∨ ρ = rightArrives) {s t : Multiset Room}
    {steps : List (Rule Room)} (run : (ofRules rules).Run s steps t) :
    ¬ (leftAsksWell ∈ steps ∧ rightAsksWell ∈ steps) := by
  refine (ofRules_exact rules).asksNow.never_both (p := OnTheLeft) (q := OnTheRight) ((ofRules_exact _).leaves _)
    ((ofRules_exact _).leaves _) run (fun τ member => ?_) (by decide) (by decide) ?_ ?_
    fun same => absurd (congrArg Rule.take same) (by decide)
  · rcases only τ (ofRules_rule _ run member) with rfl | rfl | rfl | rfl <;> decide
  · rintro x (rfl | rfl) <;> decide
  · rintro x (rfl | rfl) <;> decide

/-! ### One of them goes -/

/-- Something happens that has nothing to do with the two. -/
def elsewhere : Rule Room := ⟨{leftComes}, 0, 0, fun _ => false⟩

/-- Neither of the two is possible. -/
abbrev Neither (S : Interaction (Multiset Room) Room) (t : Multiset Room) : Prop :=
  (∀ u, ¬ S.Step t leftGoes u) ∧ ∀ u, ¬ S.Step t rightGoes u

/-- **Without `Answers`** nobody goes, though nothing is in the way. -/
theorem one_goes_needs_answers : ∃ S : Interaction (Multiset Room) Room, S.Exact ∧
    leftGoes.Enabled (S.holds {left, right}) ∧ Neither S {left, right} :=
  ⟨choosy (fun _ => True) fun _ _ => False, choosy_exact _, by decide, fun _ step => step.2.2.2,
    fun _ step => step.2.2.2⟩

/-- **Without `Leaves`** both are lost while something else happens. -/
theorem one_goes_needs_leaves : ∃ S : Interaction (Multiset Room) Room, S.Open (fun _ => True) ∧ S.FindsEach ∧
    S.AsksNow ∧ (∀ x, S.Spends (x = ·)) ∧ leftGoes.Enabled (S.holds {left, right, leftComes}) ∧
      ∃ t, S.Run {left, right, leftComes} [elsewhere] t ∧ Neither S t := by
  have meets := losing_meets (rules := fun _ : Rule Room => True) fun _ => {left, right}
  exact ⟨_, meets.2.2.2.2, meets.2.2.1, meets.2.2.2.1, fun x => meets.1 _, by decide, 0,
    .cons ⟨trivial, by decide, by decide⟩ (.nil _), fun _ step => absurd step.2.1 (by decide),
    fun _ step => absurd step.2.1 (by decide)⟩

/-- **Without `Spends`** marks come from nowhere while something else happens, and hold up both. -/
theorem one_goes_needs_spends : ∃ S : Interaction (Multiset Room) Room, S.Open (fun _ => True) ∧ S.FindsEach ∧
    S.AsksNow ∧ (∀ x, S.Leaves (x = ·)) ∧ leftGoes.Enabled (S.holds {left, right, leftComes}) ∧
      ∃ t, S.Run {left, right, leftComes} [elsewhere] t ∧ Neither S t := by
  have meets := repeating_meets (rules := fun _ : Rule Room => True) fun _ => {leftIn, rightIn}
  exact ⟨_, meets.2.2.2.2, meets.2.2.1, meets.2.2.2.1, fun x => meets.2.1 _, by decide, {left, right, leftIn, rightIn},
    .cons ⟨trivial, by decide, by decide⟩ (.nil _), fun _ step => absurd step.2.1 (by decide),
    fun _ step => absurd step.2.1 (by decide)⟩

/-- **If somebody else takes both away**, neither goes. -/
theorem one_goes_needs_others : ∃ away : Rule Room, left ∈ away.take ∧ leftGoes.Enabled (all.holds {left, right}) ∧
    ∃ t, all.Run {left, right} [away] t ∧ Neither all t :=
  ⟨⟨{left, right}, 0, 0, fun _ => false⟩, by decide, by decide, 0, .cons ⟨trivial, by decide, by decide⟩ (.nil _),
    fun _ step => absurd step.2.1 (by decide), fun _ step => absurd step.2.1 (by decide)⟩

/-! ### Once -/

/-- Something that is made only if it isn't there. -/
def madeOnce : Rule Room := ⟨0, 0, {leftIn}, fun x => decide (x = leftIn)⟩

/-- **With the conditions** it is made once, however often it is asked for. -/
theorem made_only_once {t : Multiset Room} {steps : List (Rule Room)}
    (run : (ofRules (· = madeOnce)).Run {left} steps t) : steps.Pairwise fun σ σ' => ¬ (σ = madeOnce ∧ σ' = madeOnce) :=
  (ofRules_exact _).asksNow.once (p := (leftIn = ·)) ((ofRules_exact _).leaves _) run
    (fun τ member => by rw [ofRules_rule _ run member]; decide) (by decide) (by rintro _ rfl; decide)

/-- **If it doesn't exclude what it makes**, it is made as often as anybody likes. -/
theorem once_needs_excludes : ∃ ρ : Rule Room, leftIn ∈ ρ.make ∧ all.Run {left} [ρ, ρ] {left, leftIn, leftIn} :=
  ⟨⟨0, 0, {leftIn}, fun _ => false⟩, by decide, .cons (m := {left, leftIn}) ⟨trivial, by decide, by decide⟩
    (.cons ⟨trivial, by decide, by decide⟩ (.nil _))⟩

end Controls

#print axioms Interaction.AsksNow.default_only_if_none
#print axioms Interaction.Answers.decides
#print axioms Interaction.Answers.held_up
#print axioms Interaction.Open.goes_beside_more
#print axioms Interaction.AsksNow.excluded_since
#print axioms Interaction.AsksNow.never_both
#print axioms Interaction.AsksNow.once
#print axioms Interaction.one_goes
#print axioms Interaction.exactly_one_goes
#print axioms Interaction.orElse_decides
#print axioms Interaction.orElse_only_if_none
#print axioms Interaction.orElse_step_iff
#print axioms Controls.message_or_default
#print axioms Controls.no_exclusion_for_a_join
#print axioms Controls.one_goes_in
#print axioms Controls.mark_too_late
#print axioms Controls.mark_and_task
#print axioms Controls.made_only_once

end Mettapedia.GSLT.Coordination.InteractionLaws
