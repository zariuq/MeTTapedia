module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts

/-!
# Each condition can fail alone

Take a set of rules and let something go wrong with it. Each system here lacks one of the conditions on
interactions and meets the others, whatever the rules are. So no condition follows from the others, and a law
that needs one can be tested by the system that lacks it.

| system | what goes wrong | what it lacks |
|---|---|---|
| `repeating` | with each step some things appear that nobody made: a message is delivered and stays under way |
`Spends` |
| `losing` | with each step some things disappear that nobody took: a network drops them, a mailbox is emptied |
`Leaves` |
| `onCredit` | a step may take what it makes itself | `Finds`, for what is taken |
| `fromMemory` | a step reads what it remembers, without a look whether it is still there | `Finds`, for what is read |
| `sharing` | two reads of a step may find the same thing | `FindsEach` |
| `outOfDate` | what must not be there was asked at an earlier look | `AsksNow` |
| `choosy` | somebody chooses among the possible steps | `Open`, and `Answers` if at times nothing is allowed |

`sharing` and `choosy` are no faults: reads that share are a choice, which `transform` makes and Constraint
Handling Rules do not, and every scheduler chooses. They only show what must not be concluded.

The small world at the end, two messages and two receivers, is where the laws are tested.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids avoids_none)

universe v

instance {Thing : Type v} [DecidableEq Thing] (ρ : Rule Thing) (s : Multiset Thing) : Decidable (ρ.Enabled s) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace Interaction

variable {Thing : Type v} [DecidableEq Thing] (rules : Rule Thing → Prop)

/-! ## The systems -/

/-- **Repeats**: with a step of the rule `ρ`, `extra ρ` appears. -/
def repeating (extra : Rule Thing → Multiset Thing) : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.Enabled s ∧ t = ρ.result s + extra ρ

/-- **Loses**: with a step of the rule `ρ`, `lost ρ` disappears, as far as it is there. -/
def losing (lost : Rule Thing → Multiset Thing) : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.Enabled s ∧ t = ρ.result s - lost ρ

/-- **On credit**: what a step makes may serve for what it takes. -/
def onCredit : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.take ≤ s + ρ.make ∧ (∀ x ∈ ρ.keep, x ∈ s - ρ.take) ∧
    Avoids (s - ρ.redex) ρ.closed ∧ t = s + ρ.make - ρ.take

/-- **Reads from memory**: nobody looks whether what is read is there. -/
def fromMemory : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.take ≤ s ∧ Avoids (s - ρ.redex) ρ.closed ∧ t = ρ.result s

/-- **Reads may share**: each thing that is read is there beside what is taken. -/
def sharing : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.take ≤ s ∧ (∀ x ∈ ρ.keep, x ∈ s - ρ.take) ∧ Avoids (s - ρ.redex) ρ.closed ∧
    t = ρ.result s

/-- The step that takes, reads and makes nothing. -/
def silent : Rule Thing := ⟨0, 0, 0, fun _ => false⟩

/-- **Out of date**: the state remembers what a look saw. What must not be there was absent at that look, or is
absent now. -/
def outOfDate : Interaction (Multiset Thing × Multiset Thing) Thing where
  holds := Prod.snd
  Step s ρ t := (ρ = silent ∧ t = (s.2, s.2)) ∨ (rules ρ ∧ ρ.redex ≤ s.2 ∧
    (Avoids (s.1 - ρ.redex) ρ.closed ∨ Avoids (s.2 - ρ.redex) ρ.closed) ∧ t = (s.1, ρ.result s.2))

/-- **Chooses**: of the steps that are possible, only those that somebody allows are made. -/
def choosy (allowed : Multiset Thing → Rule Thing → Prop) : Interaction (Multiset Thing) Thing where
  holds := id
  Step s ρ t := rules ρ ∧ ρ.Enabled s ∧ t = ρ.result s ∧ allowed s ρ

/-! ## What each of them meets -/

variable {rules}

theorem repeating_meets (extra : Rule Thing → Multiset Thing) :
    (∀ (p : Thing → Prop) [DecidablePred p], (∀ ρ, ∀ x ∈ extra ρ, ¬ p x) → (repeating rules extra).Spends p) ∧
      (∀ (p : Thing → Prop) [DecidablePred p], (repeating rules extra).Leaves p) ∧
      (repeating rules extra).FindsEach ∧ (repeating rules extra).AsksNow ∧ (repeating rules extra).Open rules := by
  have balance : ∀ {s : Multiset Thing} {ρ : Rule Thing}, ρ.Enabled s → ρ.result s + ρ.take = s + ρ.make :=
    fun {s ρ} enabled => (ofRules_exact (fun _ => True)).balance (s := s) (ρ := ρ) ⟨trivial, enabled, rfl⟩
  refine ⟨fun p _ none => ?_, fun p _ => leaves_of_le (fun s ρ t step => ?_) p, fun s ρ t step => step.2.1.1,
    fun s ρ t step => step.2.1.2, fun s ρ rule enabled => ⟨_, rule, enabled, rfl⟩⟩
  · rintro s ρ t ⟨_, enabled, rfl⟩
    have counts := congrArg (Multiset.countP p) (balance enabled)
    have nothing : (extra ρ).countP p = 0 := Multiset.countP_eq_zero.mpr (none ρ)
    simp only [Multiset.countP_add] at counts
    change (ρ.result s + extra ρ).countP p + _ ≤ s.countP p + _
    rw [Multiset.countP_add]
    omega
  · obtain ⟨_, enabled, rfl⟩ := step
    change s + ρ.make ≤ ρ.result s + extra ρ + ρ.take
    rw [← balance enabled, add_right_comm]
    exact Multiset.le_add_right _ _

theorem losing_meets (lost : Rule Thing → Multiset Thing) :
    (∀ (p : Thing → Prop) [DecidablePred p], (losing rules lost).Spends p) ∧
      (∀ (p : Thing → Prop) [DecidablePred p], (∀ ρ, ∀ x ∈ lost ρ, ¬ p x) → (losing rules lost).Leaves p) ∧
      (losing rules lost).FindsEach ∧ (losing rules lost).AsksNow ∧ (losing rules lost).Open rules := by
  have balance : ∀ {s : Multiset Thing} {ρ : Rule Thing}, ρ.Enabled s → ρ.result s + ρ.take = s + ρ.make :=
    fun {s ρ} enabled => (ofRules_exact (fun _ => True)).balance (s := s) (ρ := ρ) ⟨trivial, enabled, rfl⟩
  refine ⟨fun p _ => spends_of_le (fun s ρ t step => ?_) p, fun p _ none => ?_, fun s ρ t step => step.2.1.1,
    fun s ρ t step => step.2.1.2, fun s ρ rule enabled => ⟨_, rule, enabled, rfl⟩⟩
  · obtain ⟨_, enabled, rfl⟩ := step
    change ρ.result s - lost ρ + ρ.take ≤ s + ρ.make
    rw [← balance enabled]
    exact Multiset.add_le_add_right (Multiset.sub_le_self _ _)
  · rintro s ρ t ⟨_, enabled, rfl⟩
    have counts := congrArg (Multiset.countP p) (balance enabled)
    have nothing : (lost ρ).countP p = 0 := Multiset.countP_eq_zero.mpr (none ρ)
    have still : (ρ.result s).countP p ≤ (ρ.result s - lost ρ).countP p + (lost ρ).countP p := by
      rw [← Multiset.countP_add]
      exact Multiset.countP_le_of_le p le_tsub_add
    simp only [Multiset.countP_add] at counts
    change s.countP p + _ ≤ (ρ.result s - lost ρ).countP p + _
    omega

theorem onCredit_meets :
    (∀ (p : Thing → Prop) [DecidablePred p], (onCredit rules).Spends p ∧ (onCredit rules).Leaves p) ∧
      (∀ s ρ t, (onCredit rules).Step s ρ t → ∀ x ∈ ρ.keep, x ∈ s - ρ.take) ∧
      (onCredit rules).AsksNow ∧ (onCredit rules).Open rules := by
  have balance : ∀ {s t : Multiset Thing} {ρ : Rule Thing}, (onCredit rules).Step s ρ t →
      t + ρ.take = s + ρ.make := by
    rintro s _ ρ ⟨_, covered, _, _, rfl⟩
    exact tsub_add_cancel_of_le covered
  refine ⟨fun p _ => ⟨spends_of_le (fun s ρ t step => (balance step).le) p,
    leaves_of_le (fun s ρ t step => (balance step).ge) p⟩, fun s ρ t step => step.2.2.1,
    fun s ρ t step => step.2.2.2.1, fun s ρ rule enabled => ?_⟩
  have finds := ((ofRules_exact (fun _ => True)).finds) (s := s) (ρ := ρ) ⟨trivial, enabled, rfl⟩
  exact ⟨_, rule, finds.1.trans (Multiset.le_add_right _ _), finds.2, enabled.2, rfl⟩

theorem fromMemory_meets :
    (∀ (p : Thing → Prop) [DecidablePred p], (fromMemory rules).Spends p ∧ (fromMemory rules).Leaves p) ∧
      (∀ s ρ t, (fromMemory rules).Step s ρ t → ρ.take ≤ s) ∧
      (fromMemory rules).AsksNow ∧ (fromMemory rules).Open rules := by
  have balance : ∀ {s t : Multiset Thing} {ρ : Rule Thing}, (fromMemory rules).Step s ρ t →
      t + ρ.take = s + ρ.make := by
    rintro s _ ρ ⟨_, there, _, rfl⟩
    rw [Rule.result, add_right_comm, tsub_add_cancel_of_le there]
  exact ⟨fun p _ => ⟨spends_of_le (fun s ρ t step => (balance step).le) p,
    leaves_of_le (fun s ρ t step => (balance step).ge) p⟩, fun s ρ t step => step.2.1,
    fun s ρ t step => step.2.2.1, fun s ρ rule enabled =>
      ⟨_, rule, (ρ.take_le_redex).trans enabled.1, enabled.2, rfl⟩⟩

theorem sharing_meets :
    (∀ (p : Thing → Prop) [DecidablePred p], (sharing rules).Spends p ∧ (sharing rules).Leaves p) ∧
      (sharing rules).Finds ∧ (sharing rules).AsksNow ∧ (sharing rules).Open rules := by
  have balance : ∀ {s t : Multiset Thing} {ρ : Rule Thing}, (sharing rules).Step s ρ t →
      t + ρ.take = s + ρ.make := by
    rintro s _ ρ ⟨_, there, _, _, rfl⟩
    rw [Rule.result, add_right_comm, tsub_add_cancel_of_le there]
  refine ⟨fun p _ => ⟨spends_of_le (fun s ρ t step => (balance step).le) p,
    leaves_of_le (fun s ρ t step => (balance step).ge) p⟩, fun s ρ t step => ⟨step.2.1, step.2.2.1⟩,
    fun s ρ t step => step.2.2.2.1, fun s ρ rule enabled => ?_⟩
  have finds := ((ofRules_exact (fun _ => True)).finds) (s := s) (ρ := ρ) ⟨trivial, enabled, rfl⟩
  exact ⟨_, rule, finds.1, finds.2, enabled.2, rfl⟩

theorem outOfDate_meets :
    (∀ (p : Thing → Prop) [DecidablePred p], (outOfDate rules).Spends p ∧ (outOfDate rules).Leaves p) ∧
      (outOfDate rules).FindsEach ∧ (outOfDate rules).Open rules := by
  have balance : ∀ {s t : Multiset Thing × Multiset Thing} {ρ : Rule Thing}, (outOfDate rules).Step s ρ t →
      t.2 + ρ.take = s.2 + ρ.make := by
    rintro s _ ρ (⟨rfl, rfl⟩ | ⟨_, there, _, rfl⟩)
    · rfl
    · have fits : ρ.take ≤ s.2 := (ρ.take_le_redex).trans there
      change ρ.result s.2 + ρ.take = _
      rw [Rule.result, add_right_comm, tsub_add_cancel_of_le fits]
  refine ⟨fun p _ => ⟨spends_of_le (fun s ρ t step => (balance step).le) p,
    leaves_of_le (fun s ρ t step => (balance step).ge) p⟩, ?_, fun s ρ rule enabled =>
      ⟨_, Or.inr ⟨rule, enabled.1, Or.inr enabled.2, rfl⟩⟩⟩
  rintro s ρ t (⟨rfl, _⟩ | ⟨_, there, _⟩)
  · exact Multiset.zero_le _
  · exact there

/-- **Whoever chooses among the possible steps stays within the system.** So it meets every other condition. -/
theorem choosy_within (allowed : Multiset Thing → Rule Thing → Prop) :
    Within (choosy rules allowed) (ofRules rules) id :=
  ⟨fun _ => rfl, fun _ _ _ step => ⟨step.1, step.2.1, step.2.2.1⟩⟩

theorem choosy_exact (allowed : Multiset Thing → Rule Thing → Prop) : (choosy rules allowed).Exact :=
  (choosy_within allowed).exact (ofRules_exact rules)

/-- **Whoever always allows some step answers**: a favourite, or the oldest message first. -/
theorem choosy_answers {allowed : Multiset Thing → Rule Thing → Prop}
    (some_ : ∀ s ρ, rules ρ → ρ.Enabled s → ∃ σ, rules σ ∧ σ.Enabled s ∧ allowed s σ) :
    (choosy rules allowed).Answers rules := fun s ρ rule ready =>
  let ⟨σ, rule', ready', allows⟩ := some_ s ρ rule ready
  ⟨σ, _, rule', rule', ready', rfl, allows⟩

end Interaction

/-! ## A small world -/

namespace SmallWorld

/-- Two messages, two receivers, and what the receivers say. -/
inductive Item where
  | early
  | late
  | first
  | second
  | gotFirst
  | gotSecond
  deriving DecidableEq

open Item Interaction

/-- The item is a message. -/
abbrev Message (x : Item) : Prop := x = early ∨ x = late

/-- The item is a receiver. -/
abbrev Receiver (x : Item) : Prop := x = first ∨ x = second

/-- The receiver takes the message and is done. -/
def gets (receiver message answer : Item) : Rule Item := ⟨{receiver, message}, 0, {answer}, fun _ => false⟩

/-- The receiver reads the message and is done. -/
def sees (receiver message answer : Item) : Rule Item := ⟨{receiver}, {message}, {answer}, fun _ => false⟩

/-- The receiver takes the message and stays. -/
def serves (receiver message answer : Item) : Rule Item := ⟨{message}, {receiver}, {answer}, fun _ => false⟩

/-- The receiver takes both messages at once. -/
def joins (receiver answer : Item) : Rule Item := ⟨{receiver, early, late}, 0, {answer}, fun _ => false⟩

/-- The receiver answers only if the item isn't there. -/
def ifAbsent (item receiver answer : Item) : Rule Item := ⟨{receiver}, 0, {answer}, fun x => decide (x = item)⟩

/-- **A favourite answers and isn't open**: where the first receiver can get the message, the second doesn't. -/
theorem favourite_answers :
    let rules : Rule Item → Prop := fun ρ => ρ = gets first early gotFirst ∨ ρ = gets second early gotSecond
    let S := choosy rules fun s ρ => first ∈ s → first ∈ ρ.take
    S.Exact ∧ S.Answers rules ∧ ¬ S.Open rules := by
  refine ⟨choosy_exact _, choosy_answers fun s ρ rule ready => ?_, fun possible => ?_⟩
  · by_cases there : first ∈ s
    · rcases rule with rfl | rfl
      · exact ⟨_, Or.inl rfl, ready, fun _ => by decide⟩
      · refine ⟨_, Or.inl rfl, ⟨?_, fun _ _ => rfl⟩, fun _ => by decide⟩
        have message : early ∈ s := Multiset.mem_of_le ready.1 (by decide)
        change first ::ₘ early ::ₘ 0 ≤ s
        exact (Multiset.cons_le_of_notMem (by decide)).mpr ⟨there, Multiset.singleton_le.mpr message⟩
    · exact ⟨ρ, rule, ready, fun here => absurd here there⟩
  · obtain ⟨_, _, _, _, allowed⟩ := possible (s := {early, first, second}) (Or.inr rfl) (by decide)
    exact absurd (allowed (by decide)) (by decide)

/-- **No condition follows from the others.** Each system, with one small rule, lacks what the table says. -/
theorem each_alone :
    ¬ (repeating (· = gets first early gotFirst) fun _ => {early}).Spends (early = ·) ∧
      ¬ (losing (· = gets first early gotFirst) fun _ => {late}).Leaves (late = ·) ∧
      ¬ (onCredit (· = gets first early first)).Finds ∧
      ¬ (fromMemory (· = sees first early gotFirst)).Finds ∧
      ¬ (sharing (· = ⟨{first}, {early, early}, {gotFirst}, fun _ => false⟩)).FindsEach ∧
      ¬ (outOfDate (· = ifAbsent early first gotFirst)).AsksNow ∧
      ¬ (choosy (· = gets first early gotFirst) fun _ _ => False).Open (· = gets first early gotFirst) := by
  refine ⟨fun spends => ?_, fun leaves => ?_, fun finds => ?_, fun finds => ?_, fun each => ?_, fun asks => ?_,
    fun possible => ?_⟩
  · exact absurd (spends (s := {first, early}) (t := {gotFirst, early}) ⟨rfl, by decide, by decide⟩) (by decide)
  · exact absurd (leaves (s := {first, early, late}) (t := {gotFirst}) ⟨rfl, by decide, by decide⟩) (by decide)
  · exact absurd (finds (s := {early}) (t := 0) ⟨rfl, by decide, by decide, by decide, by decide⟩).1 (by decide)
  · exact absurd (finds (s := {first}) (t := {gotFirst}) ⟨rfl, by decide, by decide, by decide⟩).2 (by decide)
  · exact absurd (each (s := {first, early}) (t := {gotFirst, early})
      ⟨rfl, by decide, by decide, by decide, by decide⟩) (by decide)
  · exact absurd (asks (s := (0, {first, early})) (t := (0, {gotFirst, early}))
      (Or.inr ⟨rfl, by decide, Or.inl (by decide), by decide⟩)) (by decide)
  · obtain ⟨_, _, _, _, never⟩ := possible (s := {first, early}) rfl (by decide)
    exact never

end SmallWorld

#print axioms Interaction.repeating_meets
#print axioms Interaction.losing_meets
#print axioms Interaction.onCredit_meets
#print axioms Interaction.fromMemory_meets
#print axioms Interaction.sharing_meets
#print axioms Interaction.outOfDate_meets
#print axioms Interaction.choosy_exact
#print axioms Interaction.choosy_answers
#print axioms SmallWorld.favourite_answers
#print axioms SmallWorld.each_alone

end Mettapedia.GSLT.Coordination.InteractionLaws
