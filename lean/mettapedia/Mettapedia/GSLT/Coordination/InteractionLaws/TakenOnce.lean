module

public import Mettapedia.GSLT.Coordination.InteractionLaws.EachConditionAlone

/-!
# One message goes to one receiver

What the steps of a run can take, together.

* **At most one step takes it** (`Spends.one_taker`, `Spends.never_both`). A thing that is there once and is not made
  again is taken by at most one step of a run. For a message this says that of two receivers at most one gets it; for
  a receiver, that it gets at most one message; for whoever waits, that an answer and a cancellation do not both find
  it. The condition is `Spends`. With `Open` either receiver can be the one (`Open.either_never_both`).
* **What is passed over stays** (`passed_over_stay`). If no step takes more messages than receivers, then as many
  messages stay as there are more of them than receivers. So of two messages for one receiver one stays. The
  conditions are `Leaves` for the messages and `Spends` for the receivers.
* **Messages and receivers meet in pairs** (`meetings`). If moreover the run ends where no message is left beside a
  receiver, then the number of meetings is the smaller of the two numbers. One message and two receivers: exactly one
  of them gets it (`exactly_one`). Two messages and one receiver: it gets one and the other stays (`one_receiver`). The
  conditions are `Spends` and `Leaves` for both.
* **Where nothing more happens, no message is left beside a receiver** (`Answers.at_rest`), if each message and each
  receiver have a rule for them, and the system answers its rules: where one of them can be met, one of them happens.
* **A receiver that stays serves each message once** (`server_serves_all`): in a run that ends where it has no
  message left, it is still there, and as many messages were taken as were there and were sent.

How a system goes on from a state is asked only about the last state of a run: a scheduler that lets everybody have
their turn in the end is as good as one that is open. Only that either receiver can be the one needs `Open`.

`Controls` has, for each condition of each law, a system that meets the others, and in which the law fails.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids avoids_none)

universe u v

namespace Interaction

variable {State : Type u} {Thing : Type v} {S : Interaction State Thing}

/-! ## At most one step takes it -/

section Once

variable {p : Thing → Prop} [DecidablePred p]

/-- **At most one step takes it.** If at the start there is at most one thing that satisfies `p`, and the run makes no
other, then no two steps of the run take such a thing. What is taken must be gone, and nothing may come from
nowhere. -/
theorem Spends.one_taker (spends : S.Spends p) {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (one : (S.holds s).countP p ≤ 1) (notAgain : ∀ ρ ∈ rules, ¬ Makes p ρ) :
    rules.Pairwise fun ρ ρ' => ¬ (Takes p ρ ∧ Takes p ρ') := by
  have few : taken p rules ≤ 1 := by
    have bound := spends.run run
    rw [made_eq_zero_iff.mpr notAgain] at bound
    omega
  clear run one notAgain
  induction rules with
  | nil => exact .nil
  | cons ρ rules ih =>
      rw [taken_cons] at few
      refine .cons (fun ρ' member both => ?_) (ih (by omega))
      have here := take_count_pos_iff.mpr both.1
      have there := (take_count_pos_iff.mpr both.2).trans_le (take_count_le_taken member)
      omega

/-- **Never both**: two different steps of a run do not take one thing. -/
theorem Spends.never_both (spends : S.Spends p) {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (one : (S.holds s).countP p ≤ 1) (notAgain : ∀ ρ ∈ rules, ¬ Makes p ρ) {ρ ρ' : Rule Thing} (here : ρ ∈ rules)
    (there : ρ' ∈ rules) (differ : ρ ≠ ρ') (takes : Takes p ρ) : ¬ Takes p ρ' := by
  have : Std.Symm fun ρ ρ' : Rule Thing => ¬ (Takes p ρ ∧ Takes p ρ') := ⟨fun _ _ no both => no both.symm⟩
  exact fun takes' => (spends.one_taker run one notAgain).forall here there differ ⟨takes, takes'⟩

/-- **One message, two receivers: either can get it, and never both.** That either can is the condition `Open`; that
never both do is the condition `Spends`. -/
theorem Open.either_never_both [DecidableEq Thing] {rules : Rule Thing → Prop} (possible : S.Open rules) {m : Thing}
    (spends : S.Spends (m = ·)) {s : State} {ρ ρ' : Rule Thing} (rule : rules ρ) (rule' : rules ρ')
    (ready : ρ.Enabled (S.holds s)) (ready' : ρ'.Enabled (S.holds s)) (differ : ρ ≠ ρ') (takes : m ∈ ρ.take)
    (takes' : m ∈ ρ'.take) (one : (S.holds s).count m ≤ 1) :
    (∃ t, S.Step s ρ t) ∧ (∃ t, S.Step s ρ' t) ∧
      ∀ steps t, S.Run s steps t → (∀ σ ∈ steps, m ∉ σ.make) → ¬ (ρ ∈ steps ∧ ρ' ∈ steps) :=
  ⟨possible rule ready, possible rule' ready', fun _ _ run notAgain both =>
    spends.never_both run one (fun σ member makes => notAgain σ member (makes_eq_iff.mp makes)) both.1 both.2 differ
      (takes_eq_iff.mpr takes) (takes_eq_iff.mpr takes')⟩

end Once

/-- What no step takes is still there. -/
theorem Leaves.stays [DecidableEq Thing] {x : Thing} (leaves : S.Leaves (x = ·)) {s t : State}
    {rules : List (Rule Thing)} (run : S.Run s rules t) (untaken : ∀ ρ ∈ rules, x ∉ ρ.take) :
    (S.holds s).count x ≤ (S.holds t).count x := by
  have kept := leaves.run run
  rw [taken_eq_zero_iff.mpr fun ρ member takes => untaken ρ member (takes_eq_iff.mp takes)] at kept
  change (S.holds s).countP (x = ·) ≤ (S.holds t).countP (x = ·)
  omega

/-! ## Messages and receivers -/

section Meetings

variable {p q : Thing → Prop} [DecidablePred p] [DecidablePred q]

theorem taken_le_of_forall {rules : List (Rule Thing)} (each : ∀ ρ ∈ rules, ρ.take.countP p ≤ ρ.take.countP q) :
    taken p rules ≤ taken q rules := by
  induction rules with
  | nil => simp
  | cons ρ rules ih =>
      rw [taken_cons, taken_cons]
      exact Nat.add_le_add (each ρ List.mem_cons_self) (ih fun σ member => each σ (List.mem_cons_of_mem _ member))

/-- **What is passed over stays.** If no step takes more messages (`p`) than receivers (`q`), then the messages that
were there and were sent are still there, but for one for each receiver that was there or came. -/
theorem passed_over_stay (leaves : S.Leaves p) (spends : S.Spends q) {s t : State} {rules : List (Rule Thing)}
    (run : S.Run s rules t) (oneEach : ∀ ρ ∈ rules, ρ.take.countP p ≤ ρ.take.countP q) :
    (S.holds s).countP p + made p rules ≤ (S.holds t).countP p + ((S.holds s).countP q + made q rules) := by
  have := leaves.run run
  have := spends.run run
  have := taken_le_of_forall oneEach
  omega

/-- **Messages and receivers meet in pairs.** If each step takes as many messages (`p`) as receivers (`q`), and at the
end there is no message left or no receiver, then there were as many meetings as the smaller of the two numbers. -/
theorem meetings (spends : S.Spends p) (leaves : S.Leaves p) (spends' : S.Spends q) (leaves' : S.Leaves q)
    {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (pairs : ∀ ρ ∈ rules, ρ.take.countP p = ρ.take.countP q)
    (rest : (S.holds t).countP p = 0 ∨ (S.holds t).countP q = 0) :
    taken p rules = min ((S.holds s).countP p + made p rules) ((S.holds s).countP q + made q rules) := by
  have := spends.run run
  have := leaves.run run
  have := spends'.run run
  have := leaves'.run run
  have := taken_le_of_forall (p := p) (q := q) fun ρ member => (pairs ρ member).le
  have := taken_le_of_forall (p := q) (q := p) fun ρ member => (pairs ρ member).ge
  omega

/-- **Where nothing is possible any more, no message is left beside a receiver**, if each message and each receiver that
are there together have a rule that is enabled there. The system must answer; it may choose which of them meet. -/
theorem Answers.at_rest [DecidableEq Thing] {rules : Rule Thing → Prop} (answers : S.Answers rules) {t : State}
    (stuck : ∀ ρ u, rules ρ → ¬ S.Step t ρ u)
    (meet : ∀ m ∈ S.holds t, p m → ∀ r ∈ S.holds t, q r → ∃ ρ, rules ρ ∧ ρ.Enabled (S.holds t)) :
    (S.holds t).countP p = 0 ∨ (S.holds t).countP q = 0 := by
  by_contra both
  push Not at both
  obtain ⟨m, there, message⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.1)
  obtain ⟨r, there', receiver⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.2)
  obtain ⟨ρ, rule, ready⟩ := meet m there message r there' receiver
  obtain ⟨σ, u, rule', step⟩ := answers rule ready
  exact stuck σ u rule' step

/-- **One message, and somebody to receive it: exactly one gets it**, however many there are. -/
theorem exactly_one (spends : S.Spends p) (leaves : S.Leaves p) (spends' : S.Spends q) (leaves' : S.Leaves q)
    {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (pairs : ∀ ρ ∈ rules, ρ.take.countP p = ρ.take.countP q)
    (rest : (S.holds t).countP p = 0 ∨ (S.holds t).countP q = 0) (one : (S.holds s).countP p + made p rules = 1)
    (somebody : 1 ≤ (S.holds s).countP q + made q rules) : taken p rules = 1 ∧ taken q rules = 1 := by
  have := meetings spends leaves spends' leaves' run pairs rest
  have := taken_le_of_forall (p := p) (q := q) fun ρ member => (pairs ρ member).le
  have := taken_le_of_forall (p := q) (q := p) fun ρ member => (pairs ρ member).ge
  omega

/-- **One receiver, and something to receive: it gets exactly one message, and the others stay.** -/
theorem one_receiver (spends : S.Spends p) (leaves : S.Leaves p) (spends' : S.Spends q) (leaves' : S.Leaves q)
    {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (pairs : ∀ ρ ∈ rules, ρ.take.countP p = ρ.take.countP q)
    (rest : (S.holds t).countP p = 0 ∨ (S.holds t).countP q = 0) (one : (S.holds s).countP q + made q rules = 1)
    (something : 1 ≤ (S.holds s).countP p + made p rules) :
    taken q rules = 1 ∧ (S.holds t).countP p + 1 = (S.holds s).countP p + made p rules := by
  have := exactly_one spends' leaves' spends leaves run (fun ρ member => (pairs ρ member).symm) rest.symm one something
  have := spends.run run
  have := leaves.run run
  omega

/-- **A receiver that stays serves each message once.** The receiver `r` is there, no step takes it, and at the end it
has no message left. Then it is still there, and as many messages were taken as were there and were sent: none twice,
none forgotten. -/
theorem server_serves_all [DecidableEq Thing] {r : Thing} (spends : S.Spends p) (leaves : S.Leaves p)
    (stays : S.Leaves (r = ·)) {s t : State} {rules : List (Rule Thing)} (run : S.Run s rules t)
    (there : r ∈ S.holds s) (never : ∀ ρ ∈ rules, r ∉ ρ.take) (rest : r ∈ S.holds t → (S.holds t).countP p = 0) :
    r ∈ S.holds t ∧ taken p rules = (S.holds s).countP p + made p rules := by
  have still : r ∈ S.holds t :=
    Multiset.count_pos.mp ((Multiset.count_pos.mpr there).trans_le (stays.stays run never))
  have := rest still
  have := spends.run run
  have := leaves.run run
  exact ⟨still, by omega⟩

end Meetings

end Interaction

/-! ## What happens without the conditions -/

namespace Controls

open Interaction SmallWorld SmallWorld.Item

/-- Either receiver takes the early message, and the first receiver takes either message. -/
def byFirst : Rule Item := gets first early gotFirst
def bySecond : Rule Item := gets second early gotSecond
def lateByFirst : Rule Item := gets first late gotFirst

/-- All rules, with all conditions. -/
abbrev sound : Interaction (Multiset Item) Item := ofRules fun _ => True

theorem sound_exact : sound.Exact := ofRules_exact _

/-- **With the conditions**: either receiver gets the message, and the other still waits. -/
theorem either_gets_it :
    sound.Run {early, first, second} [byFirst] {gotFirst, second} ∧
      sound.Run {early, first, second} [bySecond] {gotSecond, first} :=
  ⟨.cons ⟨trivial, by decide, by decide⟩ (.nil _), .cons ⟨trivial, by decide, by decide⟩ (.nil _)⟩

/-! ### Without a condition of `one_taker` -/

/-- **Without `Spends`**: a network that repeats the message. Both receivers get it. -/
theorem one_taker_needs_spends : ∃ S : Interaction (Multiset Item) Item, S.Leaves (early = ·) ∧ S.FindsEach ∧
    S.AsksNow ∧ ∃ s rules t, S.Run s rules t ∧ (S.holds s).countP (early = ·) ≤ 1 ∧
      (∀ ρ ∈ rules, ¬ Makes (early = ·) ρ) ∧
      ¬ rules.Pairwise fun ρ ρ' => ¬ (Takes (early = ·) ρ ∧ Takes (early = ·) ρ') := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun _ => {early}
  exact ⟨_, meets.2.1 _, meets.2.2.1, meets.2.2.2.1, {early, first, second}, [byFirst, bySecond],
    {gotFirst, gotSecond, early}, .cons (m := {gotFirst, second, early}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide⟩

/-- **With two equal messages** each receiver gets one. -/
theorem one_taker_needs_one : ∃ s rules t, sound.Run s rules t ∧ (∀ ρ ∈ rules, ¬ Makes (early = ·) ρ) ∧
    ¬ rules.Pairwise fun ρ ρ' => ¬ (Takes (early = ·) ρ ∧ Takes (early = ·) ρ') :=
  ⟨{early, early, first, second}, [byFirst, bySecond], {gotFirst, gotSecond},
    .cons (m := {gotFirst, second, early}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide⟩

/-- The first receiver takes the message and sends it on. -/
def passesOn : Rule Item := ⟨{first, early}, 0, {gotFirst, early}, fun _ => false⟩

/-- **If the message is sent again**, the second receiver gets it too. -/
theorem one_taker_needs_notAgain : ∃ s rules t, sound.Run s rules t ∧ (sound.holds s).countP (early = ·) ≤ 1 ∧
    ¬ rules.Pairwise fun ρ ρ' => ¬ (Takes (early = ·) ρ ∧ Takes (early = ·) ρ') :=
  ⟨{early, first, second}, [passesOn, bySecond], {gotFirst, gotSecond},
    .cons (m := {gotFirst, second, early}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide⟩

/-- **Without `Open`** it is not either receiver: a favourite may always win, in a system that always answers. -/
theorem either_needs_open : ∃ (rules : Rule Item → Prop) (S : Interaction (Multiset Item) Item), S.Exact ∧
    S.Answers rules ∧ rules byFirst ∧ rules bySecond ∧ byFirst.Enabled (S.holds {early, first, second}) ∧
      bySecond.Enabled (S.holds {early, first, second}) ∧ ¬ ∃ t, S.Step {early, first, second} bySecond t :=
  ⟨_, _, favourite_answers.1, favourite_answers.2.1, Or.inl rfl, Or.inr rfl, by decide, by decide,
    fun ⟨_, _, _, _, allowed⟩ => absurd (allowed (by decide)) (by decide)⟩

/-! ### Without a condition of `passed_over_stay` -/

/-- **Without `Leaves` for the messages**: a mailbox that is emptied by a receive. The late message is lost. -/
theorem passed_over_needs_leaves : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧ S.Spends Receiver ∧
    S.Leaves Receiver ∧ S.FindsEach ∧ ∃ s rules t, S.Run s rules t ∧
      (∀ ρ ∈ rules, ρ.take.countP Message ≤ ρ.take.countP Receiver) ∧
      ¬ (S.holds s).countP Message + made Message rules ≤
        (S.holds t).countP Message + ((S.holds s).countP Receiver + made Receiver rules) := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {late}
  exact ⟨_, meets.1 _, meets.1 _, meets.2.1 _ (fun _ => by decide), meets.2.2.1, {early, late, first}, [byFirst],
    {gotFirst}, .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, by decide⟩

/-- **Without `Spends` for the receivers**: one that is still there after it was served takes the other message too. -/
theorem passed_over_needs_spends : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧ S.Leaves Message ∧
    S.Leaves Receiver ∧ S.FindsEach ∧ ∃ s rules t, S.Run s rules t ∧
      (∀ ρ ∈ rules, ρ.take.countP Message ≤ ρ.take.countP Receiver) ∧
      ¬ (S.holds s).countP Message + made Message rules ≤
        (S.holds t).countP Message + ((S.holds s).countP Receiver + made Receiver rules) := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun _ => {first}
  exact ⟨_, meets.1 _ (fun _ => by decide), meets.2.1 _, meets.2.1 _, meets.2.2.1, {early, late, first},
    [byFirst, lateByFirst], {gotFirst, gotFirst, first},
    .cons (m := {gotFirst, late, first}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide⟩

/-- **If a step takes both messages** for one receiver, none stays. -/
theorem passed_over_needs_oneEach : ∃ s rules t, sound.Run s rules t ∧
    ¬ (sound.holds s).countP Message + made Message rules ≤
      (sound.holds t).countP Message + ((sound.holds s).countP Receiver + made Receiver rules) :=
  ⟨{early, late, first}, [joins first gotFirst], {gotFirst}, .cons ⟨trivial, by decide, by decide⟩ (.nil _),
    by decide⟩

/-! ### Without a condition of `meetings` -/

/-- What `meetings` says of the small world. -/
abbrev Pairs (rules : List (Rule Item)) : Prop := ∀ ρ ∈ rules, ρ.take.countP Message = ρ.take.countP Receiver
abbrev AtRest (left : Multiset Item) : Prop := left.countP Message = 0 ∨ left.countP Receiver = 0
abbrev Meet (there : Multiset Item) (rules : List (Rule Item)) : Prop :=
  taken Message rules = min (there.countP Message + made Message rules) (there.countP Receiver + made Receiver rules)

/-- **Without `Spends` for the messages**: a message that is repeated is received twice. -/
theorem meetings_need_spends : ∃ S : Interaction (Multiset Item) Item, S.Leaves Message ∧ S.Spends Receiver ∧
    S.Leaves Receiver ∧ ∃ s rules t, S.Run s rules t ∧ Pairs rules ∧ AtRest (S.holds t) ∧ ¬ Meet (S.holds s) rules := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun _ => {early}
  exact ⟨_, meets.2.1 _, meets.1 _ (fun _ => by decide), meets.2.1 _, {early, first, second}, [byFirst, bySecond],
    {gotFirst, gotSecond, early}, .cons (m := {gotFirst, second, early}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide⟩

/-- **Without `Leaves` for the messages**: a message that is lost is received by nobody. -/
theorem meetings_need_leaves : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧ S.Spends Receiver ∧
    S.Leaves Receiver ∧ ∃ s rules t, S.Run s rules t ∧ Pairs rules ∧ AtRest (S.holds t) ∧ ¬ Meet (S.holds s) rules := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {late}
  exact ⟨_, meets.1 _, meets.1 _, meets.2.1 _ (fun _ => by decide), {early, late, first, second}, [byFirst],
    {gotFirst, second}, .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, by decide, by decide⟩

/-- **Without `Spends` for the receivers**: one receiver gets two messages. -/
theorem meetings_need_spends_receivers : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧
    S.Leaves Message ∧ S.Leaves Receiver ∧
      ∃ s rules t, S.Run s rules t ∧ Pairs rules ∧ AtRest (S.holds t) ∧ ¬ Meet (S.holds s) rules := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun _ => {first}
  exact ⟨_, meets.1 _ (fun _ => by decide), meets.2.1 _, meets.2.1 _, {early, late, first}, [byFirst, lateByFirst],
    {gotFirst, gotFirst, first}, .cons (m := {gotFirst, late, first}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide⟩

/-- **Without `Leaves` for the receivers**: the second is gone before its message comes to it. -/
theorem meetings_need_leaves_receivers : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧
    S.Leaves Message ∧ S.Spends Receiver ∧
      ∃ s rules t, S.Run s rules t ∧ Pairs rules ∧ AtRest (S.holds t) ∧ ¬ Meet (S.holds s) rules := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {second}
  exact ⟨_, meets.1 _, meets.2.1 _ (fun _ => by decide), meets.1 _, {early, late, first, second}, [byFirst],
    {gotFirst, late}, .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, by decide, by decide⟩

/-- **If a step takes a message for nobody**, more are taken than there are receivers. -/
theorem meetings_need_pairs : ∃ s rules t, sound.Run s rules t ∧ AtRest (sound.holds t) ∧
    ¬ Meet (sound.holds s) rules :=
  ⟨{early, late, first}, [byFirst, ⟨{late}, 0, 0, fun _ => false⟩], {gotFirst},
    .cons (m := {gotFirst, late}) ⟨trivial, by decide, by decide⟩ (.cons ⟨trivial, by decide, by decide⟩ (.nil _)),
    by decide, by decide⟩

/-- **Before the end** a message and a receiver can still be there without having met. -/
theorem meetings_need_rest : ∃ s rules t, sound.Run s rules t ∧ Pairs rules ∧ ¬ Meet (sound.holds s) rules :=
  ⟨{early, first}, [], {early, first}, .nil _, by decide, by decide⟩

/-- **Without `Answers`** a system may stand still, with a message beside a receiver that could take it. -/
theorem at_rest_needs_answers : ∃ S : Interaction (Multiset Item) Item, S.Exact ∧
    (∀ ρ u, ¬ S.Step {early, first} ρ u) ∧ byFirst.Enabled (S.holds {early, first}) ∧
        ¬ AtRest (S.holds {early, first}) :=
  ⟨choosy (fun _ => True) fun _ _ => False, choosy_exact _, fun _ _ step => step.2.2.2, by decide, by decide⟩

/-- **If a receiver has no rule for a message**, both stay, and nothing is possible. -/
theorem at_rest_needs_meet : ∃ rules : Rule Item → Prop, (ofRules rules).Exact ∧ (ofRules rules).Answers rules ∧
    (∀ ρ u, rules ρ → ¬ (ofRules rules).Step {late, first} ρ u) ∧ ¬ AtRest ((ofRules rules).holds {late, first}) :=
  ⟨(· = byFirst), ofRules_exact _, (ofRules_open _).answers,
    fun _ _ rule step => absurd (rule ▸ step.2.1 : byFirst.Enabled {late, first}) (by decide), by decide⟩

/-! ### Without a condition of `server_serves_all` -/

/-- The first receiver takes a message, says so, and stays. -/
def earlyServed : Rule Item := serves first early gotFirst
def lateServed : Rule Item := serves first late gotFirst

/-- What the law says of the small world. -/
abbrev AllServed (there : Multiset Item) (rules : List (Rule Item)) (left : Multiset Item) : Prop :=
  first ∈ left ∧ taken Message rules = there.countP Message + made Message rules

/-- **With the conditions** it serves both messages. -/
theorem serves_both : ∃ t, sound.Run {early, late, first} [earlyServed, lateServed] t ∧
    AllServed {early, late, first} [earlyServed, lateServed] t :=
  ⟨{gotFirst, gotFirst, first}, .cons (m := {gotFirst, late, first}) ⟨trivial, by decide, by decide⟩
    (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide⟩

/-- The same message once more, with another answer. -/
def earlyServedAgain : Rule Item := serves first early gotSecond

/-- **Without `Spends` for the messages** it serves one twice. -/
theorem server_needs_spends : ∃ S : Interaction (Multiset Item) Item, S.Leaves Message ∧ S.Leaves (first = ·) ∧
    ∃ s rules t, S.Run s rules t ∧ first ∈ S.holds s ∧ (∀ ρ ∈ rules, first ∉ ρ.take) ∧
      (first ∈ S.holds t → (S.holds t).countP Message = 0) ∧ ¬ AllServed (S.holds s) rules (S.holds t) := by
  have meets := repeating_meets (rules := fun _ : Rule Item => True) fun ρ => if gotFirst ∈ ρ.make then {early} else 0
  exact ⟨_, meets.2.1 _, meets.2.1 _, {early, first}, [earlyServed, earlyServedAgain], {gotFirst, gotSecond, first},
    .cons (m := {gotFirst, early, first}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide, by decide, by decide, by decide⟩

/-- **Without `Leaves` for the messages** one is lost and not served. -/
theorem server_needs_leaves : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧ S.Leaves (first = ·) ∧
    ∃ s rules t, S.Run s rules t ∧ first ∈ S.holds s ∧ (∀ ρ ∈ rules, first ∉ ρ.take) ∧
      (first ∈ S.holds t → (S.holds t).countP Message = 0) ∧ ¬ AllServed (S.holds s) rules (S.holds t) := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {late}
  exact ⟨_, meets.1 _, meets.2.1 _ (fun _ => by decide), {early, late, first}, [earlyServed], {gotFirst, first},
    .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, by decide, by decide, by decide⟩

/-- **Without `Leaves` for the receiver** it is gone, though no step took it. -/
theorem server_needs_to_stay : ∃ S : Interaction (Multiset Item) Item, S.Spends Message ∧ S.Leaves Message ∧
    ∃ s rules t, S.Run s rules t ∧ first ∈ S.holds s ∧ (∀ ρ ∈ rules, first ∉ ρ.take) ∧
      (first ∈ S.holds t → (S.holds t).countP Message = 0) ∧ ¬ AllServed (S.holds s) rules (S.holds t) := by
  have meets := losing_meets (rules := fun _ : Rule Item => True) fun _ => {first}
  exact ⟨_, meets.1 _, meets.2.1 _ (fun _ => by decide), {early, late, first}, [earlyServed], {gotFirst, late},
    .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide, by decide, by decide, by decide⟩

/-- **A receiver that is taken by its step** serves one message only. -/
theorem server_needs_never : ∃ s rules t, sound.Run s rules t ∧ first ∈ sound.holds s ∧
    (first ∈ sound.holds t → (sound.holds t).countP Message = 0) ∧ ¬ AllServed (sound.holds s) rules (sound.holds t) :=
  ⟨{early, late, first}, [byFirst], {gotFirst, late}, .cons ⟨trivial, by decide, by decide⟩ (.nil _), by decide,
    by decide, by decide⟩

/-- **Before the end** some messages are not yet served. -/
theorem server_needs_rest : ∃ s rules t, sound.Run s rules t ∧ first ∈ sound.holds s ∧ (∀ ρ ∈ rules, first ∉ ρ.take) ∧
    ¬ AllServed (sound.holds s) rules (sound.holds t) :=
  ⟨{early, first}, [], {early, first}, .nil _, by decide, by decide, by decide⟩

/-- **A receiver that only reads its messages** meets every condition and answers one as often as it likes. It takes
nothing, so nothing says that the message was served: it needs a memory of what it has answered. -/
theorem reading_server_repeats : let answers : Rule Item := ⟨0, {first, early}, {gotFirst}, fun _ => false⟩
    sound.Run {early, first} [answers, answers] {early, first, gotFirst, gotFirst} ∧
      taken Message [answers, answers] = 0 :=
  ⟨.cons (m := {early, first, gotFirst}) ⟨trivial, by decide, by decide⟩
    (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by decide⟩

end Controls

#print axioms Interaction.Spends.one_taker
#print axioms Interaction.Spends.never_both
#print axioms Interaction.Open.either_never_both
#print axioms Interaction.passed_over_stay
#print axioms Interaction.meetings
#print axioms Interaction.Answers.at_rest
#print axioms Interaction.exactly_one
#print axioms Interaction.one_receiver
#print axioms Interaction.server_serves_all
#print axioms Controls.one_taker_needs_spends
#print axioms Controls.meetings_need_spends
#print axioms Controls.server_needs_spends

end Mettapedia.GSLT.Coordination.InteractionLaws
