module

public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules

/-!
# Small programs of waiting rules

What every run that ends has done, and that such runs exist.

* One token and two `await`s (`one_token`), two tokens and one `await` (`two_tokens`), two tokens and a `whenever`
  (`both_served`), an answer and a cancellation (`answer_or_cancel`).
* A reader and a taker (`reader_first`), a join that waits (`join_waits`), a choice of which one part is there
  (`choice_of_the_token`).
* A default (`token_or_else`), also for a join, which no absent atom could say (`join_or_else`).
* Two rules that want to be alone. If each makes its mark in the firing, every run that ends has one of them
  (`one_mark`). If each makes it in what follows the firing, both marks can come (`mark_too_late`): each firing takes
  place while the other mark isn't there yet.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules.Controls

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

/-! ## Who gets the token -/

/-- Whoever waits here waits for the token, the atom `0`, and says at the end that it has it. -/
def wantsToken (who : ℕ) (r : Rule (Lbl ℕ ℕ)) : Prop := r = ⟨{.data 0}, 0, {.data (who + 1)}, fun _ => false⟩

/-- The rule of an `await` that wants the token. -/
def awaits (who : ℕ) : Rule (Lbl ℕ ℕ) := ⟨{.agent (.await who), .data 0}, 0, {.data (who + 1)}, fun _ => false⟩

/-- The rule of a `whenever` that wants every token. -/
def serves (who : ℕ) : Rule (Lbl ℕ ℕ) := ⟨{.data 0}, {.agent (.whenever who)}, {.data (who + 1)}, fun _ => false⟩

abbrev Token : Lbl ℕ ℕ → Prop := Atom (· = 0)

/-- An `await`, or a `choose` that has something to choose from. -/
def Waits : Agent ℕ → Prop
  | .await _ => True
  | .whenever _ => False
  | .choose ts => ts ≠ []

instance : DecidablePred Waits
  | .await _ => isTrue trivial
  | .whenever _ => isFalse id
  | .choose ts => inferInstanceAs (Decidable (ts ≠ []))

theorem fires_awaits (who : ℕ) : Fires wantsToken (awaits who) :=
  .await (t := who) (r := ⟨{.data 0}, 0, {.data (who + 1)}, fun _ => false⟩) rfl

theorem fires_serves (who : ℕ) : Fires wantsToken (serves who) :=
  .whenever (t := who) (r := ⟨{.data 0}, 0, {.data (who + 1)}, fun _ => false⟩) rfl

theorem one_there : Multiset.countP Token {.data 0} = 1 := by decide

theorem wantsToken_data : DataRows wantsToken := by
  rintro who r rfl
  refine ⟨fun x member => ?_, fun x closed => absurd closed (by simp)⟩
  obtain rfl : x = .data 0 := by simpa [Rule.redex] using member
  trivial

theorem takes_token {ρ : Rule (Lbl ℕ ℕ)} (fires : Fires wantsToken ρ) : .data 0 ∈ ρ.redex := by
  cases fires with
  | await row => cases row; simp [Rule.redex]
  | whenever row => cases row; simp [Rule.redex]
  | choose _ row => cases row; simp [Rule.redex]

theorem makes_no_token {ρ : Rule (Lbl ℕ ℕ)} (fires : Fires wantsToken ρ) : ∃ n, ρ.make = {.data (n + 1)} := by
  cases fires with
  | await row => cases row; exact ⟨_, rfl⟩
  | whenever row => cases row; exact ⟨_, rfl⟩
  | choose _ row => cases row; exact ⟨_, rfl⟩

/-- Without a token nothing is possible. -/
theorem no_token_no_step {N : Multiset (Lbl ℕ ℕ)} (none : .data 0 ∉ N) : ∀ ρ L, ¬ (stores wantsToken).Step N ρ L :=
  fun _ L step => (waiting_exact _).finds.waits (takes_token step.1) none L step

/-- Without anybody who waits nothing is possible either. -/
theorem nobody_no_step {rows : ℕ → Rule (Lbl ℕ ℕ) → Prop} {N : Multiset (Lbl ℕ ℕ)} (nobody : ∀ a, .agent a ∉ N) :
    ∀ ρ L, ¬ (stores rows).Step N ρ L := fun ρ L step => by
  have finds := (waiting_exact rows).finds
  rcases fires_cases step.1 with ⟨a, r, _, rfl⟩ | ⟨t, r, _, rfl⟩
  · exact finds.waits (by rw [linearRule_redex]; exact Multiset.mem_cons_self _ _) (nobody a) L step
  · exact finds.waits (by rw [wheneverRule_redex]; exact Multiset.mem_cons_self _ _) (nobody (.whenever t)) L step

variable {M N : Multiset (Lbl ℕ ℕ)} {steps : List (Rule (Lbl ℕ ℕ))}

theorem made_nothing {p : Lbl ℕ ℕ → Prop} [DecidablePred p] (other : ∀ n, ¬ p (.data (n + 1)))
    (run : (stores wantsToken).Run M steps N) : made p steps = 0 :=
  made_eq_zero_iff.mpr fun ρ member ⟨x, makes, is⟩ => by
    obtain ⟨n, only⟩ := makes_no_token ((ofRules_follows _).run run ρ member)
    rw [only] at makes
    exact other n (Multiset.mem_singleton.mp makes ▸ is)

/-- **As many tokens are taken as there are tokens and `await`s or `choose`s for them.** -/
theorem tokens_meet (ends : (stores wantsToken).Ends M steps N) (once : ∀ who, .agent (.whenever who) ∉ M) :
    taken Token steps = min (M.countP Token) (M.countP (Waiting Waits)) := by
  obtain ⟨run, rest⟩ := ends
  have noServer : ∀ who r, wantsToken who r → wheneverRule who r ∈ steps → r.take.countP Token = 0 := by
    intro who r _ member
    have unused := Spends.unused (S := stores wantsToken) (p := (· = .agent (.whenever who)))
      (fun _ _ => (waiting_exact _).spends _) (waiting_exact _).finds run (fun x there is => once who (is ▸ there))
      (made_eq_zero_iff.mp (made_nothing (fun _ => by simp) run))
    exact absurd rfl (unused _ member (.agent (.whenever who))
        (by rw [wheneverRule_redex]; exact Multiset.mem_cons_self _ _))
  obtain ⟨_, _, meet⟩ := waiting_meetings (P := (· = 0)) (Q := Waits) wantsToken_data run rest
    (fun a r row _ => by
      cases a with
      | await who => cases row; exact one_there.trans (ite_eq_left (c := Waits (.await who)) trivial).symm
      | whenever who => exact row.elim
      | choose ts =>
          obtain ⟨who, member, rfl⟩ := row
          exact one_there.trans (ite_eq_left (c := Waits (.choose ts)) (List.ne_nil_of_mem member)).symm)
    noServer
    (fun a d waits token there there' => by
      subst token
      have both : ({.agent a, .data 0} : Multiset (Lbl ℕ ℕ)) ≤ N :=
        cons_le_of_mem there (by simp) (Multiset.singleton_le.mpr there')
      cases a with
      | await who => exact ⟨_, rfl, both, fun _ _ => rfl⟩
      | whenever who => exact waits.elim
      | choose ts =>
          obtain ⟨who, member⟩ := List.exists_mem_of_ne_nil ts waits
          exact ⟨_, ⟨who, member, rfl⟩, both, fun _ _ => rfl⟩)
  rw [meet, made_nothing (fun _ => by simp [Atom]) run, made_nothing (fun _ => by simp [Waiting]) run]
  rfl

/-- The tokens that are left, and those that were taken. -/
theorem tokens_left (run : (stores wantsToken).Run M steps N) :
    N.countP Token + taken Token steps = M.countP Token := by
  have spent : N.countP Token + taken Token steps ≤ M.countP Token + made Token steps :=
    ((waiting_exact wantsToken).spends Token).run run
  have left : M.countP Token + made Token steps ≤ N.countP Token + taken Token steps :=
    ((waiting_exact wantsToken).leaves Token).run run
  have := made_nothing (p := Token) (fun _ => by simp [Atom]) run
  omega

/-- **One token and two `await`s**: a run ends, with the token for the second; and in every run that ends exactly one
gets it. -/
theorem one_token : (stores wantsToken).Ends {.data 0, .agent (.await 0), .agent (.await 1)} [awaits 1]
      {.data 2, .agent (.await 0)} ∧
    ∀ steps N, (stores wantsToken).Ends {.data 0, .agent (.await 0), .agent (.await 1)} steps N →
      taken Token steps = 1 :=
  ⟨⟨.cons ⟨fires_awaits 1, by decide, by decide⟩ (.nil _), no_token_no_step (by decide)⟩, fun _ _ ends =>
    (tokens_meet ends (by simp)).trans (by decide)⟩

/-- **Two tokens and one `await`**: a run ends; and in every run that ends it has taken one, and the other is left. -/
theorem two_tokens : (stores wantsToken).Ends {.data 0, .data 0, .agent (.await 0)} [awaits 0] {.data 1, .data 0} ∧
    ∀ steps N, (stores wantsToken).Ends {.data 0, .data 0, .agent (.await 0)} steps N →
      taken Token steps = 1 ∧ N.countP Token = 1 := by
  refine ⟨⟨.cons ⟨fires_awaits 0, by decide, by decide⟩ (.nil _), nobody_no_step (by simp)⟩, fun steps N ends => ?_⟩
  have one : taken Token steps = 1 := (tokens_meet ends (by simp)).trans (by decide)
  have : N.countP Token + taken Token steps = 2 := (tokens_left ends.1).trans (by decide)
  exact ⟨one, by omega⟩

/-- **Two tokens and a `whenever`**: a run ends; and in every run that ends it has taken both, and is still there. -/
theorem both_served : (stores wantsToken).Ends {.data 0, .data 0, .agent (.whenever 0)} [serves 0, serves 0]
      {.data 1, .data 1, .agent (.whenever 0)} ∧
    ∀ steps N, (stores wantsToken).Ends {.data 0, .data 0, .agent (.whenever 0)} steps N →
      .agent (.whenever 0) ∈ N ∧ taken Token steps = 2 := by
  refine ⟨⟨.cons (m := {.data 1, .data 0, .agent (.whenever 0)}) ⟨fires_serves 0, by decide, by decide⟩
    (.cons ⟨fires_serves 0, by decide, by decide⟩ (.nil _)), no_token_no_step (by decide)⟩,
    fun steps N ⟨run, rest⟩ => ?_⟩
  obtain ⟨still, all⟩ := whenever_serves_all (P := (· = 0)) (t := 0) wantsToken_data run (by decide) rest
    fun d token there there' => by
      subst token
      refine ⟨_, rfl, ?_, fun _ _ => rfl⟩
      rw [wheneverRule_redex]
      exact cons_le_of_mem there (by simp [Rule.redex]) (Multiset.singleton_le.mpr there')
  rw [made_nothing (fun _ => by simp [Atom]) run] at all
  exact ⟨still, all.trans (by decide)⟩

/-- **A token, an `await` and somebody who may take it back**: if the answer comes first the cancellation is too late,
and if the cancellation comes first the token stays for the next one. -/
theorem answer_or_cancel : let may : ℕ → Agent ℕ → Prop := fun d _ => d = 100
    (ofRules (OrCancels wantsToken may)).Run {.data 0, .agent (.await 0)} [awaits 0] {.data 1} ∧
      (∀ N, ¬ (ofRules (OrCancels wantsToken may)).Step {.data 1} (cancels 100 (.await 0)) N) ∧
      (ofRules (OrCancels wantsToken may)).Run {.data 0, .agent (.await 0)} [cancels 100 (.await 0)]
          {.data 0, .data 100} ∧
      ∀ N, ¬ (ofRules (OrCancels wantsToken may)).Step {.data 0, .data 100} (awaits 0) N :=
  ⟨.cons ⟨.inl (fires_awaits 0), by decide, by decide⟩ (.nil _), fun N =>
      too_late (a := .await 0) (by decide) _ N (by decide),
    .cons ⟨.inr ⟨100, .await 0, rfl, rfl⟩, by decide, by decide⟩ (.nil _),
    fun N => too_late (a := .await 0) (by decide) _ N (by decide)⟩

/-! ## A reader, a join and a choice -/

/-- `0` takes the token and `1` reads it; `2` wants the token and the atom `1`. -/
def wantsSome (who : ℕ) (r : Rule (Lbl ℕ ℕ)) : Prop :=
  (who = 0 ∧ r = ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩) ∨
      (who = 1 ∧ r = ⟨0, {.data 0}, {.data 11}, fun _ => false⟩) ∨
    (who = 2 ∧ r = ⟨{.data 0, .data 1}, 0, {.data 12}, fun _ => false⟩)

theorem takes_it : wantsSome 0 ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩ := .inl ⟨rfl, rfl⟩
theorem reads_it : wantsSome 1 ⟨0, {.data 0}, {.data 11}, fun _ => false⟩ := .inr (.inl ⟨rfl, rfl⟩)
theorem joins_both : wantsSome 2 ⟨{.data 0, .data 1}, 0, {.data 12}, fun _ => false⟩ := .inr (.inr ⟨rfl, rfl⟩)

theorem wantsSome_data : DataRows wantsSome := by
  rintro who r (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)
  all_goals
    refine ⟨fun x member => ?_, fun x closed => absurd closed (by simp)⟩
    simp only [Rule.redex, Multiset.insert_eq_cons, Multiset.mem_add, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.notMem_zero, or_false, false_or] at member
  · exact member ▸ trivial
  · exact member ▸ trivial
  · rcases member with rfl | rfl <;> trivial

/-- **A reader and a taker**: if the reader comes first, both get the token; the other way round the taker alone does.
-/
theorem reader_first : (stores wantsSome).Run {.data 0, .agent (.await 0), .agent (.await 1)}
      [linearRule (.await 1) ⟨0, {.data 0}, {.data 11}, fun _ => false⟩,
        linearRule (.await 0) ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩] {.data 11, .data 10} ∧
    (stores wantsSome).Step {.data 0, .agent (.await 0), .agent (.await 1)}
      (linearRule (.await 0) ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩) {.data 10, .agent (.await 1)} ∧
    ∀ N, ¬ (stores wantsSome).Step {.data 10, .agent (.await 1)}
      (linearRule (.await 1) ⟨0, {.data 0}, {.data 11}, fun _ => false⟩) N :=
  ⟨.cons (m := {.data 11, .data 0, .agent (.await 0)}) ⟨fires_linearRule (a := .await 1) reads_it, by decide, by decide⟩
    (.cons ⟨fires_linearRule (a := .await 0) takes_it, by decide, by decide⟩ (.nil _)),
    ⟨fires_linearRule (a := .await 0) takes_it, by decide, by decide⟩,
    waits_for_all (x := .data 0) (by decide) (by decide)⟩

/-- **A join**: it waits while the atom `1` is missing, and leaves the token to who wants it; it takes both when they
are there. -/
theorem join_waits : (∀ N, ¬ (stores wantsSome).Step {.data 0, .agent (.await 2), .agent (.await 0)}
      (linearRule (.await 2) ⟨{.data 0, .data 1}, 0, {.data 12}, fun _ => false⟩) N) ∧
    (stores wantsSome).Step {.data 0, .agent (.await 2), .agent (.await 0)}
      (linearRule (.await 0) ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩) {.data 10, .agent (.await 2)} ∧
    (stores wantsSome).Step {.data 0, .data 1, .agent (.await 2)}
      (linearRule (.await 2) ⟨{.data 0, .data 1}, 0, {.data 12}, fun _ => false⟩) {.data 12} :=
  ⟨waits_for_all (x := .data 1) (by decide) (by decide),
    ⟨fires_linearRule (a := .await 0) takes_it, by decide, by decide⟩,
    ⟨fires_linearRule (a := .await 2) joins_both, by decide, by decide⟩⟩

/-- **A choice** between the token and the atom `1` with the token: only the token is there, so it is the token. -/
theorem choice_of_the_token : (∃ N, (stores wantsSome).Step {.data 0, .agent (.choose [2, 0])}
      (linearRule (.choose [2, 0]) ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩) N) ∧
    ∀ σ N, (stores wantsSome).Step {.data 0, .agent (.choose [2, 0])} σ N → .agent (.choose [2, 0]) ∈ σ.take →
      σ = linearRule (.choose [2, 0]) ⟨{.data 0}, 0, {.data 10}, fun _ => false⟩ := by
  refine choose_the_one_there wantsSome_data (t := 0) (by decide) takes_it (by decide) fun t' member r' row differ => ?_
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl differ
  · exact absurd member (by decide)
  · exact ⟨.data 1, by decide, by decide⟩

/-! ## Now, or else -/

/-- **The token, or else**: beside a token the choice takes it, and there is no default; without a token the default
comes. -/
theorem token_or_else : let asks := storesOrElse wantsToken [0] {.data 100}
    asks.Step {.data 0, .agent (.choose [0])} (linearRule (.choose [0]) ⟨{.data 0}, 0, {.data 1}, fun _ => false⟩)
        {.data 1} ∧
      (∀ N, ¬ asks.Step {.data 0, .agent (.choose [0])} (instead [0] {.data 100}) N) ∧
      asks.Step {.agent (.choose [0])} (instead [0] {.data 100}) {.data 100} := by
  have own : ¬ LinRows wantsToken (.choose [0]) ⟨0, 0, {.data 100}, fun _ => false⟩ := by
    rintro ⟨who, _, same⟩
    exact absurd (congrArg (fun r : Rule (Lbl ℕ ℕ) => Multiset.card r.take) same) (by simp)
  refine ⟨⟨by decide, by decide, .inl (fires_linearRule (a := .choose [0]) ⟨0, by decide, rfl⟩)⟩, fun N step => ?_,
    ⟨by decide, by decide, .inr ⟨rfl, ?_⟩⟩⟩
  · exact else_only_if_none wantsToken_data own step 0 (by decide) _ rfl (by decide)
  · rintro _ ⟨r, ⟨who, member, rfl⟩, rfl⟩ ready
    exact absurd (Multiset.mem_of_le ready.1 (show .data 0 ∈ _ by simp [linearRule, Rule.redex])) (by decide)

/-- **A join, or else**: the token is there and the atom `1` isn't. The default comes, though each of the two atoms
alone could be there. -/
theorem join_or_else : let asks := storesOrElse wantsSome [2] {.data 100}
    asks.Step {.data 0, .agent (.choose [2])} (instead [2] {.data 100}) {.data 0, .data 100} ∧
      asks.Step {.data 1, .agent (.choose [2])} (instead [2] {.data 100}) {.data 1, .data 100} ∧
      ∀ N, ¬ asks.Step {.data 0, .data 1, .agent (.choose [2])} (instead [2] {.data 100}) N := by
  have rows : ∀ {r}, LinRows wantsSome (.choose [2]) r → r = ⟨{.data 0, .data 1}, 0, {.data 12}, fun _ => false⟩ := by
    rintro r ⟨who, member, row⟩
    obtain rfl := List.mem_singleton.mp member
    rcases row with ⟨no, _⟩ | ⟨no, _⟩ | ⟨_, same⟩
    · exact absurd no (by decide)
    · exact absurd no (by decide)
    · exact same
  have own : ¬ LinRows wantsSome (.choose [2]) ⟨0, 0, {.data 100}, fun _ => false⟩ := fun row =>
    absurd (congrArg (fun r : Rule (Lbl ℕ ℕ) => Multiset.card r.take) (rows row)) (by simp)
  refine ⟨⟨by decide, by decide, .inr ⟨rfl, ?_⟩⟩, ⟨by decide, by decide, .inr ⟨rfl, ?_⟩⟩, fun N step => ?_⟩
  · rintro _ ⟨r, row, rfl⟩ ready
    obtain rfl := rows row
    exact absurd ready (by decide)
  · rintro _ ⟨r, row, rfl⟩ ready
    obtain rfl := rows row
    exact absurd ready (by decide)
  · exact else_only_if_none wantsSome_data own step 2 (by decide) _ joins_both (by decide)

/-! ## Two who want to be alone -/

/-- Beside the atom `0`, and only while the mark `theirs` isn't there: make the mark `mine`. -/
def marks (mine theirs : ℕ) : Rule (Lbl ℕ ℕ) := ⟨0, {.data 0}, {.data mine}, fun x => decide (x = .data theirs)⟩

/-- The same, but what is made is a rule that will make the mark. -/
def marksLater (task theirs : ℕ) : Rule (Lbl ℕ ℕ) :=
  ⟨0, {.data 0}, {.agent (.await task)}, fun x => decide (x = .data theirs)⟩

/-- Make the mark. -/
def writes (mine : ℕ) : Rule (Lbl ℕ ℕ) := ⟨0, 0, {.data mine}, fun _ => false⟩

/-- The marks are the atoms `1` and `2`. `0` and `1` make them in the firing. `2` and `3` leave that to `4` and `5`. -/
def wantsAlone (who : ℕ) (r : Rule (Lbl ℕ ℕ)) : Prop :=
  (who = 0 ∧ r = marks 1 2) ∨ (who = 1 ∧ r = marks 2 1) ∨ (who = 2 ∧ r = marksLater 4 2) ∨
    (who = 3 ∧ r = marksLater 5 1) ∨ (who = 4 ∧ r = writes 1) ∨ (who = 5 ∧ r = writes 2)

/-- Whoever fires is there. -/
theorem fired_by {rows : ℕ → Rule (Lbl ℕ ℕ) → Prop} {M N : Multiset (Lbl ℕ ℕ)} {ρ : Rule (Lbl ℕ ℕ)}
    (step : (stores rows).Step M ρ N) : ∃ a r, .agent a ∈ M ∧
      ((LinRows rows a r ∧ ρ = linearRule a r) ∨ ∃ t, a = .whenever t ∧ rows t r ∧ ρ = wheneverRule t r) := by
  have finds := (waiting_exact rows).finds
  rcases fires_cases step.1 with ⟨a, r, row, rfl⟩ | ⟨t, r, row, rfl⟩
  · exact ⟨a, r, finds.all_there step (by rw [linearRule_redex]; exact Multiset.mem_cons_self _ _), .inl ⟨row, rfl⟩⟩
  · exact ⟨.whenever t, r, finds.all_there step (by rw [wheneverRule_redex]; exact Multiset.mem_cons_self _ _),
      .inr ⟨t, rfl, row, rfl⟩⟩

/-- **The mark is made in the firing**: every run that ends has made one of the two marks, and the other rule waits.
Either can be the one. -/
theorem one_mark :
    (stores wantsAlone).Ends {.data 0, .agent (.await 0), .agent (.await 1)} [linearRule (.await 0) (marks 1 2)]
        {.data 0, .data 1, .agent (.await 1)} ∧
      (stores wantsAlone).Ends {.data 0, .agent (.await 0), .agent (.await 1)} [linearRule (.await 1) (marks 2 1)]
        {.data 0, .data 2, .agent (.await 0)} ∧
      ∀ steps N, (stores wantsAlone).Ends {.data 0, .agent (.await 0), .agent (.await 1)} steps N →
        N = {.data 0, .data 1, .agent (.await 1)} ∨ N = {.data 0, .data 2, .agent (.await 0)} := by
  have first : wantsAlone 0 (marks 1 2) := .inl ⟨rfl, rfl⟩
  have second : wantsAlone 1 (marks 2 1) := .inr (.inl ⟨rfl, rfl⟩)
  have rows₀ : ∀ {r}, wantsAlone 0 r → r = marks 1 2 := by
    rintro r (⟨_, same⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩)
    · exact same
    all_goals exact absurd no (by decide)
  have rows₁ : ∀ {r}, wantsAlone 1 r → r = marks 2 1 := by
    rintro r (⟨no, _⟩ | ⟨_, same⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩ | ⟨no, _⟩)
    · exact absurd no (by decide)
    · exact same
    all_goals exact absurd no (by decide)
  have over₁ : ∀ ρ L, ¬ (stores wantsAlone).Step {.data 0, .data 1, .agent (.await 1)} ρ L := by
    intro ρ L step
    obtain ⟨a, r, there, ⟨row, rfl⟩ | ⟨t, rfl, _⟩⟩ := fired_by step
    · obtain rfl : a = .await 1 := by simpa using there
      obtain rfl := rows₁ row
      exact absurd step.2.1 (by decide)
    · exact absurd there (by simp)
  have over₀ : ∀ ρ L, ¬ (stores wantsAlone).Step {.data 0, .data 2, .agent (.await 0)} ρ L := by
    intro ρ L step
    obtain ⟨a, r, there, ⟨row, rfl⟩ | ⟨t, rfl, _⟩⟩ := fired_by step
    · obtain rfl : a = .await 0 := by simpa using there
      obtain rfl := rows₀ row
      exact absurd step.2.1 (by decide)
    · exact absurd there (by simp)
  have go₀ : (stores wantsAlone).Step {.data 0, .agent (.await 0), .agent (.await 1)}
      (linearRule (.await 0) (marks 1 2))
      {.data 0, .data 1, .agent (.await 1)} := ⟨fires_linearRule (a := .await 0) first, by decide, by decide⟩
  have go₁ : (stores wantsAlone).Step {.data 0, .agent (.await 0), .agent (.await 1)}
      (linearRule (.await 1) (marks 2 1))
      {.data 0, .data 2, .agent (.await 0)} := ⟨fires_linearRule (a := .await 1) second, by decide, by decide⟩
  refine ⟨⟨.cons go₀ (.nil _), over₁⟩, ⟨.cons go₁ (.nil _), over₀⟩, fun steps N ⟨run, rest⟩ => ?_⟩
  cases run with
  | nil => exact absurd go₀ (rest _ _)
  | cons step later =>
      obtain ⟨a, r, there, ⟨row, rfl⟩ | ⟨t, rfl, _⟩⟩ := fired_by step
      · have who : a = .await 0 ∨ a = .await 1 := by simpa using there
        rcases who with rfl | rfl
        · obtain rfl := rows₀ row
          obtain rfl := step.2.2.trans go₀.2.2.symm
          cases later with
          | nil => exact .inl rfl
          | cons step' _ => exact absurd step' (over₁ _ _)
        · obtain rfl := rows₁ row
          obtain rfl := step.2.2.trans go₁.2.2.symm
          cases later with
          | nil => exact .inr rfl
          | cons step' _ => exact absurd step' (over₀ _ _)
      · exact absurd there (by simp)

/-- **The mark is made in what follows the firing**: both rules fire, and both marks are there. -/
theorem mark_too_late : (stores wantsAlone).Run {.data 0, .agent (.await 2), .agent (.await 3)}
    [linearRule (.await 2) (marksLater 4 2), linearRule (.await 3) (marksLater 5 1), linearRule (.await 4) (writes 1),
      linearRule (.await 5) (writes 2)] {.data 0, .data 1, .data 2} :=
  .cons (m := {.data 0, .agent (.await 3), .agent (.await 4)})
    ⟨fires_linearRule (a := .await 2) (.inr (.inr (.inl ⟨rfl, rfl⟩))), by decide, by decide⟩
    (.cons (m := {.data 0, .agent (.await 4), .agent (.await 5)})
      ⟨fires_linearRule (a := .await 3) (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by decide, by decide⟩
      (.cons (m := {.data 0, .agent (.await 5), .data 1})
        ⟨fires_linearRule (a := .await 4) (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))), by decide, by decide⟩
        (.cons ⟨fires_linearRule (a := .await 5) (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))), by decide, by decide⟩
          (.nil _))))

#print axioms one_token
#print axioms two_tokens
#print axioms both_served
#print axioms answer_or_cancel
#print axioms reader_first
#print axioms join_waits
#print axioms choice_of_the_token
#print axioms token_or_else
#print axioms join_or_else
#print axioms one_mark
#print axioms mark_too_late

end Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules.Controls
