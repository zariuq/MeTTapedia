module

public import Mettapedia.GSLT.Coordination.InteractionLaws.FiringAgain

/-!
# Once each time that a choice holds

A rule that stays and takes nothing has to remember for what it fired, and it may fire again when what it had found has
ended and holds anew. In `FiringAgain` it remembers what its last look found. What ends and holds again between two of
its looks it doesn't see, so how often it fires depends on when it has its turns. Here it goes by a journal instead:
`holds n c` says for each moment `n` whether the choice `c` holds, and the choice *has ended since* the moment `m` if it
didn't hold at some moment after `m`, whether anybody looked then or not (`EndedSince`).

**The rule** (`Anew`): at a look it fires with each choice that holds, and that has ended since each time that it fired
with it. Of a firing the moment is kept that was before its own step. So what the firing itself has done counts as
something that has happened since.

| law | theorem | conditions |
|---|---|---|
| there is exactly one such rule | `anew_iff` | |
| it fires at the first look of each time that the choice holds | `Anew.first_look` | |
| so the looks before this time leave no trace | `looks_elsewhere` | in this time it looks alike |
| so once in each time that has a look, and never twice in one | `Anew.each_time`, `Anew.once` | |
| it fires as often as the choice has begun to hold, whenever it looks | `Anew.as_often_iff`, `same_firings` | each time has a look |
| a time in which nobody looks passes | `nobody_looked` | the rule fires only with what holds when it looks |
| no rule of this kind fires more often | `Anew.no_better` | it never fires twice in one time |
| who notices fewer ends fires only where this rule does | `ByNotice.fires_rightly` | what he notices is true |
| and does the same exactly if he notices one whenever the choice has ended between two looks that find it | `ByNotice.anew_iff_misses_none` | the same |
| so who goes by his looks alone does the same exactly if then some look in between finds that it doesn't hold | `by_looks_anew_iff` | |
| who decides in another way has the same rule | `decides_rightly` | his verdicts are right where he is asked |

## What has to be kept

One of these is enough:

* for each choice with which the rule has fired **one bit**, which is cleared when an end is noticed
  (`byNotice_remembers`);
* for each **one moment**, that of the firing or of a later judgement that found no end (`mark_may_move_iff`). At a look
  the journal is read from there on, and nothing older than the last look at this choice (`Anew.last_look`);
* **for all choices together one moment** at which nothing was left to do, and the firings since then
  (`Anew.since_done`). For a rule that judges all its choices at one moment this is its last look, and it fires with
  what is new since then (`Anew.one_moment`);
* **nothing**, exactly if each choice that a look finds has ended before another look finds it again
  (`keeps_nothing_iff`). So it is if the firing takes something of the choice (`Anew.of_spent`).

What makes a choice end is in `WhatEndsAChoice`, how equal things are told apart in `EqualThings`, that the order of the
turns doesn't matter in `OrderOfTurns`, what others see of several steps made as one in `Transactions`, choices with a
question in `WithQuestions`, when a rule may rest in `MayRest`, and the runs of two systems in `Runs`.

## Where this is known

* **Production rules** call it refraction: "a given instance of a rule must not be fired more than once as long as the
  reasons that made it eligible for firing hold" (*RIF Production Rule Dialect*, W3C Recommendation, 2013, section
  4.2.5). An instance is passed over there if it was picked less long ago than it has matched without a break. That is
  the rule above (`anew_iff_refraction`).
* **Constraint Handling Rules** with negation: "A rule instance may be applied once each time it becomes applicable" (P.
  Van Weert, *Extension and optimising compilation of Constraint Handling Rules*, 2010, section 6.3.1.9). A history has
  all firings, and those that are no longer applicable are removed from it at once (section 6.4.1). That is the rule
  above as well (`anew_iff_removed`). Without negation nothing has to be removed
  (`Journal.Fresh.reads_once`, by `history_is_enough`).
* **In the event calculus** a choice is a fluent, and that it has ended between two moments is `Clipped` (M. Shanahan,
  *The event calculus explained*, 1999, section 1.3).

**What is different here.** To remove from a history at once "is a relatively expensive operation, but seems
unavoidable in general" (Van Weert, section 10.5.2), for each change has to find the firings that it ends. Here a change
is only written down, and a look reads what was written since the last one. A rule that judges all its choices at one
moment needs no history at all. And what counts as a moment belongs to the meaning. The W3C dialect has a state after
each single action of a rule, so a condition can fail and hold again within one firing. To fire again for that "arguably
is not a desirable operational semantics" (Van Weert, Example 6.19). Here a moment is what a whole step leaves behind,
and what comes and goes within one step was never there.

`Controls` shows what happens otherwise: a time without a look passes (`passed_by`), an earlier look in the same time
takes the firing (`looked_before`), a mark set after the own step or before the firing is wrong (`mark_after_the_step`,
`mark_before_the_firing`), and so is keeping nothing (`keeping_nothing`), or one moment for all choices when one was
left out (`left_out`).

All this is about a model. That a system's code keeps to it is another question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory (Ever Remembered remembered_iff)

universe u v

variable {Choice : Type u} {Choice' : Type v}

/-! ## The choice has ended, and holds anew -/

/-- **The choice has ended since the moment `m`**: in some state after `m`, up to the moment `n`, it didn't hold. -/
def EndedSince (holds : ℕ → Choice → Prop) (m n : ℕ) (c : Choice) : Prop := ∃ j, m < j ∧ j ≤ n ∧ ¬ holds j c

/-- **The rule**: at a look it fires with each choice that holds, and that has ended since each time that it fired with
it. -/
def Anew (holds fired looks : ℕ → Choice → Prop) : Prop :=
  ∀ n c, fired n c ↔ looks n c ∧ holds n c ∧ ∀ m < n, fired m c → EndedSince holds m n c

variable {holds fired fired' looks looks' : ℕ → Choice → Prop}

theorem not_ended_iff {m n : ℕ} {c : Choice} : ¬ EndedSince holds m n c ↔ ∀ j, m < j → j ≤ n → holds j c := by
  simp [EndedSince]

theorem EndedSince.earlier {l m n : ℕ} {c : Choice} (ended : EndedSince holds m n c) (le : l ≤ m) :
    EndedSince holds l n c :=
  let ⟨j, after, upTo, ends⟩ := ended
  ⟨j, by omega, upTo, ends⟩

theorem EndedSince.later {l m n : ℕ} {c : Choice} (ended : EndedSince holds l m c) (le : m ≤ n) :
    EndedSince holds l n c :=
  let ⟨j, after, upTo, ends⟩ := ended
  ⟨j, after, by omega, ends⟩

theorem EndedSince.split {l n : ℕ} {c : Choice} (ended : EndedSince holds l n c) (m : ℕ) :
    EndedSince holds l m c ∨ EndedSince holds m n c :=
  let ⟨j, after, upTo, ends⟩ := ended
  (Nat.lt_or_ge m j).elim (fun later => .inr ⟨j, later, upTo, ends⟩) fun early => .inl ⟨j, after, early, ends⟩

/-- **A choice of two parts has ended exactly if one of them has.** So each part can be watched by itself. -/
theorem ended_and {holds' : ℕ → Choice → Prop} {m n : ℕ} {c : Choice} :
    EndedSince (fun n c => holds n c ∧ holds' n c) m n c ↔ EndedSince holds m n c ∨ EndedSince holds' m n c := by
  constructor
  · rintro ⟨j, after, upTo, ends⟩
    by_cases here : holds j c
    · exact .inr ⟨j, after, upTo, fun here' => ends ⟨here, here'⟩⟩
    · exact .inl ⟨j, after, upTo, here⟩
  · rintro (⟨j, after, upTo, ends⟩ | ⟨j, after, upTo, ends⟩)
    · exact ⟨j, after, upTo, fun both => ends both.1⟩
    · exact ⟨j, after, upTo, fun both => ends both.2⟩

/-- **It fires at the first look of each time that the choice holds.** What it found before this time, and how often it
looked then, doesn't matter. -/
theorem Anew.first_look (rule : Anew holds fired looks) {n : ℕ} {c : Choice} :
    fired n c ↔ looks n c ∧ holds n c ∧ ∀ m < n, looks m c → holds m c → EndedSince holds m n c := by
  constructor
  · intro fires
    obtain ⟨look, here, since⟩ := (rule n c).mp fires
    refine ⟨look, here, fun m before look' here' => ?_⟩
    by_cases now : fired m c
    · exact since m before now
    · have known : ∃ k < m, fired k c ∧ ¬ EndedSince holds k m c := by
        by_contra none
        push Not at none
        exact now ((rule m c).mpr ⟨look', here', none⟩)
      obtain ⟨k, earlier, fires', still⟩ := known
      exact ((since k (earlier.trans before) fires').split m).resolve_left still
  · rintro ⟨look, here, first⟩
    exact (rule n c).mpr ⟨look, here, fun m before fires =>
      first m before ((rule m c).mp fires).1 ((rule m c).mp fires).2.1⟩

/-- Its firings, for all that may be looked at whenever. -/
def firings (holds looks : ℕ → Choice → Prop) (n : ℕ) (c : Choice) : Prop :=
  looks n c ∧ holds n c ∧ ∀ m < n, looks m c → holds m c → EndedSince holds m n c

theorem anew_firings (holds looks : ℕ → Choice → Prop) : Anew holds (firings holds looks) looks := by
  classical
  intro n c
  constructor
  · rintro ⟨look, here, first⟩
    exact ⟨look, here, fun m before fires => first m before fires.1 fires.2.1⟩
  · rintro ⟨look, here, since⟩
    refine ⟨look, here, fun m before look' here' => by_contra fun still => ?_⟩
    have some_ : ∃ k, looks k c ∧ holds k c ∧ ¬ EndedSince holds k n c := ⟨m, look', here', still⟩
    obtain ⟨look₀, here₀, still₀⟩ := Nat.find_spec some_
    have le : Nat.find some_ ≤ m := Nat.find_min' some_ ⟨look', here', still⟩
    refine still₀ (since _ (by omega) ⟨look₀, here₀, fun l less look₁ here₁ => ?_⟩)
    have ended : EndedSince holds l n c := by_contra fun still₁ => Nat.find_min some_ less ⟨look₁, here₁, still₁⟩
    exact (ended.split (Nat.find some_)).resolve_right still₀

/-- **There is one such rule**, whatever holds and whenever it looks. -/
theorem anew_iff : Anew holds fired looks ↔ ∀ n c, fired n c ↔ firings holds looks n c := by
  constructor
  · exact fun rule n c => rule.first_look
  · intro same
    have : fired = firings holds looks := funext fun n => funext fun c => propext (same n c)
    exact this ▸ anew_firings holds looks

/-- **Who decides in another way has the same rule**, as far as this choice goes, if his verdicts are right where he is
asked: for a firing with it, when it holds again. -/
theorem decides_rightly {c : Choice} {verdict : ℕ → ℕ → Prop}
    (right : ∀ m n, m < n → holds m c → holds n c → (verdict m n ↔ EndedSince holds m n c)) :
    (∀ n, fired n c ↔ looks n c ∧ holds n c ∧ ∀ m < n, fired m c → verdict m n) ↔
      ∀ n, fired n c ↔ firings holds looks n c := by
  have one : (∀ n, fired n c ↔ firings holds looks n c) ↔
      ∀ n, fired n c ↔ looks n c ∧ holds n c ∧ ∀ m < n, fired m c → EndedSince holds m n c := by
    have := anew_iff (holds := fun n (_ : Unit) => holds n c) (fired := fun n _ => fired n c)
      (looks := fun n _ => looks n c)
    exact ⟨fun same n => this.mpr (fun n _ => same n) n (), fun rule n => this.mp (fun n _ => rule n) n ()⟩
  rw [one]
  constructor
  · intro rule n
    rw [rule n]
    exact and_congr_right fun _ => and_congr_right fun now => forall₂_congr fun m before => forall_congr' fun fires =>
      right m n before ((rule m).mp fires).2.1 now
  · intro rule n
    rw [rule n]
    exact and_congr_right fun _ => and_congr_right fun now => forall₂_congr fun m before => forall_congr' fun fires =>
      (right m n before ((rule m).mp fires).2.1 now).symm

/-- **Looks at other times leave no trace.** Two courses with the same states, looked at alike in the present time of
the choice: at this look the rule does the same, however often it has looked before. -/
theorem looks_elsewhere (rule : Anew holds fired looks) (rule' : Anew holds fired' looks') {n : ℕ} {c : Choice}
    (now : looks n c ↔ looks' n c)
    (lately : ∀ m < n, holds m c → ¬ EndedSince holds m n c → (looks m c ↔ looks' m c)) :
    fired n c ↔ fired' n c := by
  rw [rule.first_look, rule'.first_look, now]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun m before => ?_
  by_cases ended : EndedSince holds m n c
  · simp [ended]
  · constructor
    · exact fun first look here => first ((lately m before here ended).mpr look) here
    · exact fun first look here => first ((lately m before here ended).mp look) here

/-! ## Once each time -/

open Classical in
/-- **How often the choice has begun to hold**, up to the moment `n`. -/
noncomputable def times (holds : ℕ → Choice → Prop) : ℕ → Choice → ℕ
  | 0, c => if holds 0 c then 1 else 0
  | n + 1, c => times holds n c + if holds (n + 1) c ∧ ¬ holds n c then 1 else 0

theorem times_congr {holds' : ℕ → Choice' → Prop} {c : Choice} {c' : Choice'} {n : ℕ}
    (same : ∀ k ≤ n, holds k c ↔ holds' k c') : times holds n c = times holds' n c' := by
  classical
  induction n with
  | zero => exact if_congr (same 0 (Nat.le_refl _)) rfl rfl
  | succ n ih =>
    exact congrArg₂ _ (ih fun k le => same k (by omega))
      (if_congr (and_congr (same (n + 1) (Nat.le_refl _)) (not_congr (same n (by omega)))) rfl rfl)

theorem times_le_of_le {m n : ℕ} (le : m ≤ n) (c : Choice) : times holds m c ≤ times holds n c := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- While the choice holds the number stays, and when it has ended and holds again the number has grown. -/
theorem times_eq_iff {m n : ℕ} {c : Choice} (le : m ≤ n) (here : holds m c) (there : holds n c) :
    times holds m c = times holds n c ↔ ¬ EndedSince holds m n c := by
  have both : ∀ n, m ≤ n → (¬ EndedSince holds m n c → times holds n c = times holds m c ∧ holds n c) ∧
      (EndedSince holds m n c → holds n c → times holds m c < times holds n c) := by
    intro n le
    induction n, le using Nat.le_induction with
    | base => exact ⟨fun _ => ⟨rfl, here⟩, fun ⟨j, after, upTo, _⟩ => by omega⟩
    | succ n le ih =>
      obtain ⟨still, grown⟩ := ih
      constructor
      · intro held
        have before := still fun ended => held (ended.later (Nat.le_succ n))
        have now : holds (n + 1) c := not_ended_iff.mp held (n + 1) (by omega) (Nat.le_refl _)
        exact ⟨by simp [times, before], now⟩
      · intro ended now
        by_cases was : holds n c
        · have earlier : EndedSince holds m n c := by
            obtain ⟨j, after, upTo, ends⟩ := ended
            refine ⟨j, after, ?_, ends⟩
            rcases Nat.lt_or_ge n j with last | before
            · obtain rfl : j = n + 1 := by omega
              exact absurd now ends
            · exact before
          exact (grown earlier was).trans_le (Nat.le_add_right _ _)
        · have : times holds (n + 1) c = times holds n c + 1 := by simp [times, now, was]
          have := times_le_of_le (holds := holds) le c
          omega
  constructor
  · exact fun same ended => absurd same (Nat.ne_of_lt ((both n le).2 ended there))
  · exact fun held => ((both n le).1 held).1.symm

/-- Each time that is counted has come. -/
theorem times_reached {n k : ℕ} {c : Choice} (some_ : 1 ≤ k) (upTo : k ≤ times holds n c) :
    ∃ m ≤ n, holds m c ∧ times holds m c = k := by
  induction n with
  | zero =>
    by_cases here : holds 0 c
    · have : times holds 0 c = 1 := by simp [times, here]
      exact ⟨0, Nat.le_refl _, here, by omega⟩
    · have : times holds 0 c = 0 := by simp [times, here]
      omega
  | succ n ih =>
    by_cases before : k ≤ times holds n c
    · obtain ⟨m, le, here, same⟩ := ih before
      exact ⟨m, by omega, here, same⟩
    · by_cases begins : holds (n + 1) c ∧ ¬ holds n c
      · have : times holds (n + 1) c = times holds n c + 1 := by simp [times, begins]
        exact ⟨n + 1, Nat.le_refl _, begins.1, by omega⟩
      · have : times holds (n + 1) c = times holds n c := by simp [times, begins]
        omega

theorem times_pos {n : ℕ} {c : Choice} (here : holds n c) : 1 ≤ times holds n c := by
  induction n with
  | zero => simp [times, here]
  | succ n ih =>
    by_cases was : holds n c
    · exact (ih was).trans (Nat.le_add_right _ _)
    · simp [times, here, was]

/-- **Never twice in one time.** -/
theorem Anew.once (rule : Anew holds fired looks) {m n : ℕ} {c : Choice} (fires : fired m c) (fires' : fired n c)
    (same : times holds m c = times holds n c) : m = n := by
  obtain ⟨-, here, since⟩ := (rule m c).mp fires
  obtain ⟨-, here', since'⟩ := (rule n c).mp fires'
  rcases Nat.lt_trichotomy m n with first | rfl | second
  · exact absurd (since' m first fires) ((times_eq_iff first.le here here').mp same)
  · rfl
  · exact absurd (since n second fires') ((times_eq_iff second.le here' here).mp same.symm)

/-- **Once in each time that has a look.** `k` counts the times that the choice has held, up to the moment `N`. -/
theorem Anew.each_time (rule : Anew holds fired looks) {N k : ℕ} {c : Choice} :
    (∃ n ≤ N, fired n c ∧ times holds n c = k) ↔ ∃ n ≤ N, looks n c ∧ holds n c ∧ times holds n c = k := by
  classical
  constructor
  · rintro ⟨n, le, fires, same⟩
    exact ⟨n, le, ((rule n c).mp fires).1, ((rule n c).mp fires).2.1, same⟩
  · intro some_
    obtain ⟨le, look, here, same⟩ := Nat.find_spec some_
    refine ⟨Nat.find some_, le, rule.first_look.mpr ⟨look, here, fun m before look' here' => ?_⟩, same⟩
    by_contra still
    have same' := (times_eq_iff before.le here' here).mpr still
    exact Nat.find_min some_ before ⟨by omega, look', here', same'.trans same⟩

/-- **Each time that the choice holds has a look**, up to the moment `N`. -/
def EachLookedAt (holds looks : ℕ → Choice → Prop) (N : ℕ) (c : Choice) : Prop :=
  ∀ m ≤ N, holds m c → ∃ n ≤ N, looks n c ∧ holds n c ∧ times holds n c = times holds m c

theorem Anew.inside (rule : Anew holds fired looks) {n N : ℕ} {c : Choice} (fires : fired n c) (le : n ≤ N) :
    times holds n c ∈ Finset.Icc 1 (times holds N c) :=
  Finset.mem_Icc.mpr ⟨times_pos ((rule n c).mp fires).2.1, times_le_of_le le c⟩

open Classical in
/-- **It doesn't fire more often with a choice than that has begun to hold.** -/
theorem Anew.not_more_often (rule : Anew holds fired looks) (N : ℕ) (c : Choice) :
    Nat.count (fired · c) (N + 1) ≤ times holds N c := by
  rw [Nat.count_eq_card_filter_range, ← Nat.add_sub_cancel (n := times holds N c) (m := 1), ← Nat.card_Icc]
  refine Finset.card_le_card_of_injOn (times holds · c) (fun n member => ?_) fun m member n member' same => ?_
  · obtain ⟨inside, fires⟩ := Finset.mem_filter.mp member
    exact Finset.mem_coe.mpr (rule.inside fires (Nat.lt_succ_iff.mp (Finset.mem_range.mp inside)))
  · exact rule.once (Finset.mem_filter.mp member).2 (Finset.mem_filter.mp member').2 same

open Classical in
/-- **It fires as often as the choice has begun to hold exactly if each time has a look.** -/
theorem Anew.as_often_iff (rule : Anew holds fired looks) {N : ℕ} {c : Choice} :
    Nat.count (fired · c) (N + 1) = times holds N c ↔ EachLookedAt holds looks N c := by
  constructor
  · intro same m le here
    have inside : ((Finset.range (N + 1)).filter (fired · c)).image (times holds · c) ⊆
        Finset.Icc 1 (times holds N c) := by
      intro k reached
      obtain ⟨n, member, rfl⟩ := Finset.mem_image.mp reached
      obtain ⟨inside, fires⟩ := Finset.mem_filter.mp member
      exact rule.inside fires (Nat.lt_succ_iff.mp (Finset.mem_range.mp inside))
    have all := Finset.eq_of_subset_of_card_le inside (by
      rw [Finset.card_image_of_injOn fun m member n member' same => rule.once (Finset.mem_filter.mp member).2
        (Finset.mem_filter.mp member').2 same, ← Nat.count_eq_card_filter_range, same, Nat.card_Icc]
      omega)
    have reached : times holds m c ∈ Finset.Icc 1 (times holds N c) :=
      Finset.mem_Icc.mpr ⟨times_pos here, times_le_of_le le c⟩
    rw [← all] at reached
    obtain ⟨n, member, same'⟩ := Finset.mem_image.mp reached
    obtain ⟨inside', fires⟩ := Finset.mem_filter.mp member
    exact rule.each_time.mp ⟨n, Nat.lt_succ_iff.mp (Finset.mem_range.mp inside'), fires, same'⟩
  · refine fun looked => Nat.le_antisymm (rule.not_more_often N c) ?_
    rw [Nat.count_eq_card_filter_range]
    conv_lhs => rw [← Nat.add_sub_cancel (n := times holds N c) (m := 1), ← Nat.card_Icc]
    refine Finset.card_le_card_of_surjOn (times holds · c) fun k member => ?_
    obtain ⟨some_, upTo⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp member)
    obtain ⟨m, le, here, rfl⟩ := times_reached some_ upTo
    obtain ⟨n, le', fires, same⟩ := rule.each_time.mpr (looked m le here)
    exact ⟨n, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fires⟩), same⟩

open Classical in
/-- **The same firings, whenever it looks.** In two courses the choice has begun to hold equally often, and each time
has a look. Then the rule has fired equally often with it. -/
theorem same_firings {holds' fired' looks' : ℕ → Choice' → Prop} (rule : Anew holds fired looks)
    (rule' : Anew holds' fired' looks') {N N' : ℕ} {c : Choice} {c' : Choice'} (looked : EachLookedAt holds looks N c)
    (looked' : EachLookedAt holds' looks' N' c') (alike : times holds N c = times holds' N' c') :
    Nat.count (fired · c) (N + 1) = Nat.count (fired' · c') (N' + 1) := by
  rw [rule.as_often_iff.mpr looked, rule'.as_often_iff.mpr looked', alike]

/-! ## Who notices less -/

/-- **A rule that goes by what it notices.** `noticed j c` says that it gets to know that the choice doesn't hold at the
moment `j`. At a look it fires with each choice that holds, and of which it has noticed an end since each time that it
fired with it. With `noticed j c := ¬ holds j c` this is the rule above. -/
def ByNotice (holds noticed fired looks : ℕ → Choice → Prop) : Prop :=
  ∀ n c, fired n c ↔ looks n c ∧ holds n c ∧ ∀ m < n, fired m c → ∃ j, m < j ∧ j ≤ n ∧ noticed j c

theorem anew_iff_byNotice : Anew holds fired looks ↔ ByNotice holds (fun j c => ¬ holds j c) fired looks := Iff.rfl

section Noticing

variable {noticed : ℕ → Choice → Prop} (rule : ByNotice holds noticed fired looks)

include rule

/-- After a look at a choice that holds it has fired with it, and noticed no end since then. -/
theorem ByNotice.done_after {l : ℕ} {c : Choice} (look : looks l c) (here : holds l c) :
    ∃ m ≤ l, fired m c ∧ ¬ ∃ j, m < j ∧ j ≤ l ∧ noticed j c := by
  by_cases now : fired l c
  · exact ⟨l, Nat.le_refl _, now, fun ⟨j, after, upTo, _⟩ => by omega⟩
  · by_contra none
    push Not at none
    exact now ((rule l c).mpr ⟨look, here, fun m before fires => none m before.le fires⟩)

variable (sound : ∀ j c, noticed j c → ¬ holds j c)

include sound

/-- **It fires only where the rule above fires**, so never twice in one time. -/
theorem ByNotice.fires_rightly {n : ℕ} {c : Choice} (fires : fired n c) : firings holds looks n c := by
  obtain ⟨look, here, since⟩ := (rule n c).mp fires
  refine ⟨look, here, fun m before look' here' => ?_⟩
  obtain ⟨k, le, fires', none⟩ := rule.done_after look' here'
  obtain ⟨j, after, upTo, notice⟩ := since k (by omega) fires'
  exact ⟨j, by_contra fun early => none ⟨j, after, by omega, notice⟩, upTo, sound j c notice⟩

/-- **It fires as the rule above exactly if it misses no end** between two looks that both find the choice. -/
theorem ByNotice.anew_iff_misses_none : Anew holds fired looks ↔ ∀ m n c, m < n → looks m c → holds m c → looks n c →
    holds n c → EndedSince holds m n c → ∃ j, m < j ∧ j ≤ n ∧ noticed j c := by
  constructor
  · intro anew m n c _ look here look' now ⟨j, after, upTo, ends⟩
    by_contra none
    obtain ⟨k, le, fires, none'⟩ := rule.done_after look here
    obtain ⟨n', le', fires', still⟩ := (anew_iff_byNotice.mp anew).done_after look' now
    have later : j ≤ n' := by_contra fun early => still ⟨j, by omega, upTo, ends⟩
    obtain ⟨i, after', upTo', notice⟩ := ((rule n' c).mp fires').2.2 k (by omega) fires
    rcases Nat.lt_or_ge m i with new | old
    · exact none ⟨i, new, by omega, notice⟩
    · exact none' ⟨i, after', old, notice⟩
  · intro misses n c
    constructor
    · intro fires
      obtain ⟨look, here, since⟩ := (rule n c).mp fires
      exact ⟨look, here, fun m before fires' =>
        let ⟨j, after, upTo, notice⟩ := since m before fires'
        ⟨j, after, upTo, sound j c notice⟩⟩
    · rintro ⟨look, here, since⟩
      exact (rule n c).mpr ⟨look, here, fun m before fires =>
        misses m n c before ((rule m c).mp fires).1 ((rule m c).mp fires).2.1 look here (since m before fires)⟩

end Noticing

/-- **One bit for each choice**: whether the rule remembers a firing with it before the moment `n`. A look at a choice
that holds sets it, and a notice clears it. -/
def remembers (holds noticed looks : ℕ → Choice → Prop) : ℕ → Choice → Prop
  | 0, _ => False
  | n + 1, c => (looks n c ∧ holds n c ∨ remembers holds noticed looks n c) ∧ ¬ noticed (n + 1) c

/-- **That is enough.** So there is such a rule, whatever it notices, and for each choice with which it has fired it has
only to know whether it has noticed an end since. -/
theorem byNotice_remembers (holds noticed looks : ℕ → Choice → Prop) :
    ByNotice holds noticed (fun n c => looks n c ∧ holds n c ∧ ¬ remembers holds noticed looks n c) looks := by
  have known : ∀ n c, remembers holds noticed looks n c ↔ ∃ m < n,
      (looks m c ∧ holds m c ∧ ¬ remembers holds noticed looks m c) ∧ ¬ ∃ j, m < j ∧ j ≤ n ∧ noticed j c := by
    intro n c
    induction n with
    | zero => simp [remembers]
    | succ n ih =>
      constructor
      · rintro ⟨now | before, quiet⟩
        · by_cases already : remembers holds noticed looks n c
          · obtain ⟨m, less, fires, none⟩ := ih.mp already
            refine ⟨m, by omega, fires, fun ⟨j, after, upTo, notice⟩ => ?_⟩
            rcases Nat.lt_or_ge n j with last | early
            · obtain rfl : j = n + 1 := by omega
              exact quiet notice
            · exact none ⟨j, after, early, notice⟩
          · refine ⟨n, Nat.lt_succ_self n, ⟨now.1, now.2, already⟩, fun ⟨j, after, upTo, notice⟩ => ?_⟩
            obtain rfl : j = n + 1 := by omega
            exact quiet notice
        · obtain ⟨m, less, fires, none⟩ := ih.mp before
          refine ⟨m, by omega, fires, fun ⟨j, after, upTo, notice⟩ => ?_⟩
          rcases Nat.lt_or_ge n j with last | early
          · obtain rfl : j = n + 1 := by omega
            exact quiet notice
          · exact none ⟨j, after, early, notice⟩
      · rintro ⟨m, less, fires, none⟩
        refine ⟨?_, fun notice => none ⟨n + 1, less, Nat.le_refl _, notice⟩⟩
        rcases Nat.lt_or_ge m n with before | last
        · exact .inr (ih.mpr ⟨m, before, fires, fun ⟨j, after, upTo, notice⟩ => none ⟨j, after, by omega, notice⟩⟩)
        · obtain rfl : m = n := by omega
          exact .inl ⟨fires.1, fires.2.1⟩
  intro n c
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [known]
  simp only [not_exists, not_and]
  exact forall₂_congr fun m _ => ⟨fun since fires => by_contra fun none => since fires fun j after upTo notice =>
    none ⟨j, after, upTo, notice⟩, fun since fires none =>
      let ⟨j, after, upTo, notice⟩ := since fires
      none j after upTo notice⟩

/-- **A rule that goes by its looks alone** notices an end only when it looks. -/
theorem by_looks (holds : ℕ → Choice → Prop) (turns : ℕ → Prop) :
    ByNotice holds (fun j c => turns j ∧ ¬ holds j c) (FiringAgain.fires holds turns) fun n _ => turns n := by
  intro n c
  refine and_congr_right fun _ => and_congr_right fun here => ?_
  rw [FiringAgain.memory_iff]
  constructor
  · intro forgotten m before fires
    by_contra none
    push Not at none
    exact forgotten ⟨m, before, fires, fun j after less turn => none j after less.le turn⟩
  · rintro since ⟨m, before, fires, found⟩
    obtain ⟨j, after, upTo, turn, ends⟩ := since m before fires
    exact ends (found j after (lt_of_le_of_ne upTo fun same => ends (same ▸ here)) turn)

/-- So it fires with a choice once each time that this holds exactly if some look sees each end that lies between two
looks. -/
theorem by_looks_anew_iff (holds : ℕ → Choice → Prop) (turns : ℕ → Prop) :
    Anew holds (FiringAgain.fires holds turns) (fun n _ => turns n) ↔ ∀ m n c, m < n → turns m → holds m c → turns n →
      holds n c → EndedSince holds m n c → ∃ j, m < j ∧ j ≤ n ∧ turns j ∧ ¬ holds j c :=
  (by_looks holds turns).anew_iff_misses_none fun _ _ => And.right

/-! ## What nobody has seen -/

/-- **A time in which nobody looks passes**, for each rule that fires only with what holds when it looks. -/
theorem nobody_looked (sound : ∀ n c, fired n c → looks n c ∧ holds n c) {k : ℕ} {c : Choice}
    (nobody : ∀ n, holds n c → times holds n c = k → ¬ looks n c) {n : ℕ} (fires : fired n c) :
    times holds n c ≠ k :=
  fun same => nobody n (sound n c fires).2 same (sound n c fires).1

open Classical in
/-- **No rule does better** that fires only with what holds when it looks, and never twice in one time. -/
theorem Anew.no_better (rule : Anew holds fired looks) {other : ℕ → Choice → Prop}
    (sound : ∀ n c, other n c → looks n c ∧ holds n c) {c : Choice}
    (once : ∀ m n, other m c → other n c → times holds m c = times holds n c → m = n) (N : ℕ) :
    Nat.count (other · c) (N + 1) ≤ Nat.count (fired · c) (N + 1) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have first : ∀ n, other n c → ∃ m ≤ n, fired m c ∧ times holds m c = times holds n c := fun n fires => by
    obtain ⟨look, here⟩ := sound n c fires
    obtain ⟨m, le, fires', still⟩ := (anew_iff_byNotice.mp rule).done_after look here
    exact ⟨m, le, fires', (times_eq_iff le ((rule m c).mp fires').2.1 here).mpr still⟩
  choose! at_ le fires same using first
  refine Finset.card_le_card_of_injOn at_ (fun n member => ?_) fun m member n member' eq => ?_
  · obtain ⟨inside, fires'⟩ := Finset.mem_filter.mp member
    have := Finset.mem_range.mp inside
    have := le n fires'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fires n fires'⟩)
  · have fires' := (Finset.mem_filter.mp member).2
    have fires'' := (Finset.mem_filter.mp member').2
    exact once m n fires' fires'' (by rw [← same m fires', ← same n fires'', eq])

/-! ## What has to be kept -/

/-- **A mark may be moved** to a later moment exactly if the choice has held up to then. -/
theorem mark_may_move_iff {l m : ℕ} {c : Choice} (le : l ≤ m) :
    (∀ n, m ≤ n → (EndedSince holds l n c ↔ EndedSince holds m n c)) ↔ ¬ EndedSince holds l m c := by
  constructor
  · intro same ended
    obtain ⟨j, after, upTo, _⟩ := (same m (Nat.le_refl _)).mp ended
    omega
  · exact fun held n _ => ⟨fun ended => (ended.split m).resolve_left held, fun ended => ended.earlier le⟩

/-- The last look before the moment `n`. -/
def LastLook (looks : ℕ → Choice → Prop) (m n : ℕ) (c : Choice) : Prop :=
  m < n ∧ looks m c ∧ ∀ j, m < j → j < n → ¬ looks j c

theorem exists_lastLook {m n : ℕ} {c : Choice} (before : m < n) (look : looks m c) :
    ∃ l, m ≤ l ∧ LastLook looks l n c := by
  induction n, before using Nat.le_induction with
  | base => exact ⟨m, Nat.le_refl _, Nat.lt_succ_self m, look, fun j after less => by omega⟩
  | succ n before ih =>
    by_cases now : looks n c
    · exact ⟨n, by omega, Nat.lt_succ_self n, now, fun j after less => by omega⟩
    · obtain ⟨l, le, less, look', none⟩ := ih
      refine ⟨l, le, by omega, look', fun j after less' => ?_⟩
      rcases Nat.lt_or_ge j n with earlier | same
      · exact none j after earlier
      · obtain rfl : j = n := by omega
        exact now

/-- **Of all looks only the last has to be kept**: when it was, and whether it found the choice. The rule fires if that
look didn't find it, or if the choice has ended since. -/
theorem Anew.last_look (rule : Anew holds fired looks) {n : ℕ} {c : Choice} :
    fired n c ↔ looks n c ∧ holds n c ∧ ∀ m, LastLook looks m n c → holds m c → EndedSince holds m n c := by
  rw [rule.first_look]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun first m last => first m last.1 last.2.1, ?_⟩
  intro last m before look here
  obtain ⟨l, le, isLast⟩ := exists_lastLook before look
  by_cases found : holds l c
  · exact (last l isLast found).earlier le
  · have : m ≠ l := fun same => found (same ▸ here)
    exact ⟨l, by omega, isLast.1.le, found⟩

/-- **Nothing is left to do**: with each choice that holds now the rule has fired in this time. -/
def Done (holds fired : ℕ → Choice → Prop) (l : ℕ) : Prop :=
  ∀ c, holds l c → ∃ m ≤ l, fired m c ∧ ¬ EndedSince holds m l c

/-- After a look at a choice that holds, it has fired with it in this time. -/
theorem Anew.done_after (rule : Anew holds fired looks) {l : ℕ} {c : Choice} (look : looks l c) (here : holds l c) :
    ∃ m ≤ l, fired m c ∧ ¬ EndedSince holds m l c :=
  (anew_iff_byNotice.mp rule).done_after look here

/-- **From a moment at which nothing was left to do**, only what has happened since matters: the rule fires with what
holds and hasn't held all the time since then, and has ended since each later firing with it. -/
theorem Anew.since_done (rule : Anew holds fired looks) {l n : ℕ} (done : Done holds fired l) (later : l < n)
    {c : Choice} : fired n c ↔ looks n c ∧ holds n c ∧ (∃ j, l ≤ j ∧ j ≤ n ∧ ¬ holds j c) ∧
      ∀ m, l < m → m < n → fired m c → EndedSince holds m n c := by
  rw [rule n c]
  refine and_congr_right fun _ => and_congr_right fun here => ?_
  constructor
  · intro since
    refine ⟨by_contra fun held => ?_, fun m _ before => since m before⟩
    push Not at held
    obtain ⟨m, le, fires, still⟩ := done c (held l (Nat.le_refl _) later.le)
    rcases (since m (by omega) fires).split l with ended | ⟨j, after, upTo, ends⟩
    · exact still ended
    · exact ends (held j after.le upTo)
  · rintro ⟨⟨j, from_, upTo, ends⟩, since⟩ m before fires
    rcases Nat.lt_or_ge l m with after | early
    · exact since m after before fires
    · refine ⟨j, lt_of_le_of_ne (early.trans from_) fun same => ends (same ▸ ((rule m c).mp fires).2.1), upTo, ends⟩

/-- **One moment is enough** for a rule that judges all its choices at one moment, at each look. It keeps nothing of any
choice, only when it looked last: it fires with what holds and hasn't held all the time since then. If it fires with one
choice after the other, each firing is a moment of its own, and `Anew.since_done` tells what it has to keep. -/
theorem Anew.one_moment {turns : ℕ → Prop} (rule : Anew holds fired fun n _ => turns n) {n : ℕ} {c : Choice} :
    fired n c ↔ turns n ∧ holds n c ∧ ∀ l < n, turns l → (∀ j, l < j → j < n → ¬ turns j) →
      ∃ j, l ≤ j ∧ j ≤ n ∧ ¬ holds j c := by
  rw [rule.last_look]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro since l before turn none
    by_cases found : holds l c
    · obtain ⟨j, after, upTo, ends⟩ := since l ⟨before, turn, none⟩ found
      exact ⟨j, after.le, upTo, ends⟩
    · exact ⟨l, Nat.le_refl _, before.le, found⟩
  · rintro since m ⟨before, turn, none⟩ found
    obtain ⟨j, from_, upTo, ends⟩ := since m before turn none
    exact ⟨j, lt_of_le_of_ne from_ fun same => ends (same ▸ found), upTo, ends⟩

/-! ## Rules that need no memory -/

/-- **A rule that keeps nothing** fires at each look with all that it finds. That is right exactly if a choice that it
found has ended before it finds it again. -/
theorem keeps_nothing_iff : Anew holds (fun n c => looks n c ∧ holds n c) looks ↔
    ∀ m n c, m < n → looks m c → holds m c → looks n c → holds n c → EndedSince holds m n c := by
  constructor
  · exact fun rule m n c before look here look' here' => ((rule n c).mp ⟨look', here'⟩).2.2 m before ⟨look, here⟩
  · exact fun ends n c => ⟨fun ⟨look, here⟩ => ⟨look, here, fun m before ⟨look', here'⟩ =>
      ends m n c before look' here' look here⟩, fun ⟨look, here, _⟩ => ⟨look, here⟩⟩

/-- So it is if a choice is spent by the firing with it. -/
theorem Anew.of_spent (rule : Anew holds fired looks) (spent : ∀ m n c, fired m c → m < n → ¬ holds n c) {n : ℕ}
    {c : Choice} : fired n c ↔ looks n c ∧ holds n c := by
  rw [rule n c]
  exact ⟨fun ⟨look, here, _⟩ => ⟨look, here⟩, fun ⟨look, here⟩ =>
    ⟨look, here, fun m before fires => absurd here (spent m n c fires before)⟩⟩

/-! ## Beside refraction -/

open Classical in
/-- Counted from the moment `n` back: for how long the choice has held without an end, `recency` in section 4.2.5 of
RIF-PRD. -/
noncomputable def recency (holds : ℕ → Choice → Prop) : ℕ → Choice → ℕ
  | 0, _ => 1
  | n + 1, c => if holds n c then 1 + recency holds n c else 1

open Classical in
/-- How long ago the rule has fired with it last, `lastPicked` there. -/
noncomputable def lastPicked (fired : ℕ → Choice → Prop) : ℕ → Choice → ℕ
  | 0, _ => 1
  | n + 1, c => if fired n c then 1 else 1 + lastPicked fired n c

theorem refracted_iff {n : ℕ} {c : Choice} (sound : ∀ m, fired m c → holds m c) :
    lastPicked fired n c < recency holds n c ↔ ∃ m < n, fired m c ∧ ∀ j, m < j → j < n → holds j c := by
  have some_ : ∀ n, 1 ≤ recency holds n c := fun n => by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n => rw [recency]; split <;> omega
  induction n with
  | zero => simp [lastPicked, recency]
  | succ n ih =>
    by_cases now : fired n c
    · have here := sound n now
      have := some_ n
      simp only [lastPicked, recency, now, here, ite_true]
      exact ⟨fun _ => ⟨n, Nat.lt_succ_self n, now, fun j after before => by omega⟩, fun _ => by omega⟩
    · have older : ∀ {m}, m < n + 1 → fired m c → m < n := fun before fires =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp before) fun same => now (same ▸ fires)
      by_cases here : holds n c
      · simp only [lastPicked, recency, now, here, ite_true, ite_false, Nat.add_lt_add_iff_left, ih]
        constructor
        · rintro ⟨m, before, fires, held⟩
          refine ⟨m, by omega, fires, fun j after less => ?_⟩
          rcases Nat.lt_or_ge j n with early | last
          · exact held j after early
          · obtain rfl : j = n := by omega
            exact here
        · rintro ⟨m, before, fires, held⟩
          exact ⟨m, older before fires, fires, fun j after less => held j after (by omega)⟩
      · simp only [lastPicked, recency, now, here, ite_false]
        exact ⟨fun less => by omega, fun ⟨m, before, fires, held⟩ =>
          absurd (held n (older before fires) (Nat.lt_succ_self n)) here⟩

/-- **The rule is refraction**, as the W3C dialect for production rules defines it: of the choices that hold, those are
passed over that have held in all states since the rule fired with them last. -/
theorem anew_iff_refraction : Anew holds fired looks ↔
    ∀ n c, fired n c ↔ looks n c ∧ holds n c ∧ ¬ lastPicked fired n c < recency holds n c := by
  have same : (∀ m c, fired m c → holds m c) → ∀ n c, holds n c →
      ((∀ m < n, fired m c → EndedSince holds m n c) ↔ ¬ lastPicked fired n c < recency holds n c) := by
    intro sound n c here
    rw [refracted_iff fun m => sound m c]
    constructor
    · rintro since ⟨m, before, fires, held⟩
      obtain ⟨j, after, upTo, ends⟩ := since m before fires
      exact ends (held j after (lt_of_le_of_ne upTo fun last => ends (last ▸ here)))
    · exact fun none m before fires => by_contra fun still =>
        none ⟨m, before, fires, fun j after less => not_ended_iff.mp still j after less.le⟩
  constructor
  · intro rule n c
    rw [rule n c]
    exact and_congr_right fun _ => and_congr_right fun here =>
      same (fun m c fires => ((rule m c).mp fires).2.1) n c here
  · intro rule n c
    rw [rule n c]
    exact and_congr_right fun _ => and_congr_right fun here =>
      (same (fun m c fires => ((rule m c).mp fires).2.1) n c here).symm

/-! ## Beside a history -/

/-- **It is a history from which each choice is removed as soon as it has ended**, whether the rule looks or not. -/
theorem anew_iff_removed : Anew holds fired looks ↔
    ∀ n c, fired n c ↔ looks n c ∧ holds n c ∧ ¬ Remembered holds fired (fun _ => True) n c := by
  refine forall₂_congr fun n c => ?_
  rw [remembered_iff]
  simp only [EndedSince, not_exists, not_and, not_forall, forall_true_left, exists_prop]

/-- **And one from which nothing is removed**, for a choice that never holds again when it has ended. -/
theorem history_is_enough {c : Choice} (forGood : ∀ i j n, i ≤ j → j ≤ n → holds i c → holds n c → holds j c) :
    (∀ n, fired n c ↔ looks n c ∧ holds n c ∧ ¬ Ever fired n c) ↔ ∀ n, fired n c ↔ firings holds looks n c := by
  rw [← decides_rightly (verdict := fun _ _ => False)]
  · exact forall_congr' fun n => by simp [Ever]
  · exact fun m n _ here now => ⟨False.elim, fun ⟨j, after, upTo, ends⟩ => ends (forGood m j n after.le upTo here now)⟩

/-! ## What happens otherwise -/

namespace Controls

open FiringAgain (possible)
open FiringAgain.Controls (watches net isDown possible_iff)

/-- **The server of `FiringAgain.Controls`** is down, alive at the moment `1`, and down again. The `whenever` there
tells it twice if it looks at the moment `1`, and once if it doesn't (`says_it_again`, `does_not_notice`). A rule that
goes by the journal tells it twice in any case. -/
theorem by_the_journal {looks : ℕ → Prop} (first : looks 0) (last : looks 2) (n : ℕ) :
    firings (possible watches net ()) (fun n _ => looks n) n isDown ↔ n = 0 ∨ n = 2 := by
  constructor
  · rintro ⟨_, here, since⟩
    have other := possible_iff.mp here
    by_contra later
    push Not at later
    obtain ⟨j, after, upTo, ends⟩ := since 2 (by omega) last (possible_iff.mpr (by decide))
    exact ends (possible_iff.mpr (by omega))
  · rintro (rfl | rfl)
    · exact ⟨first, possible_iff.mpr (by decide), fun m before => absurd before (Nat.not_lt_zero m)⟩
    · refine ⟨last, possible_iff.mpr (by decide), fun m before _ here => ⟨1, ?_, by decide, fun held => ?_⟩⟩
      · have := possible_iff.mp here
        omega
      · exact possible_iff.mp held rfl

/-- Down at each even moment. -/
def flickers (n : ℕ) (_ : Unit) : Prop := n % 2 = 0

/-- Who looks at the beginning and at the end alone. -/
def seldom (n : ℕ) (_ : Unit) : Prop := n = 0 ∨ n = 4

/-- **A time without a look passes.** The server is down three times. Who looks at the beginning and at the end alone
fires twice, and who looks at each moment three times. No rule helps that fires only with what holds when it looks. -/
theorem passed_by :
    (firings flickers seldom 0 () ∧ ¬ firings flickers seldom 2 () ∧ firings flickers seldom 4 ()) ∧
      firings flickers (fun _ _ => True) 0 () ∧ firings flickers (fun _ _ => True) 2 () ∧
      firings flickers (fun _ _ => True) 4 () := by
  have ended : ∀ m n, m < n → flickers m () → flickers n () → EndedSince flickers m n () := fun m n before here _ =>
    ⟨m + 1, by omega, before, by simp only [flickers] at here ⊢; omega⟩
  have fires : ∀ (looks : ℕ → Unit → Prop) (n : ℕ), looks n () → flickers n () → firings flickers looks n () :=
    fun _ n look here => ⟨look, here, fun m before _ here' => ended m n before here' here⟩
  exact ⟨⟨fires _ 0 (.inl rfl) rfl, fun ⟨look, _⟩ => by simp [seldom] at look, fires _ 4 (.inr rfl) rfl⟩,
    fires _ 0 trivial rfl, fires _ 2 trivial rfl, fires _ 4 trivial rfl⟩

/-- Down at all moments but the first. -/
def down (n : ℕ) (_ : Unit) : Prop := n ≠ 1

/-- **A mark that is set after the own step** misses what that step has ended. The rule makes itself what it excludes,
somebody takes it away, and the choice holds anew. -/
theorem mark_after_the_step : EndedSince down 0 2 () ∧ ¬ EndedSince down 1 2 () :=
  ⟨⟨1, by decide, by decide, by simp [down]⟩, fun ⟨j, after, _, ends⟩ => by simp only [down, not_not] at ends; omega⟩

/-- **A mark that is set before the firing** lets the rule fire twice in one time: the choice had ended before the
firing at the moment `2`, and not since. -/
theorem mark_before_the_firing : ¬ EndedSince down 2 3 () ∧ EndedSince down 0 3 () :=
  ⟨fun ⟨j, after, _, ends⟩ => by simp only [down, not_not] at ends; omega, ⟨1, by decide, by decide, by simp [down]⟩⟩

/-- **An earlier look in the same time** takes the firing. Who looks now for the first time fires, and who has looked
before has fired then. -/
theorem looked_before : firings (fun _ (_ : Unit) => True) (fun n _ => n = 1) 1 () ∧
    ¬ firings (fun _ (_ : Unit) => True) (fun _ _ => True) 1 () :=
  ⟨⟨rfl, trivial, fun _ before look => absurd look (Nat.ne_of_lt before)⟩, fun ⟨_, _, first⟩ =>
    let ⟨_, _, _, ends⟩ := first 0 (by decide) trivial trivial
    ends trivial⟩

/-- **A rule that keeps nothing** fires at each look, though nothing has ended, as if each moment were an end. -/
theorem keeping_nothing :
    ByNotice (fun _ (_ : Unit) => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) ∧
      ¬ Anew (fun _ (_ : Unit) => True) (fun _ _ => True) fun _ _ => True :=
  ⟨fun n _ => ⟨fun _ => ⟨trivial, trivial, fun _ before _ => ⟨n, before, Nat.le_refl _, trivial⟩⟩, fun _ => trivial⟩,
    fun rule =>
      let ⟨_, _, _, ends⟩ := ((rule 1 ()).mp trivial).2.2 0 (by decide) trivial
      ends trivial⟩

/-- **A choice that the last look has left out** has held all the time since then, and the rule has yet to fire with it.
So a moment serves for all choices only if nothing was left to do then. -/
theorem left_out : firings (fun _ (_ : Unit) => True) (fun n _ => n = 1) 1 () ∧
    ¬ Done (fun _ (_ : Unit) => True) (firings (fun _ _ => True) fun n _ => n = 1) 0 := by
  refine ⟨⟨rfl, trivial, fun m before look => absurd look (Nat.ne_of_lt before)⟩, fun done => ?_⟩
  obtain ⟨m, le, fires, _⟩ := done () trivial
  have := fires.1
  omega

end Controls

#print axioms Anew.first_look
#print axioms anew_iff
#print axioms decides_rightly
#print axioms looks_elsewhere
#print axioms Anew.once
#print axioms Anew.each_time
#print axioms Anew.as_often_iff
#print axioms same_firings
#print axioms ByNotice.fires_rightly
#print axioms ByNotice.anew_iff_misses_none
#print axioms byNotice_remembers
#print axioms by_looks_anew_iff
#print axioms nobody_looked
#print axioms Anew.no_better
#print axioms mark_may_move_iff
#print axioms Anew.last_look
#print axioms Anew.since_done
#print axioms Anew.one_moment
#print axioms keeps_nothing_iff
#print axioms Anew.of_spent
#print axioms anew_iff_refraction
#print axioms anew_iff_removed
#print axioms history_is_enough
#print axioms Controls.by_the_journal
#print axioms Controls.passed_by
#print axioms Controls.mark_after_the_step
#print axioms Controls.mark_before_the_firing
#print axioms Controls.looked_before
#print axioms Controls.keeping_nothing
#print axioms Controls.left_out

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
