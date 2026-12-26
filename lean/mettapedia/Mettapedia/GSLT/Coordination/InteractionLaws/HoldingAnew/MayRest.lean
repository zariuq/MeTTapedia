module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.OrderOfTurns
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.WithQuestions

/-!
# When a rule may rest

A rule that waits goes through its choices. Then it rests, until it is told that something has changed. If its looks
take no time, it has to look again exactly when a choice begins to hold (`woken_iff`). But a round can take time. The
rule judges one choice after the other, and meanwhile things come and go. Others do that, and its own questions do it,
too.

**A rule may rest when all that kept it from firing still holds** (`MayRest`). For each choice it has found a reason,
each at its own moment (`Reason`, `Found`). Whether it still holds depends on what has happened since (`StillHolds`):

* *Something is missing* that the choice uses. This still holds if no more of it have come than have gone.
* *Something is in the way* that the choice excludes. This still holds if no more of it have gone than have come.
* *Its question has said no.* This still holds if nobody else has touched what the question reads. What the rule's own
  questions have changed there is no news.
* *The rule has fired with it.* This still holds if nothing of the choice has gone and nothing has come that it
  excludes, not even something that is gone again. An equal thing put back is another one. And nobody else has touched
  what its question reads. (What comes and goes within one step was never there.)
* *Its question has said yes, and the firing was refused*, for the question itself had changed what it had read. This
  still holds if nobody else has touched that. Before it rests, the rule tries such a choice once more at once, so that
  no other question of its own has come in between.

All questions of a choice are one question here. What the rule's firings do counts as what others do.

| law | theorem | conditions |
|---|---|---|
| **at rest no choice is new**: one that holds now has held when it was judged | `KeptBack.not_new` | |
| if the rule looked again at once, it would find the same choices, and each would fail for the same reason | `MayRest.looks_again` | since a choice was judged nothing is left over of what it uses or excludes, and none of the rule's own questions has changed what its question reads |
| nothing is left to do | `MayRest.done` | the second one of these |
| without it only a choice can be left whose question had read something that a question of the rule has changed since | `KeptBack.only_answers` | |
| a pattern finds what it found at an earlier moment exactly if nothing is left over: of each thing that fits it as many have come since as have gone | `Journal.nothing_left_iff` | |
| from each of its looks to the end nothing is left over exactly if from each look to the next nothing is, and from the last one to the end | `Journal.asks_in_a_row` | |
| after a round the rule may rest exactly if something still keeps it from firing with each choice that has held with a yes | `last_round` | since a choice was judged nothing is left over of what it uses or excludes, and nobody else has touched what its question reads |
| **so rest is reached** | `rest_is_reached` | the same, the rule has fired with each choice that has held with a yes, and no step since has ended it |
| the rule may go on resting until something comes or goes that a choice uses or excludes, or somebody else touches what a question reads | `MayRest.later` | |
| a rule that looks whenever a choice begins to hold fires as if it looked at each moment, and otherwise it doesn't | `woken_iff` | its looks take no time |
| so does a rule that looks at a choice whenever nothing keeps it from firing | `rests_rightly` | the same, and none of its own questions changes what one of them reads |

For what is missing or in the way a rule can go by its patterns: if nothing is left over of what fits one, all that this
pattern has found still holds (`Journal.NothingLeft.still_holds`). By the law on looks in a row it needn't keep all
looks of a pattern. It counts from the last one on, and notes if at a look something was left over.

**There are limits**, for what the rule's own questions change is no news to its questions:

* One question has said no, then another one changes what the first has read, and now the first would say yes
  (`Controls.asked_too_early`). So the rule can miss a firing (`Controls.overslept`).
* A question spoils its own answer each time that it is asked. The rule never fires with this choice
  (`Controls.spoilt_each_time`).
* The rule has fired with a choice, and then another question makes the question of this one say no for a while. The
  rule doesn't notice that the choice has ended (`Controls.asked_again`).

If such changes were news, a rule would never rest where one question counts what another one logs
(`Controls.counts_the_log`).

**What never comes to rest**, and has to be so:

* A question adds at each look one more thing that a choice can use (`Controls.one_more_each_time`).
* A question takes away at each look what the rule has fired with, and puts an equal thing there. Nothing is left over,
  but each time it is another one, and the rule fires for it (`Controls.renewed_each_time`).
* The questions of two rules draw from one counter. What is an own change for one rule is somebody else's for the other
  (`Controls.two_draw`).

**What is easily done wrong:**

* All that its own questions do is news. Then a rule whose question draws a ticket never rests (`Controls.ticket`).
* Nothing that they do is news. Then a rule rests although its question has put there what it waits for
  (`Controls.replaced_job`), or has taken away what was in the way (`Controls.out_of_the_way`).
* What is left over is counted from the beginning of the round. But something can have been away just when a choice was
  judged (`Controls.passed_over`).
* Each thing that comes or goes is news, or what a question sees itself counts as a look of the rule. Then a rule never
  rests whose question writes a status again and again (`Controls.upsert`).
* A firing is forgotten only when something of the choice has gone. But the choice has also ended if something has come
  that it excludes, and is gone now (`Controls.stopped_for_a_while`), or if others have made its question say no in
  between (`Controls.asked_again`).
* A rule that takes something counts its firing as a reason. But the same choice can hold again with another thing that
  is equal (`Controls.one_more`).

## Where this is known

* Somebody finds nothing to do, and before he has gone to sleep he is told of something to do. For this race J. H.
  Saltzer invented the "wakeup waiting" switch (*Traffic control in a multiplexed computer system*, MIT, 1966, chapter
  three, page 29). What is needed is a way "to check a variable accessible to both processes, then get blocked before
  the other process can possibly change the value of the variable".
* It does no harm to be told of too much. A notice is "a hint to a waiting process", which "must reevaluate the
  situation each time it resumes" (B. W. Lampson, D. D. Redell, *Experience with processes and monitors in Mesa*, 1980,
  section 4).
* A transaction that waits does so "until at least one of the TVars read during the attempted transaction is written by
  another thread", and if then the old values are there again it goes on waiting (T. Harris, S. Marlow, S. Peyton Jones,
  M. Herlihy, *Composable memory transactions*, 2005, sections 3.2 and 6.3). What the attempt has written is undone
  there. Here what a question has changed stays, and it can be just what the rule waits for.
* In `OccurrenceCommits.Liveness.ParkedWakeups` a rule finds in one step that nothing holds, and goes to sleep. No
  firing is lost there if it is told of each step that makes a choice hold (`NoLostWakeup`).

A question is asked at one moment here. When the answers of one that takes longer still stand is in `StandingAnswers`.
All this is about a model. That a system's code keeps to it is another question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)

universe u v

/-! ## When it has to look -/

section Woken

variable {Choice : Type u} {holds looks : ℕ → Choice → Prop}

/-- **The choice begins to hold** at the moment `n`. -/
def BeginsAt (holds : ℕ → Choice → Prop) (n : ℕ) (c : Choice) : Prop := holds n c ∧ ∀ m, m + 1 = n → ¬ holds m c

/-- **The rule has fired with the choice in this time**, up to the moment `n`: it hasn't ended since. -/
def FiredInThisTime (holds fired : ℕ → Choice → Prop) (n : ℕ) (c : Choice) : Prop :=
  ∃ m ≤ n, fired m c ∧ ¬ EndedSince holds m n c

/-- Who looks at each moment fires with a choice when it begins to hold. -/
theorem firings_always {n : ℕ} {c : Choice} : firings holds (fun _ _ => True) n c ↔ BeginsAt holds n c := by
  constructor
  · rintro ⟨_, here, first⟩
    refine ⟨here, fun m next was => ?_⟩
    obtain ⟨j, after, upTo, ends⟩ := first m (by omega) trivial was
    obtain rfl : j = n := by omega
    exact ends here
  · rintro ⟨here, begins⟩
    refine ⟨trivial, here, fun m before _ was => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    have not_ := begins l rfl
    exact ⟨l, lt_of_le_of_ne (by omega) fun same => not_ (same ▸ was), by omega, not_⟩

/-- **It has to look exactly when a choice begins to hold.** If it looks then, and whenever else, it fires as if it
looked at each moment. -/
theorem woken_iff : (∀ n c, firings holds looks n c ↔ firings holds (fun _ _ => True) n c) ↔
    ∀ n c, BeginsAt holds n c → looks n c := by
  constructor
  · exact fun same n c begins => ((same n c).mpr (firings_always.mpr begins)).1
  · intro woken n c
    constructor
    · rintro ⟨_, here, first⟩
      refine firings_always.mpr ⟨here, fun m next was => ?_⟩
      obtain ⟨b, le, fires, still⟩ := (anew_firings holds fun _ _ => True).done_after trivial was
      have begins := firings_always.mp fires
      obtain ⟨j, after, upTo, ends⟩ := first b (by omega) (woken b c begins) begins.1
      rcases Nat.lt_or_ge m j with last | early
      · obtain rfl : j = n := by omega
        exact ends here
      · exact still ⟨j, after, early, ends⟩
    · intro fires
      exact ⟨woken n c (firings_always.mp fires), fires.2.1, fun m before _ => fires.2.2 m before trivial⟩

end Woken

/-! ## What is left over -/

section LeftOver

variable {Thing : Type u} [DecidableEq Thing] (J : Journal Thing)

/-- How many `x` have come from the moment `i` to the moment `n`. -/
def Journal.comeSince (i n : ℕ) (x : Thing) : ℕ := ∑ k ∈ Finset.Ico i n, (J.step k).make.count x

/-- How many `x` have gone from the moment `i` to the moment `n`. -/
def Journal.goneSince (i n : ℕ) (x : Thing) : ℕ := ∑ k ∈ Finset.Ico i n, (J.step k).take.count x

/-- **Nothing is left over** of what fits: from the moment `i` to the moment `n` as many of each thing have come as have
gone. -/
def Journal.NothingLeft (fits : Thing → Bool) (i n : ℕ) : Prop :=
  ∀ x, fits x = true → J.comeSince i n x = J.goneSince i n x

variable {J} {i m n : ℕ}

theorem Journal.balance_since (le : i ≤ n) (x : Thing) :
    (J.store n).count x + J.goneSince i n x = (J.store i).count x + J.comeSince i n x := by
  have before := J.balance i x
  have after := J.balance n x
  have come := Finset.sum_range_add_sum_Ico (fun k => (J.step k).make.count x) le
  have gone := Finset.sum_range_add_sum_Ico (fun k => (J.step k).take.count x) le
  simp only [Journal.gone, Journal.come] at before after
  simp only [Journal.goneSince, Journal.comeSince]
  omega

/-- **A pattern finds now what it found at the moment `i`** exactly if nothing is left over of what fits it. So a rule
that looks again because something is left over never does it without a cause. -/
theorem Journal.nothing_left_iff (le : i ≤ n) {fits : Thing → Bool} : J.NothingLeft fits i n ↔
    (J.store n).filter (fits · = true) = (J.store i).filter (fits · = true) := by
  rw [Multiset.ext]
  refine forall_congr' fun x => ?_
  have := J.balance_since le x
  by_cases fit : fits x = true
  · rw [Multiset.count_filter_of_pos (p := (fits · = true)) fit,
      Multiset.count_filter_of_pos (p := (fits · = true)) fit]
    exact ⟨fun same => by have := same fit; omega, fun same _ => by omega⟩
  · rw [Multiset.count_filter_of_neg (p := (fits · = true)) fit,
      Multiset.count_filter_of_neg (p := (fits · = true)) fit]
    exact ⟨fun _ => rfl, fun _ yes => absurd yes fit⟩

/-- **Looks in a row.** A pattern looks at the moments `asks 0`, `asks 1` and so on, and `asks k` is the end. From each
look to the end nothing is left over exactly if from each one to the next nothing is. So it is enough to count from the
last look on, and to note if at a look something was left over. Whatever happens later doesn't mend that. -/
theorem Journal.asks_in_a_row {fits : Thing → Bool} {asks : ℕ → ℕ} (later : Monotone asks) (k : ℕ) :
    (∀ i < k, J.NothingLeft fits (asks i) (asks k)) ↔ ∀ i < k, J.NothingLeft fits (asks i) (asks (i + 1)) := by
  have one {i j : ℕ} (le : i ≤ j) := J.nothing_left_iff (fits := fits) (later le)
  constructor
  · intro all i before
    have first := (one before.le).mp (all i before)
    refine (one (Nat.le_succ i)).mpr ?_
    rcases Nat.lt_or_ge (i + 1) k with more | last
    · exact ((one more.le).mp (all (i + 1) more)).symm.trans first
    · obtain rfl : k = i + 1 := by omega
      exact first
  · intro next i before
    refine (one before.le).mpr ?_
    have : ∀ j, i ≤ j → j ≤ k →
        (J.store (asks j)).filter (fits · = true) = (J.store (asks i)).filter (fits · = true) := by
      intro j le
      induction j, le using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ j le ih => exact fun upTo => ((one (Nat.le_succ j)).mp (next j (by omega))).trans (ih (by omega))
    exact this k before.le le_rfl

theorem sum_count_eq_zero {of : ℕ → Multiset Thing} {x : Thing} (none_ : ∀ k, i ≤ k → k < n → x ∉ of k) :
    ∑ k ∈ Finset.Ico i n, (of k).count x = 0 :=
  Finset.sum_eq_zero fun k inside =>
    Multiset.count_eq_zero_of_notMem (none_ k (Finset.mem_Ico.mp inside).1 (Finset.mem_Ico.mp inside).2)

/-- **Why a choice doesn't hold**: something is missing that it uses, or something is in the way that it excludes. -/
theorem not_enabled_iff {ρ : Rule Thing} {M : Multiset Thing} : ¬ ρ.Enabled M ↔
    (∃ x, M.count x < ρ.redex.count x) ∨ ∃ x, ρ.closed x = true ∧ ρ.redex.count x < M.count x := by
  constructor
  · intro not_
    by_contra none_
    push Not at none_
    refine not_ ⟨Multiset.le_iff_count.mpr none_.1, fun x beside => Bool.eq_false_iff.mpr fun closed => ?_⟩
    rw [← Multiset.count_pos, Multiset.count_sub] at beside
    have := none_.2 x closed
    omega
  · rintro (⟨x, few⟩ | ⟨x, closed, many⟩) ⟨there, avoids⟩
    · exact absurd (Multiset.count_le_of_le x there) (not_le.mpr few)
    · have : x ∈ M - ρ.redex := by
        rw [← Multiset.count_pos, Multiset.count_sub]
        omega
      exact Bool.false_ne_true ((avoids x this).symm.trans closed)

/-- **If nothing is left over of what a choice uses or excludes, it holds now exactly if it held then.** -/
theorem Journal.holds_iff_of_nothing_left {ρ : Rule Thing} (le : i ≤ n)
    (nothing : ∀ x, Sees ρ x → J.comeSince i n x = J.goneSince i n x) : J.holds n ρ ↔ J.holds i ρ := by
  have same : ∀ x, Sees ρ x → (J.store n).count x = (J.store i).count x := fun x sees => by
    have := J.balance_since le x
    have := nothing x sees
    omega
  refine not_iff_not.mp (not_enabled_iff.trans (Iff.trans ?_ not_enabled_iff.symm))
  refine or_congr (exists_congr fun x => ?_) (exists_congr fun x => and_congr_right fun closed => ?_)
  · by_cases need : x ∈ ρ.redex
    · rw [same x (.inl need)]
    · simp [Multiset.count_eq_zero_of_notMem need]
  · rw [same x (.inr closed)]

variable (J) in
/-- **No step ends the choice** from the moment `i` to the moment `n`: none takes something that it uses, or makes
something that it excludes. -/
def Journal.NoEnd (ρ : Rule Thing) (i n : ℕ) : Prop :=
  ∀ k, i ≤ k → k < n → (∀ x ∈ (J.step k).take, x ∉ ρ.redex) ∧ ∀ x ∈ (J.step k).make, ρ.closed x = false

/-- So it goes on holding. -/
theorem Journal.NoEnd.goes_on {ρ : Rule Thing} (no_end : J.NoEnd ρ i n) (here : J.holds i ρ) {j : ℕ} (from_ : i ≤ j)
    (upTo : j ≤ n) : J.holds j ρ := by
  by_contra not_
  rcases not_enabled_iff.mp not_ with ⟨x, few⟩ | ⟨x, closed, many⟩
  · have need : x ∈ ρ.redex := Multiset.count_pos.mp (by omega)
    have none_ : J.goneSince i j x = 0 :=
      sum_count_eq_zero fun k after before taken => (no_end k after (by omega)).1 x taken need
    have := J.balance_since from_ x
    exact not_enabled_iff.mpr (.inl ⟨x, by omega⟩) here
  · have none_ : J.comeSince i j x = 0 := sum_count_eq_zero fun k after before made =>
      Bool.false_ne_true (((no_end k after (by omega)).2 x made).symm.trans closed)
    have := J.balance_since from_ x
    exact not_enabled_iff.mpr (.inr ⟨x, closed, by omega⟩) here

end LeftOver

/-! ## What keeps a rule from firing -/

/-- **A rule with questions**: what each choice uses and excludes, and whether its question says yes. The question of
`c` reads only what fits `reads c`. -/
structure Asking (Thing : Type u) (Choice : Type v) where
  needs : Choice → Rule Thing
  yes : Choice → Multiset Thing → Bool
  reads : Choice → Thing → Bool
  only : ∀ c, ReadsOnly (reads c) (yes c)

/-- **What keeps a rule from firing** with a choice. -/
inductive Reason (Thing : Type u) where
  /-- Something is missing that the choice uses. -/
  | missing (x : Thing)
  /-- Something is in the way that the choice excludes. -/
  | in_the_way (x : Thing)
  /-- Its question has said no. -/
  | said_no
  /-- The rule has fired with it in this time. -/
  | has_fired
  /-- Its question has said yes, and the firing was refused. -/
  | refused

section Rounds

variable {Thing : Type u} [DecidableEq Thing] {Choice : Type v}

/-- The choice holds at the moment `n`, and its question would say yes. -/
def Asking.holds (R : Asking Thing Choice) (J : Journal Thing) (n : ℕ) (c : Choice) : Prop :=
  J.holds n (R.needs c) ∧ R.yes c (J.store n) = true

/-- **What the rule finds** when it judges the choice at the moment `i`. `fired m c` says that it has fired with `c` at
the moment `m`. A rule that takes something counts no firing. -/
def Found (R : Asking Thing Choice) (J : Journal Thing) (fired : ℕ → Choice → Prop) (i : ℕ) (c : Choice) :
    Reason Thing → Prop
  | .missing x => (J.store i).count x < (R.needs c).redex.count x
  | .in_the_way x => (R.needs c).closed x = true ∧ (R.needs c).redex.count x < (J.store i).count x
  | .said_no => J.holds i (R.needs c) ∧ R.yes c (J.store i) = false
  | .has_fired => R.holds J i c ∧ FiredInThisTime (R.holds J) fired i c
  | .refused => R.holds J i c

/-- **Only questions of the rule** touch from the moment `i` to the moment `n` what the question of `c` reads. `asker k`
is the choice whose question has made the step at the moment `k`, or `none` if no question of the rule has made it. -/
def Asking.OnlyOwn (R : Asking Thing Choice) (J : Journal Thing) (asker : ℕ → Option Choice) (i n : ℕ) (c : Choice) :
    Prop :=
  ∀ k, i ≤ k → k < n → J.Touched (R.reads c) k → asker k ≠ none

/-- **No question of the rule** touches from the moment `i` to the moment `n` what the question of `c` reads. -/
def Asking.OnlyOthers (R : Asking Thing Choice) (J : Journal Thing) (asker : ℕ → Option Choice) (i n : ℕ) (c : Choice) :
    Prop :=
  ∀ k, i ≤ k → k < n → J.Touched (R.reads c) k → asker k = none

/-- **It still holds** at the moment `n`, by what has happened since the moment `i`. -/
def StillHolds (R : Asking Thing Choice) (J : Journal Thing) (asker : ℕ → Option Choice) (i n : ℕ) (c : Choice) :
    Reason Thing → Prop
  | .missing x => J.comeSince i n x ≤ J.goneSince i n x
  | .in_the_way x => J.goneSince i n x ≤ J.comeSince i n x
  | .said_no => R.OnlyOwn J asker i n c
  | .has_fired => J.NoEnd (R.needs c) i n ∧ R.OnlyOwn J asker i n c
  | .refused => (∃ k, i ≤ k ∧ k < n ∧ asker k = some c ∧ J.Touched (R.reads c) k) ∧ R.OnlyOwn J asker i n c

/-- **Something keeps the rule from firing with the choice**: it was found at the moment `i`, and still holds at the
moment `n`. -/
def KeptBack (R : Asking Thing Choice) (J : Journal Thing) (asker : ℕ → Option Choice) (fired : ℕ → Choice → Prop)
    (i n : ℕ) (c : Choice) : Prop :=
  ∃ r, Found R J fired i c r ∧ StillHolds R J asker i n c r

/-- **The rule may rest** at the moment `n`. It has judged each choice, `c` at the moment `judged c`, and what it has
found then still keeps it from firing. -/
def MayRest (R : Asking Thing Choice) (J : Journal Thing) (asker : ℕ → Option Choice) (fired : ℕ → Choice → Prop)
    (judged : Choice → ℕ) (n : ℕ) : Prop :=
  ∀ c, judged c ≤ n ∧ KeptBack R J asker fired (judged c) n c

variable {R : Asking Thing Choice} {J : Journal Thing} {asker : ℕ → Option Choice} {fired : ℕ → Choice → Prop}
  {judged : Choice → ℕ} {i m n : ℕ} {c : Choice}

/-- **A rule that goes by its patterns keeps to that.** If nothing is left over of what fits a pattern, and `x` fits it,
then `x` is still missing, or still in the way. -/
theorem Journal.NothingLeft.still_holds {fits : Thing → Bool} (nothing : J.NothingLeft fits i n) {x : Thing}
    (fit : fits x = true) :
    StillHolds R J asker i n c (.missing x) ∧ StillHolds R J asker i n c (.in_the_way x) :=
  ⟨(nothing x fit).le, (nothing x fit).ge⟩

/-- **What was missing is still missing.** -/
theorem still_missing {x : Thing} (le : i ≤ n) (found : Found R J fired i c (.missing x))
    (still : StillHolds R J asker i n c (.missing x)) : Found R J fired n c (.missing x) := by
  have := J.balance_since le x
  simp only [Found, StillHolds] at found still ⊢
  omega

/-- **What was in the way is still in the way.** -/
theorem still_in_the_way {x : Thing} (le : i ≤ n) (found : Found R J fired i c (.in_the_way x))
    (still : StillHolds R J asker i n c (.in_the_way x)) : Found R J fired n c (.in_the_way x) := by
  have := J.balance_since le x
  simp only [Found, StillHolds] at found still ⊢
  exact ⟨found.1, by omega⟩

/-- **At rest no choice is new.** If one holds now, then it has held when it was judged. -/
theorem KeptBack.not_new (kept : KeptBack R J asker fired i n c) (le : i ≤ n) (now : J.holds n (R.needs c)) :
    J.holds i (R.needs c) := by
  obtain ⟨_ | _ | _ | _ | _, found, still⟩ := kept
  · exact absurd now (not_enabled_iff.mpr (.inl ⟨_, still_missing le found still⟩))
  · exact absurd now (not_enabled_iff.mpr (.inr ⟨_, still_in_the_way le found still⟩))
  · exact found.1
  · exact found.1.1
  · exact found.1

/-- If the choice holds now, only the rule's own questions have touched since what its question reads. -/
theorem KeptBack.only_own (kept : KeptBack R J asker fired i n c) (le : i ≤ n) (now : J.holds n (R.needs c)) :
    R.OnlyOwn J asker i n c := by
  obtain ⟨_ | _ | _ | _ | _, found, still⟩ := kept
  · exact absurd now (not_enabled_iff.mpr (.inl ⟨_, still_missing le found still⟩))
  · exact absurd now (not_enabled_iff.mpr (.inr ⟨_, still_in_the_way le found still⟩))
  · exact still
  · exact still.2
  · exact still.2

/-- **The rule would fail now for the same reason as then**, unless the choice has gone meanwhile
(`Controls.gone_since`), if none of the rule's own questions has changed since what its question reads. -/
theorem KeptBack.same_reason (kept : KeptBack R J asker fired i n c) (le : i ≤ n)
    (there : J.holds i (R.needs c) → J.holds n (R.needs c)) (apart : R.OnlyOthers J asker i n c) :
    ∃ r, r ≠ .refused ∧ Found R J fired i c r ∧ Found R J fired n c r := by
  have quiet (only : R.OnlyOwn J asker i n c) : ∀ k, i ≤ k → k < n → ¬ J.Touched (R.reads c) k :=
    fun k from_ before touched => only k from_ before touched (apart k from_ before touched)
  obtain ⟨x | x | _ | _ | _, found, still⟩ := kept
  · exact ⟨.missing x, nofun, found, still_missing le found still⟩
  · exact ⟨.in_the_way x, nofun, found, still_in_the_way le found still⟩
  · exact ⟨.said_no, nofun, found, there found.1, (untouched J (R.only c) (quiet still) le le_rfl).trans found.2⟩
  · have on : ∀ j, i ≤ j → j ≤ n → R.holds J j c := fun j from_ upTo =>
      ⟨still.1.goes_on found.1.1 from_ upTo, (untouched J (R.only c) (quiet still.2) from_ upTo).trans found.1.2⟩
    obtain ⟨m, before, did, held⟩ := found.2
    exact ⟨.has_fired, nofun, found, on n le le_rfl, m, before.trans le, did, fun ended =>
      (ended.split i).elim held fun ⟨j, after, upTo, ends⟩ => ends (on j after.le upTo)⟩
  · obtain ⟨⟨k, from_, before, _, touched⟩, only⟩ := still
    exact absurd touched (quiet only k from_ before)

/-- **If the rule looked again at once, it would find the same choices, and each of them would fail for the same
reason.** Since the choice was judged nothing is left over of what it uses or excludes, and none of the rule's own
questions has changed what its question reads. -/
theorem MayRest.looks_again (rest : MayRest R J asker fired judged n) (c : Choice)
    (nothing : ∀ x, Sees (R.needs c) x → J.comeSince (judged c) n x = J.goneSince (judged c) n x)
    (apart : R.OnlyOthers J asker (judged c) n c) : (J.holds n (R.needs c) ↔ J.holds (judged c) (R.needs c)) ∧
      ∃ r, r ≠ .refused ∧ Found R J fired (judged c) c r ∧ Found R J fired n c r :=
  have same := Journal.holds_iff_of_nothing_left (rest c).1 nothing
  ⟨same, (rest c).2.same_reason (rest c).1 same.mpr apart⟩

/-- **What can be left at rest, and nothing else.** The choice holds now, its question would say yes, and the rule
hasn't fired with it in this time. Then one of the rule's own questions has changed something that this question had
read before. -/
theorem KeptBack.only_answers (kept : KeptBack R J asker fired i n c) (le : i ≤ n) (now : R.holds J n c)
    (left : ¬ FiredInThisTime (R.holds J) fired n c) :
    ∃ k, i ≤ k ∧ k < n ∧ asker k ≠ none ∧ J.Touched (R.reads c) k := by
  by_contra none_
  obtain ⟨_ | _ | _ | _ | _, other, _, found⟩ := kept.same_reason le (fun _ => now.1)
    fun k from_ before touched => by_contra fun own => none_ ⟨k, from_, before, own, touched⟩
  · exact not_enabled_iff.mpr (.inl ⟨_, found⟩) now.1
  · exact not_enabled_iff.mpr (.inr ⟨_, found⟩) now.1
  · exact Bool.noConfusion (found.2.symm.trans now.2)
  · exact left found.2
  · exact other rfl

/-- **At rest nothing is left to do**, if since each choice was judged none of the rule's own questions has changed what
its question reads. So it is for a rule without questions, and for one whose questions only look. From then on only what
happens later matters (`Anew.since_done`). -/
theorem MayRest.done (rest : MayRest R J asker fired judged n) (apart : ∀ c, R.OnlyOthers J asker (judged c) n c) :
    Done (R.holds J) fired n :=
  fun c now => by_contra fun left =>
    let ⟨k, from_, before, own, touched⟩ := (rest c).2.only_answers (rest c).1 now left
    own (apart c k from_ before touched)

/-- A rule that takes something counts no firing. So at rest no choice of it holds with a yes. -/
theorem MayRest.nothing_holds (rest : MayRest R J asker (fun _ _ => False) judged n)
    (apart : ∀ c, R.OnlyOthers J asker (judged c) n c) (c : Choice) : ¬ R.holds J n c :=
  fun now => let ⟨_, _, did, _⟩ := rest.done apart c now; did

/-- **A rule that looks at a choice whenever nothing keeps it from firing fires as if it looked at each moment**, if
none of its own questions changes what one of them reads. -/
theorem rests_rightly {looks : ℕ → Choice → Prop}
    (rests : ∀ n c, ¬ looks n c → ∃ i < n, KeptBack R J asker (firings (R.holds J) looks) i n c)
    (apart : ∀ c k, J.Touched (R.reads c) k → asker k = none) (n : ℕ) (c : Choice) :
    firings (R.holds J) looks n c ↔ firings (R.holds J) (fun _ _ => True) n c := by
  refine woken_iff.mpr (fun n c begins => by_contra fun asleep => ?_) n c
  obtain ⟨i, before, kept⟩ := rests n c asleep
  by_cases had : FiredInThisTime (R.holds J) (firings (R.holds J) looks) n c
  · obtain ⟨m, upTo, did, still⟩ := had
    have : m ≠ n := fun same => asleep (same ▸ did.1)
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    have not_ := begins.2 l rfl
    exact still ⟨l, lt_of_le_of_ne (by omega) fun same => not_ (same ▸ did.2.1), by omega, not_⟩
  · obtain ⟨k, _, _, own, touched⟩ := kept.only_answers before.le begins.1 had
    exact own (apart c k touched)

/-- **The last round.** Since the rule judged a choice nothing is left over of what this uses or excludes, and nobody
else has touched what its question reads. Then the rule may rest exactly if something still keeps it from firing with
each choice that has held with a yes: it has fired with it, and it hasn't ended since, or it was refused. -/
theorem last_round (all : ∀ c, judged c ≤ n)
    (nothing : ∀ c x, Sees (R.needs c) x → J.comeSince (judged c) n x = J.goneSince (judged c) n x)
    (only_own : ∀ c, R.OnlyOwn J asker (judged c) n c) : MayRest R J asker fired judged n ↔
      ∀ c, R.holds J (judged c) c → KeptBack R J asker fired (judged c) n c := by
  refine ⟨fun rest c _ => (rest c).2, fun yes c => ⟨all c, ?_⟩⟩
  by_cases here : J.holds (judged c) (R.needs c)
  · cases answer : R.yes c (J.store (judged c)) with
    | false => exact ⟨.said_no, ⟨here, answer⟩, only_own c⟩
    | true => exact yes c ⟨here, answer⟩
  · rcases not_enabled_iff.mp here with ⟨x, few⟩ | ⟨x, many⟩
    · exact ⟨.missing x, few, (nothing c x (.inl (Multiset.count_pos.mp (by omega)))).le⟩
    · exact ⟨.in_the_way x, many, (nothing c x (.inr many.1)).ge⟩

/-- **So rest is reached.** Since the rule judged a choice nothing is left over of what this uses or excludes, and
nobody else has touched what its question reads. With each choice that has held with a yes the rule has fired, and no
step since has ended it. Then the rule may rest. A rule that takes something counts no firing, so for this one no choice
has held with a yes. -/
theorem rest_is_reached (all : ∀ c, judged c ≤ n)
    (nothing : ∀ c x, Sees (R.needs c) x → J.comeSince (judged c) n x = J.goneSince (judged c) n x)
    (only_own : ∀ c, R.OnlyOwn J asker (judged c) n c)
    (has_fired : ∀ c, R.holds J (judged c) c → FiredInThisTime (R.holds J) fired (judged c) c)
    (not_ended : ∀ c, R.holds J (judged c) c → J.NoEnd (R.needs c) (judged c) n) :
    MayRest R J asker fired judged n :=
  (last_round all nothing only_own).mpr fun c yes =>
    ⟨.has_fired, ⟨yes, has_fired c yes⟩, not_ended c yes, only_own c⟩

/-- What kept the rule from firing still does, as long as nothing comes or goes that the choice uses or excludes, and
nobody else touches what its question reads. -/
theorem KeptBack.later (kept : KeptBack R J asker fired i m c) (from_ : i ≤ m) (le : m ≤ n)
    (quiet : ∀ k, m ≤ k → k < n → ∀ x ∈ (J.step k).take + (J.step k).make, ¬ Sees (R.needs c) x)
    (only_own : R.OnlyOwn J asker m n c) : KeptBack R J asker fired i n c := by
  have come {x : Thing} (sees : Sees (R.needs c) x) : J.comeSince i n x = J.comeSince i m x := by
    have none_ : J.comeSince m n x = 0 := sum_count_eq_zero fun k after before made =>
      quiet k after before x (Multiset.mem_add.mpr (.inr made)) sees
    have := Finset.sum_Ico_consecutive (fun k => (J.step k).make.count x) from_ le
    simp only [Journal.comeSince] at none_ ⊢
    omega
  have gone {x : Thing} (sees : Sees (R.needs c) x) : J.goneSince i n x = J.goneSince i m x := by
    have none_ : J.goneSince m n x = 0 := sum_count_eq_zero fun k after before taken =>
      quiet k after before x (Multiset.mem_add.mpr (.inl taken)) sees
    have := Finset.sum_Ico_consecutive (fun k => (J.step k).take.count x) from_ le
    simp only [Journal.goneSince] at none_ ⊢
    omega
  have both (first : R.OnlyOwn J asker i m c) : R.OnlyOwn J asker i n c := fun k after before =>
    (Nat.lt_or_ge k m).elim (first k after) fun late => only_own k late before
  obtain ⟨r, found, still⟩ := kept
  refine ⟨r, found, ?_⟩
  cases r with
  | missing x =>
    have sees : Sees (R.needs c) x := .inl (Multiset.count_pos.mp (Nat.zero_lt_of_lt found))
    exact (come sees).trans_le (still.trans (gone sees).ge)
  | in_the_way x => exact (gone (.inr found.1)).trans_le (still.trans (come (.inr found.1)).ge)
  | said_no => exact both still
  | has_fired =>
    refine ⟨fun k after before => (Nat.lt_or_ge k m).elim (still.1 k after) fun late => ⟨fun x taken need => ?_,
      fun x made => Bool.eq_false_iff.mpr fun closed => ?_⟩, both still.2⟩
    · exact quiet k late before x (Multiset.mem_add.mpr (.inl taken)) (.inl need)
    · exact quiet k late before x (Multiset.mem_add.mpr (.inr made)) (.inr closed)
  | refused =>
    obtain ⟨⟨k, after, before, own⟩, first⟩ := still
    exact ⟨⟨k, after, by omega, own⟩, both first⟩

/-- **So the rule may go on resting** until something comes or goes that a choice uses or excludes, or somebody else
touches what a question reads. -/
theorem MayRest.later (rest : MayRest R J asker fired judged m) (le : m ≤ n)
    (quiet : ∀ c k, m ≤ k → k < n → ∀ x ∈ (J.step k).take + (J.step k).make, ¬ Sees (R.needs c) x)
    (only_own : ∀ c, R.OnlyOwn J asker m n c) : MayRest R J asker fired judged n :=
  fun c => ⟨(rest c).1.trans le, (rest c).2.later (rest c).1 le (quiet c) (only_own c)⟩

end Rounds

/-! ## What happens otherwise -/

namespace Controls

/-- It takes an `x`. -/
def takes (x : ℕ) : Rule ℕ := ⟨{x}, 0, 0, fun _ => false⟩

/-- It reads an `x`. -/
def reads (x : ℕ) : Rule ℕ := ⟨0, {x}, 0, fun _ => false⟩

/-- A rule that takes something counts no firing. -/
def noFiring {Choice : Type u} (_ : ℕ) (_ : Choice) : Prop := False

/-- A question that reads nothing is touched by nobody. So a choice that holds with a yes, and with which the rule
hasn't fired in this time, isn't kept back. -/
theorem not_kept {Choice : Type u} {R : Asking ℕ Choice} {J : Journal ℕ} {asker : ℕ → Option Choice}
    {fired : ℕ → Choice → Prop} {i n : ℕ} {c : Choice} (nothing : ∀ x, R.reads c x = false) (le : i ≤ n)
    (now : R.holds J n c) (left : ¬ FiredInThisTime (R.holds J) fired n c) : ¬ KeptBack R J asker fired i n c :=
  fun kept =>
    let ⟨_, _, _, _, touched⟩ := kept.only_answers le now left
    touched (by simp [nothing])

/-! ### What its own questions do -/

/-- A `0` stays there. Beside it is the number of the next ticket, and at each moment somebody draws it. -/
def tickets : Journal ℕ where
  store n := {0, n + 1}
  step n := ⟨{n + 1}, 0, {n + 2}, fun _ => false⟩
  finds n := Multiset.singleton_le.mpr (by simp)
  next n := by
    change 0 ::ₘ {n + 2} + {n + 1} = 0 ::ₘ {n + 1} + {n + 2}
    rw [Multiset.cons_add, Multiset.cons_add, add_comm {n + 2}]

/-- A rule that takes the `0` if its question says yes. The question draws a ticket, and says no. -/
def draws : Asking ℕ Unit := ⟨fun _ => takes 0, fun _ _ => false, fun _ x => decide (x ≠ 0), fun _ _ _ _ => rfl⟩

theorem tickets_hold (n : ℕ) : tickets.holds n (takes 0) :=
  ⟨Multiset.singleton_le.mpr (Multiset.mem_cons_self 0 {n + 1}), fun _ _ => rfl⟩

theorem tickets_touched (n : ℕ) : tickets.Touched (draws.reads ()) n := fun same => by
  have : n + 1 ∈ (tickets.step n).make.filter (draws.reads () · = true) :=
    same ▸ Multiset.mem_filter.mpr ⟨Multiset.mem_singleton_self _, by simp [draws]⟩
  have := Multiset.mem_singleton.mp (Multiset.mem_filter.mp this).1
  omega

/-- **If all that its own questions do were news, a rule that draws a ticket would never rest**, though nobody else does
anything. Whenever it asks, what the question has read is changed afterwards. As it is, it may rest after each round. -/
theorem ticket (n : ℕ) : MayRest draws tickets (fun _ => some ()) noFiring (fun _ => n) (n + 1) ∧
    ¬ MayRest draws tickets (fun _ => none) noFiring (fun _ => n) (n + 1) :=
  ⟨fun _ => ⟨Nat.le_succ n, .said_no, ⟨tickets_hold n, rfl⟩, fun _ _ _ _ => nofun⟩, fun rest =>
    (rest ()).2.only_own (Nat.le_succ n) (tickets_hold (n + 1)) n le_rfl (Nat.lt_succ_self n) (tickets_touched n) rfl⟩

/-- **Two rules that draw from one counter look again and again.** They take turns, the first at even moments and the
second at odd ones. What the first one's question does is news for the second, and the other way round. So each of them
may rest after its own question, but not any longer when the other one has drawn. -/
theorem two_draw (t : ℕ) :
    let first (k : ℕ) := if k % 2 = 0 then some () else none
    let second (k : ℕ) := if k % 2 = 0 then none else some ()
    (MayRest draws tickets first noFiring (fun _ => 2 * t) (2 * t + 1) ∧
      ¬ MayRest draws tickets first noFiring (fun _ => 2 * t) (2 * t + 2)) ∧
    MayRest draws tickets second noFiring (fun _ => 2 * t + 1) (2 * t + 2) ∧
      ¬ MayRest draws tickets second noFiring (fun _ => 2 * t + 1) (2 * t + 3) := by
  intro first second
  have rests {asker : ℕ → Option Unit} {n : ℕ} (own : asker n ≠ none) :
      MayRest draws tickets asker noFiring (fun _ => n) (n + 1) := fun _ =>
    ⟨Nat.le_succ n, .said_no, ⟨tickets_hold n, rfl⟩, fun k from_ before _ => by
      obtain rfl : k = n := Nat.le_antisymm (Nat.le_of_lt_succ before) from_
      exact own⟩
  have woken {asker : ℕ → Option Unit} {n : ℕ} (other : asker (n + 1) = none) :
      ¬ MayRest draws tickets asker noFiring (fun _ => n) (n + 2) := fun rest =>
    (rest ()).2.only_own (Nat.le_add_right n 2) (tickets_hold (n + 2)) (n + 1) (Nat.le_succ n) (Nat.lt_succ_self _)
      (tickets_touched (n + 1)) other
  exact ⟨⟨rests (by simp [first]), woken (by simp [first, Nat.add_mod])⟩,
    rests (by simp [second, Nat.add_mod]), woken (by simp [second, Nat.add_mod])⟩

/-- There is a `1`. In the first step it is replaced by a `2`. -/
def replacing : Journal ℕ := (still {2}).cons (M := {1}) (ρ := ⟨{1}, 0, {2}, fun _ => false⟩) le_rfl (add_comm _ _)

/-- A rule that takes any number for which its question says yes. This one says yes only for `2`. -/
def jobs : Asking ℕ ℕ := ⟨takes, fun c _ => decide (c = 2), fun _ _ => false, fun _ _ _ _ => rfl⟩

/-- **If nothing that its own questions do were news, a rule would rest although a choice holds.** When it goes through
its choices only the `1` is there, and with that it could rest. Then the question of `1` replaces it by the `2`, and
says no. Now `2` holds with a yes, and nobody else has done anything. The rule may not rest because of `2`, and because
of no other choice. -/
theorem replaced_job : MayRest jobs replacing (fun _ => some 1) noFiring (fun _ => 0) 0 ∧ jobs.holds replacing 1 2 ∧
    ∀ c, KeptBack jobs replacing (fun _ => some 1) noFiring 0 1 c ↔ c ≠ 2 := by
  have now : jobs.holds replacing 1 2 := ⟨⟨le_rfl, fun _ _ => rfl⟩, rfl⟩
  have one : Found jobs replacing noFiring 0 1 .said_no := ⟨⟨le_rfl, fun _ _ => rfl⟩, rfl⟩
  have others {c : ℕ} (other : c ≠ 1) : Found jobs replacing noFiring 0 c (.missing c) := by
    change ({1} : Multiset ℕ).count c < ({c} : Multiset ℕ).count c
    rw [Multiset.count_eq_zero_of_notMem fun member => other (Multiset.mem_singleton.mp member),
      Multiset.count_singleton_self]
    exact Nat.zero_lt_one
  refine ⟨fun c => ⟨le_rfl, ?_⟩, now, fun c => ⟨fun kept same => ?_, fun new => ?_⟩⟩
  · by_cases first : c = 1
    · exact ⟨.said_no, first ▸ one, fun _ _ _ _ => nofun⟩
    · exact ⟨.missing c, others first, le_rfl⟩
  · subst same
    exact not_kept (fun _ => rfl) (Nat.zero_le _) now (fun ⟨_, _, did, _⟩ => did) kept
  · by_cases first : c = 1
    · exact ⟨.said_no, first ▸ one, fun _ _ _ _ => nofun⟩
    · refine ⟨.missing c, others first, (sum_count_eq_zero fun k _ before made => ?_).trans_le (Nat.zero_le _)⟩
      obtain rfl : k = 0 := by omega
      exact new (Multiset.mem_singleton.mp made)

/-- A rule that reads the `0` while no `1` is there. Its question says yes and reads nothing. -/
def watching : Asking ℕ Unit := ⟨fun _ => watch, fun _ _ => true, fun _ _ => false, fun _ _ _ _ => rfl⟩

/-- **What was in the way can have gone.** There is a `1`, and then the rule's own question takes it away. -/
theorem out_of_the_way : ¬ (departure {0} 1).holds 0 watch ∧ watching.holds (departure {0} 1) 1 () ∧
    ¬ KeptBack watching (departure {0} 1) (fun _ => some ()) noFiring 0 1 () :=
  have now : watching.holds (departure {0} 1) 1 () := ⟨(by decide : watch.Enabled {0}), rfl⟩
  ⟨(by decide : ¬ watch.Enabled {1, 0}), now, not_kept (fun _ => rfl) (Nat.zero_le _) now fun ⟨_, _, did, _⟩ => did⟩

/-- A `1` and a `2` stay there, and at each moment somebody logs a `3`. -/
def log : Journal ℕ where
  store n := Multiset.replicate n 3 + {1, 2}
  step _ := ⟨0, 0, {3}, fun _ => false⟩
  finds _ := Multiset.zero_le _
  next n := by
    rw [add_zero, Multiset.replicate_succ, Multiset.cons_add, add_comm _ {3}, Multiset.singleton_add]

/-- The rule takes the `1`, or it takes the `2`. -/
def either (first : Bool) : Rule ℕ := takes (cond first 1 2)

theorem log_holds (n : ℕ) (first : Bool) : log.holds n (either first) :=
  ⟨Multiset.singleton_le.mpr (Multiset.mem_add.mpr (.inr (by cases first <;> decide))), fun _ _ => rfl⟩

/-- Whether something is a `3`. -/
def isThree (x : ℕ) : Bool := decide (x = 3)

theorem log_touched (n : ℕ) : log.Touched isThree n :=
  (by decide : (0 : Multiset ℕ).filter (isThree · = true) ≠ ({3} : Multiset ℕ).filter (isThree · = true))

/-- The question of `1` asks whether there is a `3`. That of `2` says no. -/
def asksForThree : Asking ℕ Bool where
  needs := either
  yes first M := first && decide (3 ∈ M)
  reads _ := isThree
  only first M M' same := by
    have : 3 ∈ M ↔ 3 ∈ M' := by
      have fits : isThree 3 = true := rfl
      have := Multiset.ext.mp same 3
      rw [Multiset.count_filter_of_pos (p := (isThree · = true)) fits,
        Multiset.count_filter_of_pos (p := (isThree · = true)) fits] at this
      rw [← Multiset.count_pos, ← Multiset.count_pos, this]
    simp only [this]

/-- **The first limit.** The question of `1` asks whether there is a `3`, and says no. Then the question of `2` logs
one, and says no as well. The rule may rest, and now `1` holds with a yes. If somebody else had logged the `3`, it would
be news. -/
theorem asked_too_early : MayRest asksForThree log (fun _ => some false) noFiring (fun _ => 0) 1 ∧
    asksForThree.holds log 1 true ∧ ¬ KeptBack asksForThree log (fun _ => none) noFiring 0 1 true :=
  ⟨fun first => ⟨Nat.zero_le _, .said_no, ⟨log_holds 0 first, by cases first <;> decide⟩, fun _ _ _ _ => nofun⟩,
    ⟨log_holds 1 true, by decide⟩, fun kept =>
      kept.only_own (Nat.zero_le _) (log_holds 1 true) 0 le_rfl Nat.zero_lt_one (log_touched 0) rfl⟩

/-- **So a rule that rests by this law can miss a firing.** It looks at all moments but `1`, and there each choice is
kept back. But just then `1` begins to hold with a yes. -/
theorem overslept :
    let looks (n : ℕ) (_ : Bool) : Prop := n ≠ 1
    (∀ n c, ¬ looks n c → ∃ i < n, KeptBack asksForThree log (fun _ => some false)
      (firings (asksForThree.holds log) looks) i n c) ∧
    ¬ firings (asksForThree.holds log) looks 1 true ∧
      firings (asksForThree.holds log) (fun _ _ => True) 1 true := by
  intro looks
  refine ⟨fun n c asleep => ?_, fun fires => fires.1 rfl,
    firings_always.mpr ⟨asked_too_early.2.1, fun m next held => ?_⟩⟩
  · obtain rfl : n = 1 := not_not.mp asleep
    exact ⟨0, Nat.zero_lt_one, .said_no, ⟨log_holds 0 c, by cases c <;> decide⟩, fun _ _ _ _ => nofun⟩
  · obtain rfl : m = 0 := by omega
    exact absurd held.2 (by decide)

/-- Its questions read the log, and always give the same answer. -/
def always (answer : Bool) : Asking ℕ Bool := ⟨either, fun _ _ => answer, fun _ => isThree, fun _ _ _ _ => rfl⟩

/-- **What it would cost to do without this limit.** The question of `1` counts what is logged, the question of `2` logs
something, and both say no. If that were news, the rule would never rest. As it is, it may rest after each round. -/
theorem counts_the_log (n : ℕ) : MayRest (always false) log (fun _ => some false) noFiring (fun _ => n) (n + 1) ∧
    ¬ MayRest (always false) log (fun _ => none) noFiring (fun _ => n) (n + 1) :=
  ⟨fun first => ⟨Nat.le_succ n, .said_no, ⟨log_holds n first, rfl⟩, fun _ _ _ _ => nofun⟩, fun rest =>
    (rest true).2.only_own (Nat.le_succ n) (log_holds (n + 1) true) n le_rfl (Nat.lt_succ_self n) (log_touched n) rfl⟩

/-- **The second limit.** The question of `1` reads the log, logs something itself, and says yes. So the firing is
refused each time, and the rule rests though `1` holds with a yes. If the question of `2` has logged it, that is no
reason to rest, and the rule has to try `1` once more. -/
theorem spoilt_each_time (n : ℕ) : (always true).holds log (n + 1) true ∧
    KeptBack (always true) log (fun _ => some true) noFiring n (n + 1) true ∧
    ¬ KeptBack (always true) log (fun _ => some false) noFiring n (n + 1) true := by
  refine ⟨⟨log_holds (n + 1) true, rfl⟩, ⟨.refused, ⟨log_holds n true, rfl⟩,
    ⟨n, le_rfl, Nat.lt_succ_self n, rfl, log_touched n⟩, fun _ _ _ _ => nofun⟩, ?_⟩
  rintro ⟨x | x | _ | _ | _, found, still⟩
  · exact not_enabled_iff.mpr (.inl ⟨x, still_missing (Nat.le_succ n) found still⟩) (log_holds (n + 1) true)
  · exact not_enabled_iff.mpr (.inr ⟨x, still_in_the_way (Nat.le_succ n) found still⟩) (log_holds (n + 1) true)
  · exact Bool.noConfusion found.2
  · obtain ⟨_, _, did, _⟩ := found.2
    exact did
  · obtain ⟨⟨_, _, _, own, _⟩, _⟩ := still
    exact absurd (Option.some.inj own) (by decide)

/-- At each moment there is one number more. -/
def growing : Journal ℕ where
  store n := Multiset.range (n + 1)
  step n := ⟨0, 0, {n + 1}, fun _ => false⟩
  finds _ := Multiset.zero_le _
  next n := by rw [add_zero, Multiset.range_succ (n + 1), add_comm _ {n + 1}, Multiset.singleton_add]

/-- **A question that at each look adds one more thing that a choice can use never lets the rule rest**, whatever it
says and whoever has asked. The last thing is new each time. -/
theorem one_more_each_time {R : Asking ℕ ℕ} (needs : R.needs = takes) (asker : ℕ → Option ℕ) (fired : ℕ → ℕ → Prop)
    (n : ℕ) : ¬ MayRest R growing asker fired (fun _ => n) (n + 1) := fun rest => by
  have now : growing.holds (n + 1) (R.needs (n + 1)) := by
    rw [needs]
    exact ⟨Multiset.singleton_le.mpr (Multiset.mem_range.mpr (by omega)), fun _ _ => rfl⟩
  have before := (rest (n + 1)).2.not_new (Nat.le_succ n) now
  rw [needs] at before
  exact absurd (Multiset.mem_range.mp (Multiset.singleton_le.mp before.1)) (lt_irrefl _)

/-! ### Since when -/

/-- `1`, `2` and `3` are there. The first step takes the `2` away, and the second one puts it back. -/
def awayForAWhile : Journal ℕ :=
  ((still {2, 1, 3}).cons (M := {1, 3}) (ρ := ⟨0, 0, {2}, fun _ => false⟩) (Multiset.zero_le _) (by decide)).cons
    (M := {2, 1, 3}) (ρ := ⟨{2}, 0, 0, fun _ => false⟩) (by decide) (by decide)

/-- **Each choice has its own moment.** The question of `1` takes the `2` away, then the rule judges `2` and doesn't
find it, and then the question of `3` puts it back. Since the beginning of the round nothing is left over. Since the
moment at which `2` was judged a `2` is, and it holds with a yes. -/
theorem passed_over : awayForAWhile.NothingLeft (fun _ => true) 0 2 ∧ ¬ awayForAWhile.NothingLeft (fun _ => true) 1 2 ∧
    jobs.holds awayForAWhile 2 2 ∧
    ¬ KeptBack jobs awayForAWhile (fun k => some (if k = 0 then 1 else 3)) noFiring 1 2 2 := by
  have now : jobs.holds awayForAWhile 2 2 := ⟨(by decide : (takes 2).Enabled {2, 1, 3}), rfl⟩
  refine ⟨(Journal.nothing_left_iff (Nat.zero_le _)).mpr rfl, fun nothing => ?_, now,
    not_kept (fun _ => rfl) (Nat.le_succ 1) now fun ⟨_, _, did, _⟩ => did⟩
  have same := (Journal.nothing_left_iff (Nat.le_succ 1)).mp nothing
  exact absurd same (by decide : ({2, 1, 3} : Multiset ℕ).filter (fun _ => true = true) ≠
    ({1, 3} : Multiset ℕ).filter fun _ => true = true)

/-- There is a `1`. It is taken away and put back, again and again. -/
def status : Journal ℕ where
  store n := if n % 2 = 0 then {1} else 0
  step n := if n % 2 = 0 then ⟨{1}, 0, 0, fun _ => false⟩ else ⟨0, 0, {1}, fun _ => false⟩
  finds n := by split_ifs <;> simp
  next n := by
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · simp [even, Nat.add_mod]
    · simp [odd, Nat.add_mod]

theorem status_even {n : ℕ} (even : n % 2 = 0) : status.store n = {1} := by simp [status, even]

theorem status_odd {n : ℕ} (odd : n % 2 ≠ 0) : status.store n = 0 := by simp [status, odd]

theorem status_holds {n : ℕ} (even : n % 2 = 0) : status.holds n (reads 1) := by
  change (reads 1).Enabled (status.store n)
  rw [status_even even]
  decide

theorem status_same (t : ℕ) : status.NothingLeft (fun _ => true) (2 * t) (2 * t + 2) :=
  (Journal.nothing_left_iff (Nat.le_add_right _ 2)).mpr (by rw [status_even (by omega), status_even (by omega)])

/-- A rule that reads the `1`. Its question reads nothing. -/
def readsStatus (answer : Bool) : Asking ℕ Unit :=
  ⟨fun _ => reads 1, fun _ _ => answer, fun _ _ => false, fun _ _ _ _ => rfl⟩

/-- **A choice that has gone fails for another reason than before.** The `1` is there, and its question says no. Then
somebody takes it. The rule may rest, but if it looked again, it wouldn't find the same. -/
theorem gone_since : MayRest (readsStatus false) (departure {0} 1) (fun _ => none) noFiring (fun _ => 0) 1 ∧
    ¬ ∃ r, Found (readsStatus false) (departure {0} 1) noFiring 0 () r ∧
      Found (readsStatus false) (departure {0} 1) noFiring 1 () r := by
  have here : (departure {0} 1).holds 0 (reads 1) := (by decide : (reads 1).Enabled {1, 0})
  refine ⟨fun _ => ⟨Nat.zero_le _, .said_no, ⟨here, rfl⟩, fun _ _ _ touched => absurd ?_ touched⟩, ?_⟩
  · simp [readsStatus]
  · rintro ⟨x | x | _ | _ | _, before, now⟩
    · exact not_enabled_iff.mpr (.inl ⟨x, before⟩) here
    · exact not_enabled_iff.mpr (.inr ⟨x, before⟩) here
    · exact absurd now.1 (by decide : ¬ (reads 1).Enabled {0})
    · exact Bool.noConfusion before.1.2
    · exact Bool.noConfusion before.2

/-- **What counts is what is left over.** Each time that it is asked, the question takes the `1` away, writes it again,
and says no. The rule may rest after each round. If each thing that comes or goes were news, it would never rest. And it
wouldn't if what the question sees in between counted as a look of the rule, for since then something is left over. -/
theorem upsert (t : ℕ) :
    MayRest (readsStatus false) status (fun _ => some ()) noFiring (fun _ => 2 * t) (2 * t + 2) ∧
      1 ∈ (status.step (2 * t)).take ∧ ¬ status.NothingLeft (fun _ => true) (2 * t + 1) (2 * t + 2) := by
  refine ⟨fun _ => ⟨Nat.le_add_right _ 2, .said_no, ⟨status_holds (n := 2 * t) (by omega), rfl⟩, fun _ _ _ _ => nofun⟩,
    by simp [status], fun nothing => ?_⟩
  have same := (Journal.nothing_left_iff (Nat.le_add_right (2 * t + 1) 1)).mp nothing
  rw [status_odd (n := 2 * t + 1) (by omega), status_even (n := 2 * t + 2) (by omega)] at same
  exact absurd same (by decide)

/-! ### Choices with which the rule has fired -/

/-- **An equal thing put back is another one.** The rule has fired with the `1`. Then its question takes it away, and
puts an equal one there. Nothing is left over, but the choice has ended, and holds anew. If the question does so at each
look, the rule never rests, and fires each time. -/
theorem renewed_each_time (t : ℕ) : status.NothingLeft (fun _ => true) (2 * t) (2 * t + 2) ∧
    (readsStatus true).holds status (2 * t + 2) () ∧
    ¬ KeptBack (readsStatus true) status (fun _ => some ()) (fun n _ => n = 2 * t) (2 * t) (2 * t + 2) () := by
  have now : (readsStatus true).holds status (2 * t + 2) () := ⟨status_holds (by omega), rfl⟩
  refine ⟨status_same t, now, not_kept (fun _ => rfl) (Nat.le_add_right _ 2) now ?_⟩
  rintro ⟨m, _, rfl, still⟩
  refine still ⟨2 * t + 1, by omega, by omega, fun here => ?_⟩
  have there : {1} ≤ status.store (2 * t + 1) := here.1.1
  rw [status_odd (by omega)] at there
  exact absurd there (by decide)

/-- **What comes and goes again can have ended a choice.** The rule has fired with the `0`, while no `1` was there. Then
a `1` comes, and goes again. Nothing has gone that the choice uses, and nothing is left over. But it has ended, and
holds anew. -/
theorem stopped_for_a_while : (visit {0} 1).NothingLeft (fun _ => true) 0 2 ∧
    (∀ k < 2, ∀ x ∈ ((visit {0} 1).step k).take, x ∉ watch.redex) ∧ watching.holds (visit {0} 1) 2 () ∧
    ¬ KeptBack watching (visit {0} 1) (fun _ => some ()) (fun n _ => n = 0) 0 2 () := by
  have now : watching.holds (visit {0} 1) 2 () := ⟨(by decide : watch.Enabled {0}), rfl⟩
  refine ⟨(Journal.nothing_left_iff (Nat.zero_le _)).mpr rfl, fun k before x taken need => ?_, now,
    not_kept (fun _ => rfl) (Nat.zero_le _) now ?_⟩
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact absurd taken (Multiset.notMem_zero _)
    · obtain rfl := Multiset.mem_singleton.mp taken
      exact absurd need (by decide)
  · rintro ⟨m, _, rfl, still⟩
    exact still ⟨1, by omega, by omega, fun here => absurd here.1 (by decide : ¬ watch.Enabled {1, 0})⟩

/-- Whether something is a `1`. -/
def isOne (x : ℕ) : Bool := decide (x = 1)

/-- It reads the `0`, and its question says no while a `1` is there. -/
def asksForNoOne : Asking ℕ Unit where
  needs _ := reads 0
  yes _ M := decide (M.count 1 = 0)
  reads _ := isOne
  only _ M M' same := by
    have fits : isOne 1 = true := rfl
    have := Multiset.ext.mp same 1
    rw [Multiset.count_filter_of_pos (p := (isOne · = true)) fits,
      Multiset.count_filter_of_pos (p := (isOne · = true)) fits] at this
    simp only [this]

/-- **The question of a choice with which the rule has fired has to be asked again if others touch what it reads.**
After the firing a `1` comes, and goes again. No step ends the choice itself, but in between its question would have
said no. So the choice has ended, and holds anew. If a question of the rule has done that, the rule may rest and doesn't
notice it. That is a limit, too. -/
theorem asked_again : asksForNoOne.holds (visit {0} 1) 2 () ∧
    ¬ FiredInThisTime (asksForNoOne.holds (visit {0} 1)) (fun n _ => n = 0) 2 () ∧
    ¬ KeptBack asksForNoOne (visit {0} 1) (fun _ => none) (fun n _ => n = 0) 0 2 () ∧
    KeptBack asksForNoOne (visit {0} 1) (fun _ => some ()) (fun n _ => n = 0) 0 2 () := by
  have now : asksForNoOne.holds (visit {0} 1) 2 () :=
    ⟨(by decide : (reads 0).Enabled {0}), (by decide : decide (({0} : Multiset ℕ).count 1 = 0) = true)⟩
  have first : asksForNoOne.holds (visit {0} 1) 0 () :=
    ⟨(by decide : (reads 0).Enabled {0}), (by decide : decide (({0} : Multiset ℕ).count 1 = 0) = true)⟩
  refine ⟨now, ?_, fun kept => ?_, .has_fired, ⟨first, 0, le_rfl, rfl, fun ⟨j, after, upTo, _⟩ => ?_⟩,
    fun k _ before => ⟨fun x taken need => ?_, fun _ _ => rfl⟩, fun _ _ _ _ => nofun⟩
  · rintro ⟨m, _, rfl, still⟩
    exact still ⟨1, by omega, by omega, fun here =>
      absurd here.2 (by decide : decide (({1, 0} : Multiset ℕ).count 1 = 0) ≠ true)⟩
  · exact kept.only_own (Nat.zero_le _) now.1 0 le_rfl (by omega)
      (by decide : (0 : Multiset ℕ).filter (isOne · = true) ≠ ({1} : Multiset ℕ).filter (isOne · = true)) rfl
  · exact absurd after (not_lt.mpr upTo)
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact absurd taken (Multiset.notMem_zero _)
    · obtain rfl := Multiset.mem_singleton.mp taken
      exact absurd need (by decide)

/-- **A rule that takes something counts no firing.** Two `0`s are there, and it takes one of them. At its next look the
same choice holds with the other one, and it hasn't ended in between. If its firing were a reason, it could rest now. -/
theorem one_more :
    let R : Asking ℕ Unit := ⟨fun _ => takes 0, fun _ _ => true, fun _ _ => false, fun _ _ _ _ => rfl⟩
    R.holds (departure {0} 0) 1 () ∧
      MayRest R (departure {0} 0) (fun _ => none) (fun n _ => n = 0) (fun _ => 1) 1 ∧
      ¬ MayRest R (departure {0} 0) (fun _ => none) noFiring (fun _ => 1) 1 := by
  intro R
  have now : R.holds (departure {0} 0) 1 () := ⟨(by decide : (takes 0).Enabled {0}), rfl⟩
  refine ⟨now, fun _ => ⟨le_rfl, .has_fired, ⟨now, 0, Nat.zero_le _, rfl, ?_⟩, fun k from_ before => ?_,
    fun k from_ before => ?_⟩, fun rest => not_kept (fun _ => rfl) le_rfl now (fun ⟨_, _, did, _⟩ => did) (rest ()).2⟩
  · rintro ⟨j, after, upTo, ends⟩
    exact ends ((Nat.le_antisymm upTo after : j = 1) ▸ now)
  · exact absurd before (not_lt.mpr from_)
  · exact absurd before (not_lt.mpr from_)

end Controls

#print axioms woken_iff
#print axioms Journal.nothing_left_iff
#print axioms Journal.asks_in_a_row
#print axioms Journal.NothingLeft.still_holds
#print axioms KeptBack.not_new
#print axioms MayRest.looks_again
#print axioms KeptBack.only_answers
#print axioms MayRest.done
#print axioms rests_rightly
#print axioms last_round
#print axioms rest_is_reached
#print axioms MayRest.later
#print axioms Controls.not_kept
#print axioms Controls.tickets_hold
#print axioms Controls.tickets_touched
#print axioms Controls.ticket
#print axioms Controls.two_draw
#print axioms Controls.replaced_job
#print axioms Controls.out_of_the_way
#print axioms Controls.log_holds
#print axioms Controls.log_touched
#print axioms Controls.asked_too_early
#print axioms Controls.overslept
#print axioms Controls.counts_the_log
#print axioms Controls.spoilt_each_time
#print axioms Controls.one_more_each_time
#print axioms Controls.passed_over
#print axioms Controls.status_even
#print axioms Controls.status_odd
#print axioms Controls.status_holds
#print axioms Controls.status_same
#print axioms Controls.gone_since
#print axioms Controls.upsert
#print axioms Controls.renewed_each_time
#print axioms Controls.stopped_for_a_while
#print axioms Controls.asked_again
#print axioms Controls.one_more

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
