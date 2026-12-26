module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence

/-!
# What ends a choice

A `Journal` has what a store holds at each moment, and the step that is made then. A choice uses some things, which it
takes or reads, and beside them nothing may be there that it excludes (`Rule.redex`, `Rule.closed`). An exclusion has
this form, for nothing may be there that fits, and a collection has it too, for beside the things that it has found
nothing more may be there that fits (`collection`, `collection_iff`).

The laws of `Journal.Fresh` are about journals in which each thing is another one, so what has gone never comes again.
How equal things become so is in `EqualThings`.

| law | theorem | conditions |
|---|---|---|
| a step ends a choice exactly if it takes something that the choice uses, or makes something that it excludes | `Journal.Fresh.ends_iff` | the choice holds |
| so the journal tells whether it has ended, whoever looked | `Journal.Fresh.ended_since_iff` | it held at first |
| if it holds again, it has ended exactly if something came that has to be absent, and that is gone now | `Journal.ended_iff_came`, `Journal.ended_iff_went` | it held at first, and holds now, and no step in between makes anew what it uses |
| the step of its own firing counts too | `Journal.own_step_ends` | |
| a rule that excludes nothing fires once with each choice, and a history from which nothing is removed is enough | `Journal.Fresh.reads_once` | |
| a rule that takes something needs no memory | `Journal.Fresh.takes_keeps_nothing` | each firing does take something, in the step that is made then |
| the rule fires with what a step since its last look has brought about: one that made something that the choice uses, or took something that it excludes | `Journal.Fresh.new_iff`, `Journal.Fresh.fires_with_news` | it judges all its choices at one moment, at each look |

**No less will do, and no more.** For a memory of firings somebody has to notice of each thing that is excluded that it
comes, or that it goes, and he mustn't take anything else for an end (`notices_ended_iff`). What the store holds at two
looks doesn't tell it (`looks_are_not_enough`). For the news since the last look he has to notice the coming of what is
used and the going of what is excluded (`notices_new_iff`).

Semi-naive evaluation goes by such news: "To infer a new fact at stage i + 1, one must use at least one fact newly
derived at stage i" (S. Abiteboul, R. Hull, V. Vianu, *Foundations of Databases*, 1995, section 13.1). With exclusions,
what has gone is news as well.

That two things aren't there **together** is no exclusion in this sense
(`InteractionLaws.Controls.no_exclusion_for_a_join`). It is a question (`WithQuestions`).

The conditions have their cases in `Controls`: things that are there twice (`ended_needs_once`, `new_needs_once`,
`takes_needs_once`) or come again (`came_needs_new`), a choice that doesn't hold at one of the two moments
(`came_needs_both`), a rule that takes all that fit when there is nothing (`takes_needs_some`), and a choice that uses a
thing twice (`uses_twice`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Interaction (Excludes)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory (Ever)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

variable {Thing : Type u}

/-! ## Journals -/

/-- **A journal**: what the store holds at each moment, and the step that is made then. A step takes only what is
there. -/
structure Journal (Thing : Type u) where
  store : ℕ → Multiset Thing
  step : ℕ → Rule Thing
  finds : ∀ n, (step n).take ≤ store n
  next : ∀ n, store (n + 1) + (step n).take = store n + (step n).make

/-- **Each thing is another one**: none is there twice, and what a step makes has never been there before. -/
structure Journal.Fresh (J : Journal Thing) : Prop where
  once : ∀ n, (J.store n).Nodup
  new : ∀ {m n : ℕ} {x : Thing}, m ≤ n → x ∈ (J.step n).make → x ∉ J.store m

/-- A step that does nothing. -/
def idle : Rule Thing := ⟨0, 0, 0, fun _ => false⟩

/-- Nothing happens. -/
def still (M : Multiset Thing) : Journal Thing := ⟨fun _ => M, fun _ => idle, fun _ => Multiset.zero_le _, fun _ => rfl⟩

/-- One more step before all others. -/
def Journal.cons (J : Journal Thing) {M : Multiset Thing} {ρ : Rule Thing} (finds : ρ.take ≤ M)
    (next : J.store 0 + ρ.take = M + ρ.make) : Journal Thing where
  store
    | 0 => M
    | n + 1 => J.store n
  step
    | 0 => ρ
    | n + 1 => J.step n
  finds
    | 0 => finds
    | n + 1 => J.finds n
  next
    | 0 => next
    | n + 1 => J.next n

/-- It stays fresh if no later step makes what was there at the beginning. -/
theorem Journal.Fresh.cons {J : Journal Thing} (fresh : J.Fresh) {M : Multiset Thing} {ρ : Rule Thing}
    {finds : ρ.take ≤ M} {next : J.store 0 + ρ.take = M + ρ.make} (once : M.Nodup) (new : ∀ x ∈ ρ.make, x ∉ M)
    (never : ∀ k, ∀ x ∈ (J.step k).make, x ∉ M) : (J.cons finds next).Fresh := by
  refine ⟨fun n => ?_, fun {m n x} le made => ?_⟩
  · cases n with
    | zero => exact once
    | succ n => exact fresh.once n
  · cases n with
    | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp le
      exact new x made
    | succ n =>
      cases m with
      | zero => exact never n x made
      | succ m => exact fresh.new (Nat.le_of_succ_le_succ le) made

variable [DecidableEq Thing]

/-- **Each run has a journal**, in every system whose steps are the firings of their rules on the bag. After its end
nothing happens any more. -/
theorem exists_journal {State : Type v} {S : Interaction State Thing} (exact : S.Exact) {s t : State}
    {rules : List (Rule Thing)} (run : S.Run s rules t) : ∃ J : Journal Thing, J.store 0 = S.holds s ∧
      J.store rules.length = S.holds t ∧ ∀ (k : ℕ) (less : k < rules.length), J.step k = rules[k] := by
  induction run with
  | nil s => exact ⟨still (S.holds s), rfl, rfl, fun k less => absurd less (Nat.not_lt_zero k)⟩
  | @cons s m t ρ rules step _ ih =>
    obtain ⟨J, first, last, steps⟩ := ih
    refine ⟨J.cons (ρ.take_le_redex.trans (exact step).1.1) (first ▸ exact.balance step), rfl, last, ?_⟩
    rintro (_ | k) less
    · rfl
    · exact steps k (Nat.lt_of_succ_lt_succ less)

/-- The choice can be made at the moment `n`: what it uses is there, and beside that nothing that it excludes. -/
def Journal.holds (J : Journal Thing) (n : ℕ) (ρ : Rule Thing) : Prop := ρ.Enabled (J.store n)

instance (J : Journal Thing) (n : ℕ) (ρ : Rule Thing) : Decidable (J.holds n ρ) :=
  inferInstanceAs (Decidable (ρ.Enabled (J.store n)))

/-- Where no thing is there twice, a choice holds if all that it uses is there, and nothing that it excludes. -/
theorem enabled_iff {M : Multiset Thing} (once : M.Nodup) {ρ : Rule Thing} :
    ρ.Enabled M ↔ ρ.redex.Nodup ∧ (∀ x ∈ ρ.redex, x ∈ M) ∧ ∀ x ∈ M, ¬ Excludes ρ x := by
  have rest : ∀ x, x ∈ M - ρ.redex → x ∈ M ∧ x ∉ ρ.redex := by
    intro x beside
    have here := Multiset.mem_of_le (Multiset.sub_le_self _ _) beside
    refine ⟨here, fun need => ?_⟩
    have one := Multiset.nodup_iff_count_le_one.mp once x
    have := Multiset.count_pos.mpr need
    have := Multiset.count_pos.mpr beside
    rw [Multiset.count_sub] at this
    omega
  constructor
  · rintro ⟨there, avoids⟩
    refine ⟨Multiset.nodup_of_le there once, fun x need => Multiset.mem_of_le there need, fun x here excluded => ?_⟩
    have beside : x ∈ M - ρ.redex := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero_of_notMem excluded.2]
      exact Multiset.count_pos.mpr here
    exact Bool.false_ne_true ((avoids x beside).symm.trans excluded.1)
  · rintro ⟨single, there, none⟩
    refine ⟨(Multiset.le_iff_subset single).mpr there, fun x beside => ?_⟩
    simpa using fun closed => none x (rest x beside).1 ⟨closed, (rest x beside).2⟩

/-! ## What has to be absent

A choice uses some things, and beside them nothing may be there that it excludes. That is the form of an exclusion, and
of a collection too: who takes or reads all that fit has found that beside these nothing more fits. -/

/-- **A collection**: these things are all that fit. -/
def collection (fits : Thing → Bool) (found : Multiset Thing) : Rule Thing := ⟨0, found, 0, fits⟩

/-- It holds exactly while what fits is what it has found. With nothing found it is **an exclusion**. -/
theorem collection_iff {fits : Thing → Bool} {found M : Multiset Thing} (fit : ∀ x ∈ found, fits x = true) :
    (collection fits found).Enabled M ↔ M.filter (fits · = true) = found := by
  have redex : (collection fits found).redex = found := zero_add found
  rw [Rule.Enabled, redex]
  constructor
  · rintro ⟨there, avoids⟩
    have none : (M - found).filter (fits · = true) = 0 := Multiset.filter_eq_nil.mpr fun x beside closed =>
      Bool.false_ne_true ((avoids x beside).symm.trans closed)
    rw [← add_tsub_cancel_of_le there, Multiset.filter_add, none, add_zero, Multiset.filter_eq_self.mpr fit]
  · rintro rfl
    refine ⟨Multiset.filter_le _ _, fun x beside => ?_⟩
    have rest : M - M.filter (fits · = true) = M.filter (¬ fits · = true) :=
      tsub_eq_of_eq_add_rev (Multiset.filter_add_not _ _).symm
    rw [rest] at beside
    simpa [collection] using (Multiset.mem_filter.mp beside).2

/-- **A step that makes what the choice excludes ends it**, also if it is the step of its own firing. -/
theorem Journal.own_step_ends (J : Journal Thing) {k : ℕ} {ρ : Rule Thing} {x : Thing} (made : x ∈ (J.step k).make)
    (excluded : Excludes ρ x) : ¬ J.holds (k + 1) ρ := fun held => by
  have balance := congrArg (Multiset.count x) (J.next k)
  simp only [Multiset.count_add] at balance
  have found := Multiset.count_le_of_le x (J.finds k)
  have some_ := Multiset.count_pos.mpr made
  have beside : x ∈ J.store (k + 1) - ρ.redex := by
    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero_of_notMem excluded.2]
    omega
  exact Bool.false_ne_true ((held.2 x beside).symm.trans excluded.1)

/-- What no step makes only gets less. -/
theorem Journal.only_less (J : Journal Thing) {m j : ℕ} {x : Thing} (le : m ≤ j)
    (none : ∀ k, m ≤ k → k < j → x ∉ (J.step k).make) : (J.store j).count x ≤ (J.store m).count x := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j le ih =>
    have next := congrArg (Multiset.count x) (J.next j)
    rw [Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_zero_of_notMem (none j le (Nat.lt_succ_self j))] at next
    have := ih fun k from_ before => none k from_ (by omega)
    omega

/-- What was made and isn't there any more has been taken. -/
theorem Journal.went (J : Journal Thing) {k n : ℕ} {x : Thing} (made : x ∈ (J.step k).make) (later : k < n)
    (gone : x ∉ J.store n) : ∃ k', k < k' ∧ k' < n ∧ x ∈ (J.step k').take := by
  by_contra none
  push Not at none
  have here : ∀ j, k + 1 ≤ j → j ≤ n → x ∈ J.store j := by
    intro j from_
    induction j, from_ using Nat.le_induction with
    | base =>
      intro _
      have next := congrArg (Multiset.count x) (J.next k)
      rw [Multiset.count_add, Multiset.count_add] at next
      have := Multiset.count_le_of_le x (J.finds k)
      have := Multiset.count_pos.mpr made
      exact Multiset.count_pos.mp (by omega)
    | succ j from_ ih =>
      intro upTo
      have next := congrArg (Multiset.count x) (J.next j)
      rw [Multiset.count_add, Multiset.count_add,
        Multiset.count_eq_zero_of_notMem (none j from_ (by omega))] at next
      have := Multiset.count_pos.mpr (ih (by omega))
      exact Multiset.count_pos.mp (by omega)
  exact gone (here n later le_rfl)

/-- **If the choice holds again now, it has ended exactly if something came that has to be absent**, as long as no step
in between makes anew what the choice uses. Then this need not be watched, for once it has gone it stays away. -/
theorem Journal.ended_iff_came (J : Journal Thing) {m n : ℕ} {ρ : Rule Thing} (here : J.holds m ρ) (now : J.holds n ρ)
    (never : ∀ k, m ≤ k → k < n → ∀ x ∈ (J.step k).make, x ∉ ρ.redex) :
    EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).make, ρ.closed x = true := by
  constructor
  · rintro ⟨j, after, upTo, ends⟩
    by_contra none
    push Not at none
    refine ends ⟨Multiset.le_iff_count.mpr fun x => ?_, fun x beside => by_contra fun closed => ?_⟩
    · by_cases need : x ∈ ρ.redex
      · exact (Multiset.count_le_of_le x now.1).trans
          (J.only_less upTo fun k from_ before made => never k (by omega) before x made need)
      · rw [Multiset.count_eq_zero_of_notMem need]
        exact Nat.zero_le _
    · rw [Bool.not_eq_false] at closed
      have less := J.only_less after.le fun k from_ before made => none k from_ (by omega) x made closed
      have beside' : x ∈ J.store m - ρ.redex := by
        rw [← Multiset.count_pos, Multiset.count_sub] at beside ⊢
        omega
      exact Bool.false_ne_true ((here.2 x beside').symm.trans closed)
  · rintro ⟨k, from_, before, x, made, closed⟩
    exact ⟨k + 1, by omega, before, J.own_step_ends made ⟨closed, never k from_ before x made⟩⟩

/-- **Or exactly if something went that has to be absent.** -/
theorem Journal.ended_iff_went (J : Journal Thing) {m n : ℕ} {ρ : Rule Thing} (here : J.holds m ρ) (now : J.holds n ρ)
    (never : ∀ k, m ≤ k → k < n → ∀ x ∈ (J.step k).make, x ∉ ρ.redex) :
    EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).take, ρ.closed x = true := by
  have beside : ∀ {j x}, x ∈ J.store j → x ∉ ρ.redex → ρ.closed x = true → ¬ J.holds j ρ :=
    fun there other closed held => Bool.false_ne_true ((held.2 _ (by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_eq_zero_of_notMem other]
      exact Multiset.count_pos.mpr there)).symm.trans closed)
  constructor
  · intro ended
    obtain ⟨k, from_, before, x, made, closed⟩ := (J.ended_iff_came here now never).mp ended
    obtain ⟨k', after, before', taken⟩ :=
      J.went made before fun there => beside there (never k from_ before x made) closed now
    exact ⟨k', by omega, before', x, taken, closed⟩
  · rintro ⟨k, from_, before, x, taken, closed⟩
    by_cases need : x ∈ ρ.redex
    · have first : (J.store m).count x ≤ ρ.redex.count x := by
        by_contra more
        have : x ∈ J.store m - ρ.redex := by
          rw [← Multiset.count_pos, Multiset.count_sub]
          omega
        exact Bool.false_ne_true ((here.2 x this).symm.trans closed)
      have unmade : ∀ i, m ≤ i → i < n → x ∉ (J.step i).make := fun i from_ before made =>
        never i from_ before x made need
      have next := congrArg (Multiset.count x) (J.next k)
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem (unmade k from_ before)] at next
      have := Multiset.count_pos.mpr taken
      have := J.only_less from_ fun i from_ before' => unmade i from_ (by omega)
      have := J.only_less (m := k + 1) before fun i from_ before' => unmade i (by omega) before'
      have := Multiset.count_le_of_le x now.1
      omega
    · have not_ := beside (Multiset.mem_of_le (J.finds k) taken) need closed
      exact ⟨k, lt_of_le_of_ne from_ fun same => not_ (same ▸ here), before.le, not_⟩

namespace Journal.Fresh

variable {J : Journal Thing} (fresh : J.Fresh)

include fresh

theorem mem_next_iff {n : ℕ} {x : Thing} :
    x ∈ J.store (n + 1) ↔ (x ∈ J.store n ∧ x ∉ (J.step n).take) ∨ x ∈ (J.step n).make := by
  have balance := congrArg (Multiset.count x) (J.next n)
  simp only [Multiset.count_add] at balance
  have found := Multiset.count_le_of_le x (J.finds n)
  have one := Multiset.nodup_iff_count_le_one.mp (fresh.once n) x
  have new : x ∈ (J.step n).make → x ∉ J.store n := fresh.new le_rfl
  simp only [← Multiset.count_pos] at new ⊢
  omega

/-- **What has gone stays away.** -/
theorem stays_away {m j n : ℕ} {x : Thing} (was : x ∈ J.store m) (le : m ≤ j) (gone : x ∉ J.store j) (le' : j ≤ n) :
    x ∉ J.store n := by
  induction n, le' using Nat.le_induction with
  | base => exact gone
  | succ n le' ih =>
    rw [fresh.mem_next_iff]
    rintro (⟨here, _⟩ | made)
    · exact ih here
    · exact fresh.new (le.trans le') made was

theorem taken_gone {k n : ℕ} {x : Thing} (taken : x ∈ (J.step k).take) (later : k < n) : x ∉ J.store n := by
  have was := Multiset.mem_of_le (J.finds k) taken
  refine fresh.stays_away was (Nat.le_succ k) ?_ later
  rw [fresh.mem_next_iff]
  rintro (⟨_, stays⟩ | made)
  · exact stays taken
  · exact fresh.new le_rfl made was

end Journal.Fresh

/-! ## What a step does to a choice -/

/-- **The step ends the choice**: it takes something that the choice uses, or makes something that it excludes. -/
def Ends (ρ σ : Rule Thing) : Prop := (∃ x ∈ σ.take, x ∈ ρ.redex) ∨ ∃ x ∈ σ.make, Excludes ρ x

/-- **The step brings the choice about**: it makes something that the choice uses, or takes something that it
excludes. -/
def Begins (ρ σ : Rule Thing) : Prop := (∃ x ∈ σ.make, x ∈ ρ.redex) ∨ ∃ x ∈ σ.take, Excludes ρ x

namespace Journal.Fresh

variable {J : Journal Thing} (fresh : J.Fresh) {l m n : ℕ} {ρ : Rule Thing}

include fresh

theorem ends_iff (here : J.holds n ρ) : ¬ J.holds (n + 1) ρ ↔ Ends ρ (J.step n) := by
  obtain ⟨single, there, none⟩ := (enabled_iff (fresh.once n)).mp here
  rw [Journal.holds, enabled_iff (fresh.once (n + 1))]
  constructor
  · intro ended
    by_contra quiet
    simp only [Ends, not_or, not_exists, not_and] at quiet
    refine ended ⟨single, fun x need =>
      fresh.mem_next_iff.mpr (.inl ⟨there x need, fun taken => quiet.1 x taken need⟩), fun x now excluded => ?_⟩
    rcases fresh.mem_next_iff.mp now with ⟨was, _⟩ | made
    · exact none x was excluded
    · exact quiet.2 x made excluded
  · rintro (⟨x, taken, need⟩ | ⟨x, made, excluded⟩) ⟨_, there', none'⟩
    · exact fresh.taken_gone taken (Nat.lt_succ_self n) (there' x need)
    · exact none' x (fresh.mem_next_iff.mpr (.inr made)) excluded

theorem begins_iff (next : J.holds (n + 1) ρ) : ¬ J.holds n ρ ↔ Begins ρ (J.step n) := by
  obtain ⟨single, there, none⟩ := (enabled_iff (fresh.once (n + 1))).mp next
  rw [Journal.holds, enabled_iff (fresh.once n)]
  constructor
  · intro notYet
    by_contra quiet
    simp only [Begins, not_or, not_exists, not_and] at quiet
    refine notYet ⟨single, fun x need => ?_, fun x was excluded => ?_⟩
    · rcases fresh.mem_next_iff.mp (there x need) with ⟨was, _⟩ | made
      · exact was
      · exact absurd need (quiet.1 x made)
    · by_cases taken : x ∈ (J.step n).take
      · exact quiet.2 x taken excluded
      · exact none x (fresh.mem_next_iff.mpr (.inl ⟨was, taken⟩)) excluded
  · rintro (⟨x, made, need⟩ | ⟨x, taken, excluded⟩) ⟨_, there', none'⟩
    · exact fresh.new le_rfl made (there' x need)
    · exact none' x (Multiset.mem_of_le (J.finds n) taken) excluded

/-- **The journal says whether the choice has ended**, whoever looked: it has exactly if a step since then ended it. -/
theorem ended_since_iff (here : J.holds m ρ) :
    EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ Ends ρ (J.step k) := by
  constructor
  · rintro ⟨j, after, upTo, ends⟩
    by_contra quiet
    push Not at quiet
    have held : ∀ i, m ≤ i → i ≤ n → J.holds i ρ := by
      intro i le
      induction i, le using Nat.le_induction with
      | base => exact fun _ => here
      | succ i le ih =>
        exact fun upTo => by_contra fun ends =>
          quiet i le (by omega) ((fresh.ends_iff (ih (by omega))).mp ends)
    exact ends (held j after.le upTo)
  · rintro ⟨k, from_, before, ends⟩
    by_cases held : J.holds k ρ
    · exact ⟨k + 1, by omega, before, (fresh.ends_iff held).mpr ends⟩
    · exact ⟨k, lt_of_le_of_ne from_ fun same => held (same ▸ here), before.le, held⟩

/-- What comes after the choice was found isn't one of the things that it uses. -/
theorem came_iff (here : J.holds m ρ) {k : ℕ} (from_ : m ≤ k) {x : Thing} (made : x ∈ (J.step k).make) :
    Excludes ρ x ↔ ρ.closed x = true :=
  ⟨And.left, fun closed => ⟨closed, fun need => fresh.new from_ made (Multiset.mem_of_le here.1 need)⟩⟩

/-- And what goes before it is found isn't either. -/
theorem went_iff (now : J.holds n ρ) {k : ℕ} (before : k < n) {x : Thing} (taken : x ∈ (J.step k).take) :
    Excludes ρ x ↔ ρ.closed x = true :=
  ⟨And.left, fun closed => ⟨closed, fun need => fresh.taken_gone taken before (Multiset.mem_of_le now.1 need)⟩⟩

/-- **If the choice holds again now, it has ended exactly if something came that has to be absent.** -/
theorem ended_iff_came (here : J.holds m ρ) (now : J.holds n ρ) :
    EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).make, ρ.closed x = true :=
  J.ended_iff_came here now fun _ from_ _ _ made need => fresh.new from_ made (Multiset.mem_of_le here.1 need)

/-- **Or exactly if something went that has to be absent.** -/
theorem ended_iff_went (here : J.holds m ρ) (now : J.holds n ρ) :
    EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).take, ρ.closed x = true :=
  J.ended_iff_went here now fun _ from_ _ _ made need => fresh.new from_ made (Multiset.mem_of_le here.1 need)

/-- **A rule that excludes nothing** fires once with each choice. This holds till one of its things goes, and then never
again, so a history from which nothing is removed is enough. -/
theorem reads_once {fired looks : ℕ → Rule Thing → Prop} (open_ : ∀ x, ρ.closed x = false) :
    (∀ n, fired n ρ ↔ looks n ρ ∧ J.holds n ρ ∧ ¬ Ever fired n ρ) ↔ ∀ n, fired n ρ ↔ firings J.holds looks n ρ := by
  refine history_is_enough fun i j n le le' here now => by_contra fun ends => ?_
  have ended : EndedSince J.holds i n ρ := ⟨j, lt_of_le_of_ne le fun same => ends (same ▸ here), le', ends⟩
  obtain ⟨_, _, _, x, _, closed⟩ := (fresh.ended_iff_came here now).mp ended
  exact Bool.false_ne_true ((open_ x).symm.trans closed)

/-- **What is new.** A choice that holds now hasn't held all the time since the moment `l` exactly if a step since then
has brought it about. -/
theorem new_iff (now : J.holds n ρ) :
    (∃ j, l ≤ j ∧ j ≤ n ∧ ¬ J.holds j ρ) ↔ ∃ k, l ≤ k ∧ k < n ∧ Begins ρ (J.step k) := by
  constructor
  · rintro ⟨j, from_, upTo, notYet⟩
    by_contra quiet
    push Not at quiet
    have held : ∀ d i, i + d = n → l ≤ i → J.holds i ρ := by
      intro d
      induction d with
      | zero => intro i same _; exact (show i = n from same) ▸ now
      | succ d ih =>
        intro i same le
        exact by_contra fun notYet => quiet i le (by omega)
          ((fresh.begins_iff (ih (i + 1) (by omega) (by omega))).mp notYet)
    exact notYet (held (n - j) j (by omega) from_)
  · rintro ⟨k, from_, before, begins⟩
    by_cases next : J.holds (k + 1) ρ
    · exact ⟨k, from_, before.le, (fresh.begins_iff next).mpr begins⟩
    · exact ⟨k + 1, by omega, before, next⟩

/-- **The rule fires with what is new since its last look**: with a choice that holds, and that a step since then has
brought about. It keeps nothing but the moment of that look. -/
theorem fires_with_news {fired : ℕ → Rule Thing → Prop} {turns : ℕ → Prop}
    (rule : Anew J.holds fired fun n _ => turns n) : fired n ρ ↔ turns n ∧ J.holds n ρ ∧
      ∀ l < n, turns l → (∀ j, l < j → j < n → ¬ turns j) → ∃ k, l ≤ k ∧ k < n ∧ Begins ρ (J.step k) := by
  rw [rule.one_moment]
  exact and_congr_right fun _ => and_congr_right fun now => forall₂_congr fun l _ =>
    forall₂_congr fun _ _ => fresh.new_iff now

/-- **Whoever takes something keeps nothing.** A choice of which something was taken never holds again. -/
theorem spent {x : Thing} (taken : x ∈ (J.step m).take) (need : x ∈ ρ.redex) (later : m < n) : ¬ J.holds n ρ :=
  fun now => fresh.taken_gone taken later (Multiset.mem_of_le now.1 need)

/-- So a rule of which each firing takes something fires at each look with all that it finds. -/
theorem takes_keeps_nothing {fired looks : ℕ → Rule Thing → Prop} (rule : Anew J.holds fired looks)
    (own : ∀ n ρ, fired n ρ → ρ.take ≤ (J.step n).take) (takes : ∀ n ρ, fired n ρ → ρ.take ≠ 0) :
    fired n ρ ↔ looks n ρ ∧ J.holds n ρ :=
  rule.of_spent fun m _ σ fires later =>
    let ⟨_, member⟩ := Multiset.exists_mem_of_ne_zero (takes m σ fires)
    fresh.spent (Multiset.mem_of_le (own m σ fires) member) (Multiset.mem_of_le σ.take_le_redex member) later

end Journal.Fresh

/-! ## What has to be noticed, and nothing else -/

/-- Somebody notices the coming of some things, and the going of some. -/
def Notices (comes goes : Thing → Prop) (σ : Rule Thing) : Prop := (∃ x ∈ σ.make, comes x) ∨ ∃ x ∈ σ.take, goes x

omit [DecidableEq Thing] in
theorem still_fresh {M : Multiset Thing} (once : M.Nodup) : (still M).Fresh :=
  ⟨fun _ => once, fun _ made => absurd made (Multiset.notMem_zero _)⟩

/-- **A visit**: `x` comes, and goes again. -/
def visit (M : Multiset Thing) (x : Thing) : Journal Thing where
  store n := if n = 1 then x ::ₘ M else M
  step n := if n = 0 then ⟨0, 0, {x}, fun _ => false⟩ else if n = 1 then ⟨{x}, 0, 0, fun _ => false⟩ else idle
  finds n := by
    rcases n with _ | _ | n
    · exact Multiset.zero_le _
    · simp
    · exact Multiset.zero_le _
  next n := by
    rcases n with _ | _ | n
    · change x ::ₘ M + 0 = M + {x}
      rw [add_zero, add_comm M, Multiset.singleton_add]
    · change M + {x} = x ::ₘ M + 0
      rw [add_zero, add_comm M, Multiset.singleton_add]
    · rfl

omit [DecidableEq Thing] in
theorem visit_fresh {M : Multiset Thing} {x : Thing} (once : M.Nodup) (other : x ∉ M) : (visit M x).Fresh := by
  refine ⟨fun n => ?_, fun {m n y} le made => ?_⟩
  · rcases n with _ | _ | n
    · exact once
    · exact Multiset.nodup_cons.mpr ⟨other, once⟩
    · exact once
  · rcases n with _ | _ | n
    · obtain rfl : m = 0 := by omega
      obtain rfl : y = x := Multiset.mem_singleton.mp made
      exact other
    · exact absurd made (Multiset.notMem_zero _)
    · exact absurd made (Multiset.notMem_zero _)

/-- **An arrival**: at the beginning `x` isn't there, and then it comes. -/
def arrival (M : Multiset Thing) (x : Thing) : Journal Thing where
  store n := if n = 0 then M else x ::ₘ M
  step n := if n = 0 then ⟨0, 0, {x}, fun _ => false⟩ else idle
  finds n := by cases n <;> exact Multiset.zero_le _
  next n := by
    cases n with
    | zero =>
      change x ::ₘ M + 0 = M + {x}
      rw [add_zero, add_comm M, Multiset.singleton_add]
    | succ n => rfl

omit [DecidableEq Thing] in
theorem arrival_fresh {M : Multiset Thing} {x : Thing} (once : M.Nodup) (other : x ∉ M) : (arrival M x).Fresh := by
  refine ⟨fun n => ?_, fun {m n y} le made => ?_⟩
  · cases n with
    | zero => exact once
    | succ n => exact Multiset.nodup_cons.mpr ⟨other, once⟩
  · cases n with
    | zero =>
      obtain rfl : m = 0 := by omega
      obtain rfl : y = x := Multiset.mem_singleton.mp made
      exact other
    | succ n => exact absurd made (Multiset.notMem_zero _)

/-- **A departure**: at the beginning `x` is there, and then it goes. -/
def departure (M : Multiset Thing) (x : Thing) : Journal Thing where
  store n := if n = 0 then x ::ₘ M else M
  step n := if n = 0 then ⟨{x}, 0, 0, fun _ => false⟩ else idle
  finds n := by
    cases n with
    | zero => simp
    | succ n => exact Multiset.zero_le _
  next n := by
    cases n with
    | zero =>
      change M + {x} = x ::ₘ M + 0
      rw [add_zero, add_comm M, Multiset.singleton_add]
    | succ n => rfl

omit [DecidableEq Thing] in
theorem departure_fresh {M : Multiset Thing} {x : Thing} (once : M.Nodup) (other : x ∉ M) : (departure M x).Fresh := by
  refine ⟨fun n => ?_, fun {m n y} le made => ?_⟩
  · cases n with
    | zero => exact Multiset.nodup_cons.mpr ⟨other, once⟩
    | succ n => exact once
  · cases n <;> exact absurd made (Multiset.notMem_zero _)

section Exactly

variable {ρ : Rule Thing} (single : ρ.redex.Nodup) {comes goes : Thing → Prop}

include single

theorem holds_redex : ρ.Enabled ρ.redex :=
  (enabled_iff single).mpr ⟨single, fun _ need => need, fun _ need excluded => excluded.2 need⟩

theorem holds_beside {x : Thing} (other : x ∉ ρ.redex) : ρ.Enabled (x ::ₘ ρ.redex) ↔ ρ.closed x = false := by
  rw [enabled_iff (Multiset.nodup_cons.mpr ⟨other, single⟩)]
  constructor
  · rintro ⟨_, _, none⟩
    simpa using fun closed => none x (Multiset.mem_cons_self _ _) ⟨closed, other⟩
  · refine fun openly => ⟨single, fun _ need => Multiset.mem_cons_of_mem need, fun y here excluded => ?_⟩
    rcases Multiset.mem_cons.mp here with rfl | need
    · exact Bool.false_ne_true (openly.symm.trans excluded.1)
    · exact excluded.2 need

/-- **From the firing on**, somebody who goes by what he notices is right for every journal exactly if he notices, of
all that the choice doesn't use, the coming or the going of what it excludes, and of nothing else. -/
theorem notices_ended_iff :
    (∀ J : Journal Thing, J.Fresh → ∀ m n, m ≤ n → J.holds m ρ → J.holds n ρ →
      (EndedSince J.holds m n ρ ↔ ∃ k, m ≤ k ∧ k < n ∧ Notices comes goes (J.step k))) ↔
      ∀ x, x ∉ ρ.redex → ((comes x ∨ goes x) ↔ ρ.closed x = true) := by
  constructor
  · intro right x other
    have here := right (visit ρ.redex x) (visit_fresh single other) 0 2 (by decide) (holds_redex single)
      (holds_redex single)
    have ended : EndedSince (visit ρ.redex x).holds 0 2 ρ ↔ ρ.closed x = true := by
      constructor
      · rintro ⟨j, after, upTo, ends⟩
        rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
        · have : ¬ ρ.Enabled (x ::ₘ ρ.redex) := ends
          rw [holds_beside single other] at this
          simpa using this
        · exact absurd (holds_redex single) ends
      · intro closed
        refine ⟨1, by decide, by decide, fun held => ?_⟩
        have : ρ.closed x = false := (holds_beside single other).mp held
        simp [closed] at this
    rw [← ended, here]
    constructor
    · rintro (come | go)
      · exact ⟨0, le_rfl, by decide, .inl ⟨x, Multiset.mem_singleton_self x, come⟩⟩
      · exact ⟨1, by decide, by decide, .inr ⟨x, Multiset.mem_singleton_self x, go⟩⟩
    · rintro ⟨k, _, before, noticed⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rcases noticed with ⟨y, made, come⟩ | ⟨y, taken, _⟩
        · exact .inl (Multiset.mem_singleton.mp made ▸ come)
        · exact absurd taken (Multiset.notMem_zero _)
      · rcases noticed with ⟨y, made, _⟩ | ⟨y, taken, go⟩
        · exact absurd made (Multiset.notMem_zero _)
        · exact .inr (Multiset.mem_singleton.mp taken ▸ go)
  · intro exactly J fresh m n _ here now
    constructor
    · intro ended
      obtain ⟨k, from_, before, x, made, closed⟩ := (fresh.ended_iff_came here now).mp ended
      have excluded := (fresh.came_iff here from_ made).mpr closed
      rcases (exactly x excluded.2).mpr closed with come | go
      · exact ⟨k, from_, before, .inl ⟨x, made, come⟩⟩
      · obtain ⟨k', after, before', taken⟩ :=
          J.went made before fun there => ((enabled_iff (fresh.once n)).mp now).2.2 x there excluded
        exact ⟨k', by omega, before', .inr ⟨x, taken, go⟩⟩
    · rintro ⟨k, from_, before, ⟨x, made, come⟩ | ⟨x, taken, go⟩⟩
      · have other : x ∉ ρ.redex := fun need => fresh.new from_ made (Multiset.mem_of_le here.1 need)
        exact (fresh.ended_iff_came here now).mpr ⟨k, from_, before, x, made, (exactly x other).mp (.inl come)⟩
      · have other : x ∉ ρ.redex := fun need => fresh.taken_gone taken before (Multiset.mem_of_le now.1 need)
        exact (fresh.ended_iff_went here now).mpr ⟨k, from_, before, x, taken, (exactly x other).mp (.inr go)⟩

/-- **From the last look on**, he is right for every journal exactly if he notices the coming of what the choice uses
and the going of what it excludes. The coming of what it excludes may be noticed too, and nothing else. -/
theorem notices_new_iff :
    (∀ J : Journal Thing, J.Fresh → ∀ l n, l ≤ n → J.holds n ρ →
      ((∃ j, l ≤ j ∧ j ≤ n ∧ ¬ J.holds j ρ) ↔ ∃ k, l ≤ k ∧ k < n ∧ Notices comes goes (J.step k))) ↔
      (∀ x ∈ ρ.redex, comes x) ∧
        ∀ x, x ∉ ρ.redex → (ρ.closed x = true → goes x) ∧ (comes x ∨ goes x → ρ.closed x = true) := by
  constructor
  · intro right
    refine ⟨fun x need => ?_, fun x other => ⟨fun closed => ?_, fun noticed => ?_⟩⟩
    · have split : x ::ₘ ρ.redex.erase x = ρ.redex := Multiset.cons_erase need
      obtain ⟨other, rest⟩ : x ∉ ρ.redex.erase x ∧ (ρ.redex.erase x).Nodup := by
        rw [← Multiset.nodup_cons, split]
        exact single
      have now : (arrival (ρ.redex.erase x) x).holds 1 ρ := by
        change ρ.Enabled (x ::ₘ ρ.redex.erase x)
        rw [split]
        exact holds_redex single
      have notYet : ¬ (arrival (ρ.redex.erase x) x).holds 0 ρ := fun held =>
        other (Multiset.mem_of_le (show ρ.redex ≤ ρ.redex.erase x from held.1) need)
      obtain ⟨k, _, before, noticed⟩ :=
        (right _ (arrival_fresh rest other) 0 1 (by decide) now).mp ⟨0, le_rfl, by decide, notYet⟩
      obtain rfl : k = 0 := by omega
      rcases noticed with ⟨y, made, come⟩ | ⟨y, taken, _⟩
      · exact Multiset.mem_singleton.mp made ▸ come
      · exact absurd taken (Multiset.notMem_zero _)
    · have notYet : ¬ (departure ρ.redex x).holds 0 ρ := fun held => by
        have : ρ.closed x = false := (holds_beside single other).mp held
        simp [closed] at this
      obtain ⟨k, _, before, noticed⟩ := (right _ (departure_fresh single other) 0 1 (by decide)
        (show ρ.Enabled ρ.redex from holds_redex single)).mp ⟨0, le_rfl, by decide, notYet⟩
      obtain rfl : k = 0 := by omega
      rcases noticed with ⟨y, made, _⟩ | ⟨y, taken, go⟩
      · exact absurd made (Multiset.notMem_zero _)
      · exact Multiset.mem_singleton.mp taken ▸ go
    · by_contra openly
      have free : ρ.closed x = false := by simpa using openly
      have held : ∀ j, (visit ρ.redex x).holds j ρ := by
        intro j
        rcases j with _ | _ | j
        · exact holds_redex single
        · exact (holds_beside single other).mpr free
        · exact holds_redex single
      obtain ⟨j, _, _, not_⟩ := (right _ (visit_fresh single other) 0 2 (by decide) (held 2)).mpr (by
        rcases noticed with come | go
        · exact ⟨0, le_rfl, by decide, .inl ⟨x, Multiset.mem_singleton_self x, come⟩⟩
        · exact ⟨1, by decide, by decide, .inr ⟨x, Multiset.mem_singleton_self x, go⟩⟩)
      exact not_ (held j)
  · rintro ⟨uses, exactly⟩ J fresh l n _ now
    constructor
    · intro new
      obtain ⟨k, from_, before, ⟨x, made, need⟩ | ⟨x, taken, excluded⟩⟩ := (fresh.new_iff now).mp new
      · exact ⟨k, from_, before, .inl ⟨x, made, uses x need⟩⟩
      · exact ⟨k, from_, before, .inr ⟨x, taken, (exactly x excluded.2).1 excluded.1⟩⟩
    · rintro ⟨k, from_, before, ⟨x, made, come⟩ | ⟨x, taken, go⟩⟩
      · by_cases need : x ∈ ρ.redex
        · exact (fresh.new_iff now).mpr ⟨k, from_, before, .inl ⟨x, made, need⟩⟩
        · refine ⟨k + 1, by omega, before, fun held => ?_⟩
          exact ((enabled_iff (fresh.once (k + 1))).mp held).2.2 x (fresh.mem_next_iff.mpr (.inr made))
            ⟨(exactly x need).2 (.inl come), need⟩
      · have other : x ∉ ρ.redex := fun need => fresh.taken_gone taken before (Multiset.mem_of_le now.1 need)
        exact (fresh.new_iff now).mpr ⟨k, from_, before, .inr ⟨x, taken, (exactly x other).2 (.inr go), other⟩⟩

/-- **Looks are not enough.** If a choice excludes something, then nobody who knows of the store only what it holds at
two looks can say whether the choice has ended in between. -/
theorem looks_are_not_enough {x : Thing} (excluded : Excludes ρ x) :
    ¬ ∃ verdict : Multiset Thing → Multiset Thing → Prop, ∀ J : Journal Thing, J.Fresh → ∀ m n, m ≤ n →
      J.holds m ρ → J.holds n ρ → (EndedSince J.holds m n ρ ↔ verdict (J.store m) (J.store n)) := by
  rintro ⟨verdict, right⟩
  have ended : EndedSince (visit ρ.redex x).holds 0 2 ρ := ⟨1, by decide, by decide, fun held => by
    have : ρ.closed x = false := (holds_beside single excluded.2).mp held
    simp [excluded.1] at this⟩
  have agrees : verdict ρ.redex ρ.redex :=
    (right _ (visit_fresh single excluded.2) 0 2 (by decide) (holds_redex single) (holds_redex single)).mp ended
  obtain ⟨j, _, _, not_⟩ := (right _ (still_fresh single) 0 2 (by decide) (holds_redex single)
    (holds_redex single)).mpr agrees
  exact not_ (holds_redex single)

end Exactly

/-! ## What happens otherwise -/

namespace Controls

/-- A choice that reads `0`, while `1` is absent. -/
def watch : Rule ℕ := ⟨0, {0}, 0, fun x => decide (x = 1)⟩

/-- **Where a thing is there twice**, a step can take what the choice uses, and the choice holds all the time. Nothing
comes in this journal, so nothing comes again. -/
theorem ended_needs_once :
    let J := departure ({0} : Multiset ℕ) 0
    (∀ k, (J.step k).make = 0) ∧ (∀ n, J.holds n watch) ∧ Ends watch (J.step 0) := by
  refine ⟨fun k => ?_, fun n => ?_, .inl ⟨0, by decide, by decide⟩⟩
  · cases k <;> rfl
  · cases n with
    | zero => decide
    | succ n => exact (by decide : watch.Enabled {0})

/-- It has found that a `0` is all that there is of this kind. -/
def onlyOne : Rule ℕ := collection (fun x => decide (x = 0)) {0}

/-- **And there a choice can begin to hold** although nothing came that it uses, and nothing went that it excludes. Of
two `0` one goes, and then there is only one. -/
theorem new_needs_once :
    let J := departure ({0} : Multiset ℕ) 0
    ¬ J.holds 0 onlyOne ∧ J.holds 1 onlyOne ∧ ¬ Begins onlyOne (J.step 0) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro (⟨x, made, _⟩ | ⟨x, taken, excluded⟩)
  · exact absurd made (Multiset.notMem_zero _)
  · obtain rfl := Multiset.mem_singleton.mp taken
    exact excluded.2 (by decide)

/-- It takes a `0`. -/
def takesOne : Rule ℕ := ⟨{0}, 0, 0, fun _ => false⟩

/-- **And there a rule that takes something has to know which one.** Of two `0` it takes one. By their values it has the
same choice again, which has held all the time, and the second `0` would lie there for good. -/
theorem takes_needs_once {fired : ℕ → Rule ℕ → Prop}
    (rule : Anew (departure ({0} : Multiset ℕ) 0).holds fired fun _ _ => True) :
    (departure ({0} : Multiset ℕ) 0).step 0 = takesOne ∧ fired 0 takesOne ∧
      (departure ({0} : Multiset ℕ) 0).holds 1 takesOne ∧ ¬ fired 1 takesOne := by
  have first : fired 0 takesOne :=
    (rule 0 takesOne).mpr ⟨trivial, by decide, fun m before => absurd before (Nat.not_lt_zero m)⟩
  refine ⟨rfl, first, by decide, fun again => ?_⟩
  obtain ⟨j, after, upTo, ends⟩ := ((rule 1 takesOne).mp again).2.2 0 (by decide) first
  obtain rfl : j = 1 := by omega
  exact ends (by decide)

/-- What the choice uses goes, and an equal one comes. -/
def replaced : Journal ℕ where
  store n := if n = 1 then 0 else {0}
  step n := if n = 0 then ⟨{0}, 0, 0, fun _ => false⟩ else if n = 1 then ⟨0, 0, {0}, fun _ => false⟩ else idle
  finds n := by
    rcases n with _ | _ | n
    · decide
    · decide
    · exact Multiset.zero_le _
  next n := by
    rcases n with _ | _ | n
    · decide
    · decide
    · rfl

/-- **Where what has gone can come back**, it isn't enough to watch for what has to be absent. No thing is there twice
in this journal. -/
theorem came_needs_new : (∀ n, (replaced.store n).Nodup) ∧ replaced.holds 0 watch ∧ replaced.holds 2 watch ∧
    EndedSince replaced.holds 0 2 watch ∧ ∀ k < 2, ∀ x ∈ (replaced.step k).make, ¬ watch.closed x = true := by
  refine ⟨fun n => ?_, by decide, by decide, ⟨1, by decide, by decide, by decide⟩, by decide⟩
  rcases n with _ | _ | n
  · decide
  · decide
  · exact (by decide : ({0} : Multiset ℕ).Nodup)

/-- Nothing is there at the beginning, and after the second step a `0`. -/
def late : Journal ℕ := (arrival 0 0).cons (M := 0) (ρ := idle) (Multiset.zero_le _) rfl

/-- **Where the choice doesn't hold at the beginning, or not at the end**, it was away in between although nothing came
that has to be absent: the `0` comes late, or it goes. -/
theorem came_needs_both :
    (late.Fresh ∧ late.holds 2 watch ∧ EndedSince late.holds 0 2 watch ∧
      ∀ k, ∀ x ∈ (late.step k).make, ¬ watch.closed x = true) ∧
    ((departure 0 0).Fresh ∧ (departure 0 0).holds 0 watch ∧ EndedSince (departure 0 0).holds 0 1 watch ∧
      ∀ k, ∀ x ∈ ((departure 0 0).step k).make, ¬ watch.closed x = true) := by
  refine ⟨⟨⟨fun n => ?_, fun {m n x} le made => ?_⟩, by decide, ⟨1, by decide, by decide, by decide⟩, fun k => ?_⟩,
    departure_fresh (by decide) (by decide), by decide, ⟨1, by decide, by decide, by decide⟩, fun k => ?_⟩
  · rcases n with _ | _ | n
    · decide
    · decide
    · exact (by decide : ({0} : Multiset ℕ).Nodup)
  · rcases n with _ | _ | n
    · exact absurd made (Multiset.notMem_zero _)
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> exact Multiset.notMem_zero _
    · exact absurd made (Multiset.notMem_zero _)
  · rcases k with _ | _ | k
    · decide
    · decide
    · exact fun x made => absurd made (Multiset.notMem_zero _)
  · rcases k with _ | k
    · decide
    · exact fun x made => absurd made (Multiset.notMem_zero _)

/-- **A rule that takes all that fit may take nothing.** If it reads `0` and takes each `1`, and there is none, its
choice is `watch`. That is there after the firing as before, so the rule needs a memory. -/
theorem takes_needs_some : ¬ Anew (still ({0} : Multiset ℕ)).holds (still {0}).holds fun _ _ => True := fun rule => by
  obtain ⟨j, _, _, ends⟩ := ((rule 1 watch).mp (by decide)).2.2 0 (by decide) (by decide)
  exact ends (by decide : watch.Enabled {0})

/-- **A choice that uses a thing twice** never holds where each is there once, so for it nothing has to be noticed
(`notices_ended_iff`, `notices_new_iff`). -/
theorem uses_twice {ρ : Rule Thing} (twice : ¬ ρ.redex.Nodup) {J : Journal Thing} (fresh : J.Fresh) (n : ℕ) :
    ¬ J.holds n ρ := fun held => twice (Multiset.nodup_of_le held.1 (fresh.once n))

end Controls

#print axioms exists_journal
#print axioms collection_iff
#print axioms Journal.own_step_ends
#print axioms Journal.ended_iff_came
#print axioms Journal.ended_iff_went
#print axioms Journal.Fresh.ends_iff
#print axioms Journal.Fresh.ended_since_iff
#print axioms Journal.Fresh.reads_once
#print axioms Journal.Fresh.new_iff
#print axioms Journal.Fresh.fires_with_news
#print axioms Journal.Fresh.takes_keeps_nothing
#print axioms notices_ended_iff
#print axioms notices_new_iff
#print axioms looks_are_not_enough
#print axioms Controls.ended_needs_once
#print axioms Controls.new_needs_once
#print axioms Controls.takes_needs_once
#print axioms Controls.came_needs_new
#print axioms Controls.came_needs_both
#print axioms Controls.takes_needs_some
#print axioms Controls.uses_twice

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
