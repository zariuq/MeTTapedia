module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.EqualThings

/-!
# What others see of a transaction

A transaction makes several steps as one. Others see what the store holds before it and after it, and nothing in
between. `J.seenAt seen` is what they have of the journal `J` if `seen 0`, `seen 1`, … are the moments that they see.
Here each thing is another one, also if it is equal to one before (`Journal.Fresh`, and `EqualThings` for how they are
told apart).

**Two questions that a waiting transform can ask, and what is news for each:**

* **Which ones are there?** `whenever (read …)` fires once with each thing. It hears of what a transaction has brought
  and left there (`Fresh.hears_iff`, `Fresh.brings_iff`). If the transaction has taken one and made an equal one, that
  is news, though the store holds equal things before and after. So nobody can tell the news from what the store holds
  (`Controls.values_do_not_tell`).
* **Is there one?** `once (read …)` and `absent` ask no more than that. What the store holds at the moments that are
  seen decides it (`some_congr`), and that it ends and begins again in between isn't seen.

| law | theorem |
|---|---|
| a transaction brings what one of its steps makes and none takes | `Fresh.brings_iff` |
| it takes what one of its steps takes and what was there before | `Fresh.takes_iff` |
| what comes and goes inside was never there for the others, whenever they look | `Fresh.never_there` |
| **a transaction around one step is that step** | `Fresh.one_step` |
| who waits and reads hears of each thing once, when it comes | `Fresh.hears_iff`, `Fresh.hears_as_often` |
| who asks whether there is one is told at most as often | `times_le_arrivals` |

The last one can't be turned round. A server that is alive leaves an atom and renews it (`Controls.lease`). Renewed
three times, each time in one transaction, it is heard four times, it has come up once and it has gone down once, at the
end (`Controls.lease_table`). So who wants to hear each sign of life reads, and who wants an alarm asks whether there is
one. If it takes the old atom first and makes the new one in a step of its own there is a false alarm in between, and if
it makes the new one first there is none (`Controls.false_alarm`). That there is one is a single question for all
servers together, so a second one that comes up is no news, unless one asks for each (`Controls.second_server`).

In Starburst a production rule is triggered by the *net effect* of a transaction: "if a tuple is inserted then deleted,
it is not considered at all" (J. Widom, R. J. Cochrane, B. G. Lindsay, *Implementing set-oriented production rules as an
extension to Starburst*, VLDB 1991, section 2). That is `Fresh.brings_iff`, for tuples that keep their identity.

These are laws of the model. That an engine keeps them is a question about its code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v

variable {Thing : Type u} [DecidableEq Thing]

/-! ## Several steps as one -/

/-- **What others have of a journal** who see the store at the moments `seen 0`, `seen 1`, … only. All that happens
between two of these is one step for them: it takes what isn't there any more, and makes what wasn't there before. -/
def Journal.seenAt (J : Journal Thing) (seen : ℕ → ℕ) : Journal Thing where
  store n := J.store (seen n)
  step n := ⟨J.store (seen n) - J.store (seen (n + 1)), 0, J.store (seen (n + 1)) - J.store (seen n), fun _ => false⟩
  finds _ := Multiset.sub_le_self _ _
  next n := by
    ext x
    simp only [Multiset.count_add, Multiset.count_sub]
    omega

namespace Journal.Fresh

variable {J : Journal Thing} (fresh : J.Fresh) {seen : ℕ → ℕ}

include fresh

theorem mem_sub_iff {m n : ℕ} {x : Thing} : x ∈ J.store m - J.store n ↔ x ∈ J.store m ∧ x ∉ J.store n := by
  have one := Multiset.nodup_iff_count_le_one.mp (fresh.once m) x
  rw [← Multiset.count_pos, ← Multiset.count_pos, ← Multiset.count_pos, Multiset.count_sub]
  omega

/-- It is a journal in which each thing is another one, too. -/
theorem seenAt (mono : Monotone seen) : (J.seenAt seen).Fresh where
  once _ := fresh.once _
  new {m n x} le made was := by
    obtain ⟨here, before⟩ := fresh.mem_sub_iff.mp made
    exact fresh.stays_away was (mono le) before (mono (Nat.le_succ n)) here

/-- What is there and wasn't there before was made in between. -/
theorem made_between {m n : ℕ} (le : m ≤ n) {x : Thing} (before : x ∉ J.store m) (here : x ∈ J.store n) :
    ∃ k, m ≤ k ∧ k < n ∧ x ∈ (J.step k).make := by
  induction n, le using Nat.le_induction with
  | base => exact absurd here before
  | succ n le ih =>
    rcases fresh.mem_next_iff.mp here with ⟨was, _⟩ | made
    · obtain ⟨k, from_, less, made⟩ := ih was
      exact ⟨k, from_, by omega, made⟩
    · exact ⟨n, le, Nat.lt_succ_self n, made⟩

/-- What was made and hasn't been taken is there. -/
theorem still_there {k n : ℕ} (less : k < n) {x : Thing} (made : x ∈ (J.step k).make)
    (untaken : ∀ i, k < i → i < n → x ∉ (J.step i).take) : x ∈ J.store n := by
  induction n, (show k + 1 ≤ n from less) using Nat.le_induction with
  | base => exact fresh.mem_next_iff.mpr (.inr made)
  | succ n le ih =>
    exact fresh.mem_next_iff.mpr (.inl ⟨ih (by omega) fun i after before => untaken i after (by omega),
      untaken n (by omega) (Nat.lt_succ_self n)⟩)

/-- **A transaction brings what one of its steps makes and none takes.** -/
theorem brings_iff (mono : Monotone seen) {n : ℕ} {x : Thing} : x ∈ ((J.seenAt seen).step n).make ↔
    (∃ k, seen n ≤ k ∧ k < seen (n + 1) ∧ x ∈ (J.step k).make) ∧
      ∀ k, seen n ≤ k → k < seen (n + 1) → x ∉ (J.step k).take := by
  refine fresh.mem_sub_iff.trans ⟨fun ⟨here, before⟩ => ⟨fresh.made_between (mono (Nat.le_succ n)) before here,
    fun k _ less taken => fresh.taken_gone taken less here⟩, fun ⟨⟨k, from_, less, made⟩, untaken⟩ =>
      ⟨fresh.still_there less made fun i after => untaken i (by omega), fresh.new from_ made⟩⟩

/-- **It takes what one of its steps takes and what was there before.** -/
theorem takes_iff (mono : Monotone seen) {n : ℕ} {x : Thing} : x ∈ ((J.seenAt seen).step n).take ↔
    x ∈ J.store (seen n) ∧ ∃ k, seen n ≤ k ∧ k < seen (n + 1) ∧ x ∈ (J.step k).take := by
  refine fresh.mem_sub_iff.trans (and_congr_right fun was => ⟨fun gone => by_contra fun none => ?_,
    fun ⟨k, _, less, taken⟩ => fresh.taken_gone taken less⟩)
  push Not at none
  refine gone ?_
  have : ∀ i, seen n ≤ i → i ≤ seen (n + 1) → x ∈ J.store i := by
    intro i from_
    induction i, from_ using Nat.le_induction with
    | base => exact fun _ => was
    | succ i from_ ih =>
      exact fun le => fresh.mem_next_iff.mpr (.inl ⟨ih (by omega), none i from_ (by omega)⟩)
  exact this _ (mono (Nat.le_succ n)) le_rfl

/-- **What comes and goes inside was never there** for the others, whenever they look. -/
theorem never_there (mono : Monotone seen) {n k k' : ℕ} {x : Thing} (from_ : seen n ≤ k)
    (made : x ∈ (J.step k).make) (taken : x ∈ (J.step k').take) (before : k' < seen (n + 1)) (m : ℕ) :
    x ∉ (J.seenAt seen).store m := by
  rcases Nat.lt_or_ge n m with later | earlier
  · exact fresh.taken_gone taken (before.trans_le (mono later))
  · exact fresh.new ((mono earlier).trans from_) made

/-- **A transaction around one step is that step.** -/
theorem one_step {n : ℕ} (one : seen (n + 1) = seen n + 1) :
    ((J.seenAt seen).step n).take = (J.step (seen n)).take ∧
      ((J.seenAt seen).step n).make = (J.step (seen n)).make := by
  have both : ∀ x, ((J.seenAt seen).step n).take.count x = (J.step (seen n)).take.count x ∧
      ((J.seenAt seen).step n).make.count x = (J.step (seen n)).make.count x := by
    intro x
    have balance := congrArg (Multiset.count x) (J.next (seen n))
    have found := Multiset.count_le_of_le x (J.finds (seen n))
    have once := Multiset.nodup_iff_count_le_one.mp (fresh.once (seen n)) x
    have new : 0 < (J.step (seen n)).make.count x → (J.store (seen n)).count x = 0 := fun made =>
      Multiset.count_eq_zero.mpr (fresh.new le_rfl (Multiset.count_pos.mp made))
    simp only [Journal.seenAt, one, Multiset.count_add, Multiset.count_sub] at balance ⊢
    omega
  exact ⟨Multiset.ext.mpr fun x => (both x).1, Multiset.ext.mpr fun x => (both x).2⟩

end Journal.Fresh

/-! ## Which ones are there -/

/-- The choice of one thing that is only read. -/
def reads (x : Thing) : Rule Thing := ⟨0, {x}, 0, fun _ => false⟩

theorem holds_reads_iff {J : Journal Thing} {n : ℕ} {x : Thing} : J.holds n (reads x) ↔ x ∈ J.store n := by
  simp [Journal.holds, Rule.Enabled, Rule.redex, reads, Avoids]

/-- **Who waits and reads hears of each thing once, when it comes**: at the beginning of what is there, and after a step
of what the step has made. It looks after every step. -/
theorem Journal.Fresh.hears_iff {J : Journal Thing} (fresh : J.Fresh) {fired looks : ℕ → Rule Thing → Prop}
    (rule : Anew J.holds fired looks) {x : Thing} (always : ∀ n, looks n (reads x)) :
    (fired 0 (reads x) ↔ x ∈ J.store 0) ∧ ∀ n, fired (n + 1) (reads x) ↔ x ∈ (J.step n).make := by
  refine ⟨?_, fun n => ?_⟩
  · rw [rule.first_look, holds_reads_iff]
    exact ⟨fun all => all.2.1, fun here => ⟨always 0, here, fun m less => absurd less (Nat.not_lt_zero m)⟩⟩
  · rw [rule.first_look, holds_reads_iff]
    constructor
    · rintro ⟨_, here, first⟩
      rcases fresh.mem_next_iff.mp here with ⟨was, _⟩ | made
      · obtain ⟨j, after, upTo, ends⟩ := first n (Nat.lt_succ_self n) (always n) (holds_reads_iff.mpr was)
        obtain rfl : j = n + 1 := by omega
        exact absurd (holds_reads_iff.mpr here) ends
      · exact made
    · intro made
      refine ⟨always _, fresh.mem_next_iff.mpr (.inr made), fun m less _ was => ?_⟩
      exact absurd (holds_reads_iff.mp was) (fresh.new (Nat.lt_succ_iff.mp less) made)

/-! ## Whether there is one -/

/-- How many of those that fit have come, up to the moment `n`. -/
def Journal.arrivals (J : Journal Thing) (n : ℕ) (fits : Thing → Bool) : ℕ :=
  (J.store 0).countP (fits · = true) + ∑ k ∈ Finset.range n, (J.step k).make.countP (fits · = true)

/-- **Each comes once, and is heard once**: up to the moment `n` who waits and reads has fired as often as things that
fit have come. -/
theorem Journal.Fresh.hears_as_often {J : Journal Thing} (fresh : J.Fresh) {fired looks : ℕ → Rule Thing → Prop}
    (rule : Anew J.holds fired looks) (always : ∀ n x, looks n (reads x)) (n : ℕ) (fits : Thing → Bool) :
    ∑ k ∈ Finset.range (n + 1), Set.ncard {x | fired k (reads x) ∧ fits x = true} = J.arrivals n fits := by
  have counted : ∀ {M : Multiset Thing}, M.Nodup → ∀ {S : Set Thing}, (∀ x, x ∈ S ↔ x ∈ M ∧ fits x = true) →
      S.ncard = M.countP (fits · = true) := by
    intro M once S same
    have : S = ↑(M.filter (fits · = true)).toFinset := by
      ext x
      simp [same]
    rw [this, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (once.filter _), Multiset.countP_eq_card_filter]
  have madeOnce : ∀ k, (J.step k).make.Nodup := fun k => by
    refine Multiset.nodup_iff_count_le_one.mpr fun x => ?_
    by_cases made : x ∈ (J.step k).make
    · have balance := congrArg (Multiset.count x) (J.next k)
      have before := Multiset.count_eq_zero.mpr (fresh.new le_rfl made)
      have found := Multiset.count_le_of_le x (J.finds k)
      have one := Multiset.nodup_iff_count_le_one.mp (fresh.once (k + 1)) x
      simp only [Multiset.count_add] at balance
      omega
    · simp [Multiset.count_eq_zero_of_notMem made]
  rw [Finset.sum_range_succ', Nat.add_comm, Journal.arrivals]
  congr 1
  · exact counted (fresh.once 0) fun x => and_congr_left fun _ => (fresh.hears_iff rule fun n => always n x).1
  · exact Finset.sum_congr rfl fun k _ =>
      counted (madeOnce k) fun x => and_congr_left fun _ => (fresh.hears_iff rule fun n => always n x).2 k

/-- Something is there that fits. -/
def Journal.some (J : Journal Thing) (n : ℕ) (fits : Thing → Bool) : Prop := 0 < (J.store n).countP (fits · = true)

instance (J : Journal Thing) (n : ℕ) (fits : Thing → Bool) : Decidable (J.some n fits) :=
  inferInstanceAs (Decidable (0 < _))

omit [DecidableEq Thing] in
/-- **What the store holds decides it**, whichever of equal things these are: where the values are the same at each
moment, it has begun as often that there is one of some value, and it has ended as often. -/
theorem some_congr {Value : Type v} {J J' : Journal Thing} {value : Thing → Value} {n : ℕ}
    (same : ∀ k ≤ n, (J.store k).map value = (J'.store k).map value) (fits : Value → Bool) :
    times J.some n (fits ∘ value) = times J'.some n (fits ∘ value) ∧
      times (fun k fits => ¬ J.some k fits) n (fits ∘ value) =
        times (fun k fits => ¬ J'.some k fits) n (fits ∘ value) := by
  have alike : ∀ k ≤ n, J.some k (fits ∘ value) ↔ J'.some k (fits ∘ value) := fun k le => by
    have := congrArg (Multiset.countP (fits · = true)) (same k le)
    rw [Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← Multiset.countP_eq_card_filter] at this
    exact iff_of_eq (congrArg (0 < ·) this)
  exact ⟨times_congr alike, times_congr fun k le => not_congr (alike k le)⟩

omit [DecidableEq Thing] in
/-- **It begins again only if one comes.** So who asks whether there is one is told at most as often as one comes. -/
theorem Journal.times_le_arrivals (J : Journal Thing) (n : ℕ) (fits : Thing → Bool) :
    times J.some n fits ≤ J.arrivals n fits := by
  induction n with
  | zero =>
    by_cases here : J.some 0 fits
    · have : 0 < (J.store 0).countP (fits · = true) := here
      have : times J.some 0 fits ≤ 1 := by simp only [times]; split <;> omega
      simp only [Journal.arrivals]
      omega
    · simp [times, here]
  | succ n ih =>
    have grown : J.arrivals (n + 1) fits = J.arrivals n fits + (J.step n).make.countP (fits · = true) := by
      rw [Journal.arrivals, Finset.sum_range_succ, ← add_assoc]
      rfl
    by_cases begins : J.some (n + 1) fits ∧ ¬ J.some n fits
    · obtain ⟨here, none⟩ := begins
      have balance := congrArg (Multiset.countP (fits · = true)) (J.next n)
      simp only [Journal.some, Multiset.countP_add] at here none balance
      have : times J.some (n + 1) fits ≤ times J.some n fits + 1 := by simp only [times]; split <;> omega
      omega
    · have : times J.some (n + 1) fits = times J.some n fits := by simp [times, begins]
      omega

namespace Controls

/-- **A lease that is renewed**, by a server that is `alive`. Each `alive` has a number. The server comes with the first
and renews it three times: it takes the old one and makes a new one, or it makes the new one before it takes the old, or
it does both in one step. Then it is gone. -/
def lease : Journal ℕ where
  store n := match n with
    | 1 => {0}
    | 3 => {1}
    | 4 => {1, 2}
    | 5 => {2}
    | 6 => {3}
    | _ => 0
  step n := match n with
    | 0 => ⟨0, 0, {0}, fun _ => false⟩
    | 1 => ⟨{0}, 0, 0, fun _ => false⟩
    | 2 => ⟨0, 0, {1}, fun _ => false⟩
    | 3 => ⟨0, 0, {2}, fun _ => false⟩
    | 4 => ⟨{1}, 0, 0, fun _ => false⟩
    | 5 => ⟨{2}, 0, {3}, fun _ => false⟩
    | 6 => ⟨{3}, 0, 0, fun _ => false⟩
    | _ => idle
  finds n := by
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | decide | exact Multiset.zero_le _
  next n := by
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    all_goals first | decide | rfl

/-- The moments that others see if each renewal is a transaction. -/
def renewals (n : ℕ) : ℕ := match n with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 => n + 5

theorem lease_fresh : lease.Fresh := by
  have early : ∀ n, 7 ≤ n → lease.store n = 0 ∧ (lease.step n).make = 0 := by
    intro n late
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le late
    rw [Nat.add_comm]
    exact ⟨rfl, rfl⟩
  constructor
  · intro n
    rcases Nat.lt_or_ge n 7 with less | late
    · revert n; decide
    · rw [(early n late).1]; exact Multiset.nodup_zero
  · intro m n x le made
    rcases Nat.lt_or_ge n 7 with less | late
    · have all : ∀ n < 7, ∀ m ≤ n, ∀ x ∈ (lease.step n).make, x ∉ lease.store m := by decide
      exact all n less m le x made
    · rw [(early n late).2] at made
      exact absurd made (Multiset.notMem_zero x)

/-- How often something has begun, for who wants to count it. -/
theorem times_eq {Choice : Type v} {holds : ℕ → Choice → Prop} [∀ n c, Decidable (holds n c)] (n : ℕ) (c : Choice) :
    times holds n c = (if holds 0 c then 1 else 0) +
      ((List.range n).filter fun k => holds (k + 1) c ∧ ¬ holds k c).length := by
  induction n with
  | zero => simp only [times, List.range_zero, List.filter_nil, List.length_nil, add_zero]; congr
  | succ n ih =>
    rw [times, ih, List.range_succ, List.filter_append, List.length_append, add_assoc]
    by_cases begins : holds (n + 1) c ∧ ¬ holds n c <;> simp [begins]

/-- There is no sign of life. -/
def Silent (J : Journal ℕ) (n : ℕ) (fits : ℕ → Bool) : Prop := ¬ J.some n fits

instance (J : Journal ℕ) (n : ℕ) (fits : ℕ → Bool) : Decidable (Silent J n fits) := inferInstanceAs (Decidable (¬ _))

/-- **Heard, come up, gone down**, up to a moment. Before the server comes it is silent, and that counts once. -/
noncomputable def table (J : Journal ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  (J.arrivals n fun _ => true, times J.some n fun _ => true, times (Silent J) n fun _ => true)

/-- How often something has begun, by looking at each moment. -/
def begun (holds : ℕ → Prop) [DecidablePred holds] (n : ℕ) : ℕ :=
  (if holds 0 then 1 else 0) + ((List.range n).filter fun k => holds (k + 1) ∧ ¬ holds k).length

theorem table_eq (J : Journal ℕ) : table J = fun n =>
    (J.arrivals n fun _ => true, begun (J.some · fun _ => true) n, begun (Silent J · fun _ => true) n) := by
  funext n
  simp only [table, times_eq, begun]

/-- **Each renewal is heard, and none is an alarm.** The server comes, is renewed three times, and goes. -/
theorem lease_table : (List.range 6).map (table (lease.seenAt renewals)) =
    [(0, 0, 1), (1, 1, 1), (2, 1, 1), (3, 1, 1), (4, 1, 1), (4, 1, 2)] := by
  rw [table_eq]
  decide

/-- **A false alarm**: who sees each step sees that it is silent when the first `alive` has been taken and the second
hasn't come yet, at the moment `2`. The other two renewals raise none, up to the moment `6`. -/
theorem false_alarm : (List.range 8).map (table lease) =
    [(0, 0, 1), (1, 1, 1), (1, 1, 2), (2, 2, 2), (3, 2, 2), (3, 2, 2), (4, 2, 2), (4, 2, 3)] := by
  rw [table_eq]
  decide

/-- **The store before and after doesn't tell what is new.** Nothing happens, or a `1` is replaced by a `1`. -/
theorem values_do_not_tell : ¬ ∃ news : Multiset ℕ → Multiset ℕ → Multiset ℕ, ∀ J : Journal (ℕ × ℕ), J.Fresh → ∀ n,
    (J.step n).make.map Prod.fst = news ((J.store n).map Prod.fst) ((J.store (n + 1)).map Prod.fst) := by
  rintro ⟨news, tells⟩
  have nothing := tells (still {1}).numbered (still {1}).numbered_fresh 0
  have replaced := tells renews.numbered renews.numbered_fresh 0
  have same : ((still {1} : Journal ℕ).numbered.step 0).make.map Prod.fst =
      (renews.numbered.step 0).make.map Prod.fst := by
    rw [nothing, replaced]
    exact congrArg₂ news (by decide) (by decide)
  exact absurd same (by decide)

/-- Two servers come, one after the other. -/
def servers : Journal ℕ where
  store n := match n with
    | 0 => 0
    | 1 => {0}
    | _ => {0, 1}
  step n := match n with
    | 0 => ⟨0, 0, {0}, fun _ => false⟩
    | 1 => ⟨0, 0, {1}, fun _ => false⟩
    | _ => idle
  finds n := by rcases n with _ | _ | n <;> exact Multiset.zero_le _
  next n := by
    rcases n with _ | _ | n
    all_goals first | decide | rfl

/-- **Whether there is one is a single question for all of them.** That the second server has come up is news only for
who reads, or who asks for this one. -/
theorem second_server : times servers.some 2 (fun _ => true) = 1 ∧ servers.arrivals 2 (fun _ => true) = 2 ∧
    times servers.some 2 (· = 1) = 1 := by
  simp only [times_eq]
  decide

end Controls

#print axioms Journal.Fresh.brings_iff
#print axioms Journal.Fresh.takes_iff
#print axioms Journal.Fresh.never_there
#print axioms Journal.Fresh.one_step
#print axioms Journal.Fresh.hears_iff
#print axioms Journal.Fresh.hears_as_often
#print axioms Journal.times_le_arrivals
#print axioms some_congr
#print axioms Controls.lease_table
#print axioms Controls.false_alarm
#print axioms Controls.values_do_not_tell
#print axioms Controls.second_server

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
