module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Log

/-!
# What it costs to find something out

A machine learns about its situation by asking questions, and which one comes next depends on the replies so far. That is
a decision tree (`Tree`), here with any number of replies to a question: a comparison has two, reading a word has many.

**Asking what is known.** Whoever runs the same program again knows its text. A question about the text gets the reply it
always gets.

* `knowing_run`, `knowing_sharp`: for every machine and everything that is known beforehand there is one with the same
  results, each of whose questions can still get two different replies. This is partial evaluation. Whether a question
  is settled can't be decided in general; for the arms of a case it can (`DispatchQuestions.compiled`).
* `asked_eq`: it saves exactly the questions whose reply was settled when they were asked.
* `forgetting_costs`: a machine that asks `n` questions about the text in each round pays for them in every round, and
  no round needs them. What it costs to find them out beforehand isn't counted here; it is paid once, however many rounds
  follow.
* `bind_asked`: the questions of the parts of a program add up. So a part that can only be run in the old way is no reason
  to run the others so.

**Asking what tells little.** A question can turn out either way and yet tell next to nothing.

* `variety_le_information` is the bound nobody gets under, in any rounds whatever: the logarithms of the numbers of
  replies add up to at least the entropy of the results (Shannon). For questions with two replies it bounds their number
  (`questions_bound`): over `N` situations that end differently everybody asks `log₂ N` on average (`everybody_asks`),
  and `⌈log₂ N⌉` in one of them (`somebody_asks`).
* `matters`: what makes a difference to the result is asked about.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Questions

universe u v w x y

/-! ## Asking -/

/-- **A machine that asks.** Which question comes next depends on the replies so far. A question `q` has the replies
`A q`. -/
inductive Tree {Q : Type v} (A : Q → Type w) (O : Type x) : Type (max v w x)
  | leaf (result : O)
  | ask (q : Q) (next : A q → Tree A O)

section Asking

variable {S : Type u} {Q : Type v} {A : Q → Type w} {O : Type x} (reply : (q : Q) → S → A q)

namespace Tree

/-- What it finds out in a situation. -/
def run (s : S) : Tree A O → O
  | leaf result => result
  | ask q next => run s (next (reply q s))

/-- The questions it asks in a situation, in order. -/
def asked (s : S) : Tree A O → List Q
  | leaf _ => []
  | ask q next => q :: asked s (next (reply q s))

variable {reply} in
/-- Who gets the same replies finds out the same. -/
theorem run_congr {S' : Type u} {reply' : (q : Q) → S' → A q} (t : Tree A O) {s : S} {s' : S'}
    (same : ∀ q ∈ t.asked reply s, reply q s = reply' q s') : t.run reply s = t.run reply' s' := by
  induction t with
  | leaf => rfl
  | ask q next ih =>
    rw [run, run, ← same q (by simp [asked])]
    exact ih _ fun q' mem => same q' (by simp [asked, mem])

/-- **What matters is asked.** If two situations differ only in what some questions are about, and end differently, then
one of these questions is asked. -/
theorem matters (t : Tree A O) (about : Q → Prop) {s s' : S} (else_same : ∀ q, ¬ about q → reply q s = reply q s')
    (different : t.run reply s ≠ t.run reply s') : ∃ q ∈ t.asked reply s, about q := by
  by_contra! none
  exact different (run_congr t fun q mem => else_same q (none q mem))

/-- One machine, and then another that depends on what the first has found out. -/
def bind {O' : Type y} : Tree A O → (O → Tree A O') → Tree A O'
  | leaf result, rest => rest result
  | ask q next, rest => ask q fun a => bind (next a) rest

theorem bind_run {O' : Type y} (t : Tree A O) (rest : O → Tree A O') (s : S) :
    (t.bind rest).run reply s = (rest (t.run reply s)).run reply s := by
  induction t with
  | leaf => rfl
  | ask q next ih => exact ih _

/-- **The questions of the parts add up.** So each part can be made better by itself, and a part of which that isn't known
costs only what it costs: it is no reason to run the others in the old way. -/
theorem bind_asked {O' : Type y} (t : Tree A O) (rest : O → Tree A O') (s : S) :
    (t.bind rest).asked reply s = t.asked reply s ++ (rest (t.run reply s)).asked reply s := by
  induction t with
  | leaf => rfl
  | ask q next ih => rw [bind, asked, asked, ih]; rfl

/-! ## What is known needn't be asked -/

/-- The reply is the same in all situations that are possible. -/
def _root_.Mettapedia.GSLT.Control.Questions.Settled (possible : Set S) (q : Q) : Prop :=
  ∃ a, ∀ s ∈ possible, reply q s = a

variable {reply} in
theorem _root_.Mettapedia.GSLT.Control.Questions.Settled.mono {C D : Set S} {q : Q} (settled : Settled reply C q)
    (less : D ⊆ C) : Settled reply D q :=
  let ⟨a, same⟩ := settled
  ⟨a, fun s h => same s (less h)⟩

open Classical in
/-- The same machine in the hands of somebody who knows that only some situations are possible, and who draws the
conclusions from each reply. -/
noncomputable def knowing : Tree A O → Set S → Tree A O
  | leaf result, _ => leaf result
  | ask q next, C =>
      if settled : Settled reply C q then knowing (next settled.choose) C
      else ask q fun a => knowing (next a) {s ∈ C | reply q s = a}

open Classical in
/-- How many of its questions were settled when they were asked. -/
noncomputable def wasted : Tree A O → Set S → S → ℕ
  | leaf _, _, _ => 0
  | ask q next, C, s =>
      if Settled reply C q then wasted (next (reply q s)) C s + 1
      else wasted (next (reply q s)) {s' ∈ C | reply q s' = reply q s} s

/-- Each of its questions can still get two different replies. -/
def Sharp : Tree A O → Set S → Prop
  | leaf _, _ => True
  | ask q next, C => ¬ Settled reply C q ∧ ∀ a, Sharp (next a) {s ∈ C | reply q s = a}

/-- **It finds out the same.** -/
theorem knowing_run (t : Tree A O) {C : Set S} {s : S} (possible : s ∈ C) :
    (t.knowing reply C).run reply s = t.run reply s := by
  induction t generalizing C with
  | leaf => rfl
  | ask q next ih =>
    rw [knowing]
    split
    case isTrue settled => rw [ih _ possible, ← settled.choose_spec s possible, run]
    case isFalse => rw [run, ih _ (C := {s' ∈ C | reply q s' = reply q s}) ⟨possible, rfl⟩, run]

/-- **It asks nothing that is settled.** -/
theorem knowing_sharp (t : Tree A O) (C : Set S) : (t.knowing reply C).Sharp reply C := by
  induction t generalizing C with
  | leaf => trivial
  | ask q next ih =>
    rw [knowing]
    split
    case isTrue settled => exact ih _ _
    case isFalse open_ => exact ⟨open_, fun a => ih a _⟩

/-- **What it saves are the settled questions**, all of them and nothing else. -/
theorem asked_eq (t : Tree A O) {C : Set S} {s : S} (possible : s ∈ C) :
    (t.asked reply s).length = ((t.knowing reply C).asked reply s).length + t.wasted reply C s := by
  induction t generalizing C with
  | leaf => rfl
  | ask q next ih =>
    rw [knowing, wasted, asked]
    split
    case isTrue settled =>
      rw [settled.choose_spec s possible, List.length_cons, ih _ possible, Nat.add_assoc]
    case isFalse =>
      rw [asked, List.length_cons, List.length_cons, ih _ (C := {s' ∈ C | reply q s' = reply q s}) ⟨possible, rfl⟩]
      omega

/-- It asks some of the questions of the other machine, in the same order. -/
theorem knowing_sublist (t : Tree A O) {C : Set S} {s : S} (possible : s ∈ C) :
    ((t.knowing reply C).asked reply s).Sublist (t.asked reply s) := by
  induction t generalizing C with
  | leaf => exact .refl _
  | ask q next ih =>
    rw [knowing, asked]
    split
    case isTrue settled =>
      rw [← settled.choose_spec s possible]
      exact (ih _ possible).trans (List.sublist_cons_self _ _)
    case isFalse => exact (ih _ (C := {s' ∈ C | reply q s' = reply q s}) ⟨possible, rfl⟩).cons_cons _

open Classical in
/-- Whatever was settled from the start is wasted each time it is asked. -/
theorem settled_wasted (t : Tree A O) {C : Set S} (s : S) :
    (t.asked reply s).countP (fun q => Settled reply C q) ≤ t.wasted reply C s := by
  suffices general : ∀ D ⊆ C, (t.asked reply s).countP (fun q => Settled reply C q) ≤ t.wasted reply D s from
    general C subset_rfl
  induction t with
  | leaf => exact fun _ _ => le_rfl
  | ask q next ih =>
    intro D less
    rw [asked, wasted, List.countP_cons]
    by_cases settled : Settled reply C q
    · rw [ite_eq_left (settled.mono less)]
      simpa [settled] using ih _ D less
    · simp only [settled, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      split
      · exact (ih _ D less).trans (Nat.le_succ _)
      · exact ih _ _ ((Set.sep_subset _ _).trans less)

end Tree

/-! ### The same program in every round -/

section Rounds

variable {Text : Type u} {Key : Type u} (reply : (q : Q) → Text × Key → A q)

/-- The text is known, the key isn't. -/
def sameText (text : Text) : Set (Text × Key) := {s | s.1 = text}

/-- A question about the text alone. -/
def AboutText (q : Q) : Prop := ∀ text key key', reply q (text, key) = reply q (text, key')

variable {reply} in
theorem AboutText.settled {q : Q} (about : AboutText reply q) (text : Text) [Nonempty (A q)] :
    Settled reply (sameText (Key := Key) text) q := by
  classical
  by_cases some_key : Nonempty Key
  · exact ⟨reply q (text, some_key.some), fun s same => by
      obtain ⟨_, key⟩ := s
      cases (same : _ = _)
      exact about _ _ _⟩
  · exact ⟨Classical.arbitrary _, fun s _ => (some_key ⟨s.2⟩).elim⟩

open Classical in
/-- **Forgetting costs the same again in every round.** A machine that asks at least `n` questions about the text in each
round could have done without all of them: whoever knows the text finds out the same (`knowing_run`) with that many
questions fewer, in every round. -/
theorem forgetting_costs [∀ q, Nonempty (A q)] (t : Tree A O) (text : Text) (rounds : List Key) (n : ℕ)
    (each : ∀ key ∈ rounds, n ≤ (t.asked reply (text, key)).countP fun q => AboutText reply q) :
    (rounds.map fun key => ((t.knowing reply (sameText text)).asked reply (text, key)).length).sum + rounds.length * n ≤
      (rounds.map fun key => (t.asked reply (text, key)).length).sum := by
  induction rounds with
  | nil => simp
  | cons key rest ih =>
    have here := t.asked_eq reply (C := sameText text) (s := (text, key)) rfl
    have about : (t.asked reply (text, key)).countP (fun q => AboutText reply q) ≤
        t.wasted reply (sameText text) (text, key) :=
      (List.countP_mono_left fun q _ h => by simpa using (of_decide_eq_true h).settled text).trans
        (t.settled_wasted reply (text, key))
    have now := each key (by simp)
    have later := ih fun key' h => each key' (by simp [h])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end Rounds

end Asking

/-! ## Nobody asks less than the results differ -/

section Information

open Finset Real

/-- How much the results of some rounds differ: `N log N - ∑ n log n`, where a result comes `n` times in `N` rounds.
Divided by `N` it is the entropy of their frequencies. -/
noncomputable def variety {ι : Type u} {O : Type x} [DecidableEq O] (rounds : Finset ι) (result : ι → O) : ℝ :=
  (#rounds : ℝ) * log #rounds -
    ∑ o ∈ rounds.image result, (#{i ∈ rounds | result i = o} : ℝ) * log #{i ∈ rounds | result i = o}

private theorem variety_eq {ι : Type u} {O : Type x} [DecidableEq O] (rounds : Finset ι) (result : ι → O) (T : Finset O)
    (all : rounds.image result ⊆ T) :
    variety rounds result = (#rounds : ℝ) * log #rounds -
      ∑ o ∈ T, (#{i ∈ rounds | result i = o} : ℝ) * log #{i ∈ rounds | result i = o} := by
  rw [variety]
  congr 1
  refine Finset.sum_subset all fun o _ no => ?_
  have : #{i ∈ rounds | result i = o} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i mem same => no (mem_image.mpr ⟨i, mem, same⟩)
  simp [this]

/-- Splitting a number into parts makes `n log n` smaller. -/
private theorem parts_le {ι : Type u} (T : Finset ι) (n : ι → ℕ) :
    ∑ i ∈ T, (n i : ℝ) * log (n i) ≤ ((∑ i ∈ T, n i : ℕ) : ℝ) * log (∑ i ∈ T, n i : ℕ) := by
  calc ∑ i ∈ T, (n i : ℝ) * log (n i) ≤ ∑ i ∈ T, (n i : ℝ) * log (∑ i ∈ T, n i : ℕ) := by
        refine sum_le_sum fun i mem => ?_
        rcases Nat.eq_zero_or_pos (n i) with none | some
        · simp [none]
        · have : n i ≤ ∑ i ∈ T, n i := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) mem
          gcongr
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum]

/-- And by at most `N log m`, if there are `m` parts. -/
private theorem le_parts {R : Type w} [Fintype R] (n : R → ℕ) :
    ((∑ r, n r : ℕ) : ℝ) * log (∑ r, n r : ℕ) ≤
      ((∑ r, n r : ℕ) : ℝ) * log (Fintype.card R) + ∑ r, (n r : ℝ) * log (n r) := by
  rcases Nat.eq_zero_or_pos (∑ r, n r) with none | some
  · have each : ∀ r, n r = 0 := fun r => (sum_eq_zero_iff.mp none) r (mem_univ r)
    simp [each]
  · have : Nonempty R := by
      by_contra no
      rw [not_nonempty_iff] at no
      simp at some
    set N : ℝ := ((∑ r, n r : ℕ) : ℝ) with hN
    set m : ℝ := (Fintype.card R : ℝ) with hm
    have mpos : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos
    have Npos : 0 < N := by rw [hN]; exact_mod_cast some
    have jensen := convexOn_mul_log.map_sum_le (t := (univ : Finset R)) (w := fun _ => m⁻¹) (p := fun r => (n r : ℝ))
      (fun _ _ => by positivity) (by simp [hm]) (fun _ _ => Set.mem_Ici.mpr (by positivity))
    simp only [smul_eq_mul, ← mul_sum] at jensen
    have whole : ∑ r, (n r : ℝ) = N := by rw [hN, Nat.cast_sum]
    rw [whole, log_mul (by positivity) Npos.ne', log_inv] at jensen
    have := mul_le_mul_of_nonneg_left jensen mpos.le
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ mpos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ mpos.ne', one_mul] at this
    linarith

variable {S : Type u} {Q : Type v} {A : Q → Type w} {O : Type x} (reply : (q : Q) → S → A q)

/-- What a machine learns at most: `log n` from a question with `n` replies. -/
noncomputable def Tree.information [∀ q, Fintype (A q)] (t : Tree A O) (s : S) : ℝ :=
  ((t.asked reply s).map fun q => log (Fintype.card (A q))).sum

/-- **The bound nobody gets under.** In any rounds whatever, all questions together tell at least as much as the results
differ. -/
theorem variety_le_information [∀ q, Fintype (A q)] [DecidableEq O] (t : Tree A O) {ι : Type u} (rounds : Finset ι)
    (situation : ι → S) :
    variety rounds (fun i => t.run reply (situation i)) ≤ ∑ i ∈ rounds, t.information reply (situation i) := by
  classical
  induction t generalizing rounds with
  | leaf result =>
    rcases rounds.eq_empty_or_nonempty with rfl | some
    · simp [variety]
    · simp [variety, Tree.run, Tree.information, Tree.asked, image_const some]
  | ask q next ih =>
    set r : ι → A q := fun i => reply q (situation i) with hr
    set result : ι → O := fun i => (Tree.ask q next).run reply (situation i) with hresult
    -- the rounds, by the reply to this question
    have split : ∀ f : ι → ℝ, ∑ a, ∑ i ∈ rounds with r i = a, f i = ∑ i ∈ rounds, f i := fun f =>
      sum_fiberwise rounds r f
    have count : ∀ p : ι → Prop, [DecidablePred p] →
        ∑ a, #{i ∈ {i ∈ rounds | r i = a} | p i} = #{i ∈ rounds | p i} := fun p _ => by
      rw [card_eq_sum_card_fiberwise (f := r) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
      exact sum_congr rfl fun a _ => by rw [filter_filter, filter_filter]; congr 1; ext i; simp [and_comm]
    have total : ∑ a, #{i ∈ rounds | r i = a} = #rounds := by
      simpa using count (fun _ => True)
    -- what the other questions tell
    have rest : ∑ a, variety {i ∈ rounds | r i = a} result ≤
        ∑ i ∈ rounds, (next (r i)).information reply (situation i) := by
      rw [← split]
      refine sum_le_sum fun a _ => ?_
      have same : ∀ i ∈ ({i ∈ rounds | r i = a} : Finset ι), r i = a := fun i mem => (mem_filter.mp mem).2
      have here := ih a {i ∈ rounds | r i = a}
      rw [variety_eq _ _ _ (subset_refl _)] at here ⊢
      have results : ∀ i ∈ ({i ∈ rounds | r i = a} : Finset ι), result i = (next a).run reply (situation i) :=
        fun i mem => by rw [hresult, ← same i mem]; rfl
      rw [image_congr (g := fun i => (next a).run reply (situation i)) (fun i mem => results i (mem_coe.mp mem))]
      refine (le_of_eq ?_).trans (here.trans (sum_le_sum fun i mem => by rw [same i mem]))
      congr 1
      refine sum_congr rfl fun o _ => ?_
      rw [filter_congr fun i mem => by rw [results i mem]]
    have info : ∑ i ∈ rounds, (Tree.ask q next).information reply (situation i) =
        (#rounds : ℝ) * log (Fintype.card (A q)) + ∑ i ∈ rounds, (next (r i)).information reply (situation i) := by
      simp only [Tree.information, Tree.asked, List.map_cons, List.sum_cons, sum_add_distrib, sum_const, nsmul_eq_mul]
      rfl
    rw [info]
    refine le_trans ?_ (add_le_add_right rest _)
    -- all varieties over the same results
    have each : ∀ a, variety {i ∈ rounds | r i = a} result = (#{i ∈ rounds | r i = a} : ℝ) * log #{i ∈ rounds | r i = a} -
        ∑ o ∈ rounds.image result, (#{i ∈ {i ∈ rounds | r i = a} | result i = o} : ℝ) *
          log #{i ∈ {i ∈ rounds | r i = a} | result i = o} := fun a =>
      variety_eq _ _ _ (image_subset_image (filter_subset _ _))
    simp only [each, sum_sub_distrib]
    rw [sum_comm, variety]
    have first := le_parts fun a => #{i ∈ rounds | r i = a}
    rw [total] at first
    have second : ∑ o ∈ rounds.image result, ∑ a, (#{i ∈ {i ∈ rounds | r i = a} | result i = o} : ℝ) *
        log #{i ∈ {i ∈ rounds | r i = a} | result i = o} ≤
        ∑ o ∈ rounds.image result, (#{i ∈ rounds | result i = o} : ℝ) * log #{i ∈ rounds | result i = o} := by
      refine sum_le_sum fun o _ => ?_
      have := parts_le univ fun a => #{i ∈ {i ∈ rounds | r i = a} | result i = o}
      rwa [count fun i => result i = o] at this
    linarith

/-- If each question has two replies, this bounds how many are asked. -/
theorem questions_bound [DecidableEq O] {reply : Q → S → Bool} (t : Tree (fun _ : Q => Bool) O) {ι : Type u}
    (rounds : Finset ι) (situation : ι → S) :
    variety rounds (fun i => t.run reply (situation i)) ≤
      (∑ i ∈ rounds, (t.asked reply (situation i)).length : ℕ) * log 2 := by
  refine (variety_le_information reply t rounds situation).trans (le_of_eq ?_)
  simp [Tree.information, sum_mul]

/-- The variety of rounds that all end differently. -/
theorem variety_of_injective {ι : Type u} [DecidableEq O] (rounds : Finset ι) (result : ι → O)
    (different : Set.InjOn result rounds) : variety rounds result = (#rounds : ℝ) * log #rounds := by
  rw [variety, sum_eq_zero, sub_zero]
  intro o mem
  obtain ⟨i, here, rfl⟩ := mem_image.mp mem
  have : ({j ∈ rounds | result j = result i} : Finset ι) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨there, same⟩ => different (mem_coe.mpr there) (mem_coe.mpr here) same, by rintro rfl; exact ⟨here, rfl⟩⟩
  simp [this]

/-- **What everybody has to ask, on average**: `log₂ N` questions with two replies, over `N` situations that end
differently. -/
theorem everybody_asks [DecidableEq O] {reply : Q → S → Bool} (t : Tree (fun _ : Q => Bool) O) {ι : Type u}
    (rounds : Finset ι) (situation : ι → S) (different : Set.InjOn (fun i => t.run reply (situation i)) rounds) :
    (#rounds : ℝ) * logb 2 #rounds ≤ (∑ i ∈ rounds, (t.asked reply (situation i)).length : ℕ) := by
  have bound := questions_bound (reply := reply) t rounds situation
  rw [variety_of_injective _ _ different] at bound
  have two : 0 < log 2 := log_pos one_lt_two
  rw [logb, mul_div_assoc', div_le_iff₀ two]
  exact bound

/-- **And in one of the situations** at least `⌈log₂ N⌉`. -/
theorem somebody_asks [DecidableEq O] {reply : Q → S → Bool} (t : Tree (fun _ : Q => Bool) O) {ι : Type u}
    (rounds : Finset ι) (some : rounds.Nonempty) (situation : ι → S)
    (different : Set.InjOn (fun i => t.run reply (situation i)) rounds) :
    ∃ i ∈ rounds, Nat.clog 2 #rounds ≤ (t.asked reply (situation i)).length := by
  by_contra! all
  have pos : 0 < #rounds := card_pos.mpr some
  -- then every round stays below, and there are too few leaves
  obtain ⟨i, mem, most⟩ := exists_max_image rounds (fun i => (t.asked reply (situation i)).length) some
  set w := (t.asked reply (situation i)).length with hw
  have few : #rounds ≤ 2 ^ w := by
    have average := everybody_asks t rounds situation different
    have upper : (∑ i ∈ rounds, (t.asked reply (situation i)).length : ℕ) ≤ #rounds * w := by
      simpa using sum_le_card_nsmul rounds _ w most
    have : (#rounds : ℝ) * logb 2 #rounds ≤ #rounds * w := average.trans (by exact_mod_cast upper)
    have le : logb 2 #rounds ≤ w := le_of_mul_le_mul_left this (by exact_mod_cast pos)
    rw [logb_le_iff_le_rpow one_lt_two (by exact_mod_cast pos), rpow_natCast] at le
    exact_mod_cast le
  exact absurd (Nat.clog_le_of_le_pow few) (not_le.mpr (all i mem))

end Information

end Mettapedia.GSLT.Control.Questions
