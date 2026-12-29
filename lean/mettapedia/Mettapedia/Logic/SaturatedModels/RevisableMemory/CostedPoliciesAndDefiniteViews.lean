module

public import Mettapedia.Logic.SaturatedModels.RevisableMemory.CoarseningAndWithdrawal
public import Mettapedia.Logic.WorldModel.DefiniteViews.Withdrawal
public import Mettapedia.Logic.WorldModel.DefiniteViews.ShortestWalk
public import Mettapedia.GSLT.Logic.TaskRelativeMemory

/-!
# What a policy with a revisable memory pays

A policy keeps answers on display and sees one event at a time.  What it wants to know about the world beyond its memory
it has to ask of an archive.  This file counts what a policy pays and compares policies by that count.

1. **Cost vectors.**  `PolicyCostVector` keeps memory, reads, work, delay, changed answers and losses apart.  Weights turn
   a vector into one number (`scalarCost`), and a vector that is nowhere worse costs no more
   (`scalarCost_mono_of_paretoLe`).
2. **Causal policies and their meter.**  The meter runs with a `CausalPolicy` and counts the bits read and the answers that
   change.  The changed answers are the length of the walk of its display (`changedAnswers_eq_steps`),
   or, question by question, the stages at which an answer changes (`changedAnswers_eq_sum`).  A policy does not know
   what comes (`state_meter_eq_of_agree`).
3. **Licences that may be withdrawn.**  The policies that hold a fixed set of fallbacks and read the others: what they pay
   (`scalarCost_splitPolicy`), which of them is best (`best_split`), and that for licences withdrawn all at once one of them
   costs, on the average over all worlds, no more than any causal policy with a memory of fixed width, however this memory is
   coded (`fixed_split_optimal`).  A policy that lets go of what it holds can beat every one of them
   (`releasing_beats_every_split`).  Which split wins depends on what comes (`three_regimes_strict_winners`,
   `cheapest_present_suboptimal_future`).
4. **Rent or buy**, when nobody knows how long it will last.  Every causal policy, whatever it remembers, pays at some
   stage twice what is best in hindsight, less one event (`two_mul_opt_le_paid_add`), and one policy never pays more than
   twice (`paid_threshold_le`).
5. **The price of definite views.**  For an agent that settles, the changed answers of the cost vector are the prices of its
   questions (`changedAnswers_ofAgent`), and when the answers have to form one of a set of pictures the exact price
   is the length of the shortest walk through them (`changedAnswers_exact_price`): `m` for unanimity, and
   `2 ^ m - 2` for an even number of yes answers.
6. **Silence.**  An agent that never takes an answer back has to be silent as long as the survivors disagree
   (`silent_while_undecided`), and the source can make this last (`silence_lasts`).  The silent policy changes `m` answers
   and pays with delay (`silent_trace`, `silence_on_even`).
7. **The same edit after two histories that look alike.**  The same laws stand after both, and to take back what was
   told first leaves opposite balances (`same_edit_separates`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

open Mettapedia.Logic.WorldModel.DefiniteViews

universe uW uE uB uM uL uA

/-! ## 1. Cost vectors -/

/-- What a causal policy pays, entry by entry. -/
structure PolicyCostVector where
  peakBits : ℕ
  bitTime : ℕ
  readBits : ℕ
  updateWork : ℕ
  checkWork : ℕ
  proofBytes : ℕ
  delay : ℕ
  changedAnswers : ℕ
  provisionalLoss : ℕ
  deriving DecidableEq, Repr

/-- The price of a unit of each entry. -/
structure CostWeights where
  wPeak : ℕ
  wBitTime : ℕ
  wRead : ℕ
  wUpdate : ℕ
  wCheck : ℕ
  wProof : ℕ
  wDelay : ℕ
  wChanged : ℕ
  wLoss : ℕ
  deriving DecidableEq, Repr

/-- The entries at these prices, added up. -/
def scalarCost (W : CostWeights) (c : PolicyCostVector) : ℕ :=
  W.wPeak * c.peakBits + W.wBitTime * c.bitTime + W.wRead * c.readBits +
  W.wUpdate * c.updateWork + W.wCheck * c.checkWork + W.wProof * c.proofBytes +
  W.wDelay * c.delay + W.wChanged * c.changedAnswers + W.wLoss * c.provisionalLoss

/-- `c₁` is no worse than `c₂` in any entry. -/
def paretoLe (c₁ c₂ : PolicyCostVector) : Prop :=
  c₁.peakBits ≤ c₂.peakBits ∧ c₁.bitTime ≤ c₂.bitTime ∧ c₁.readBits ≤ c₂.readBits ∧
  c₁.updateWork ≤ c₂.updateWork ∧ c₁.checkWork ≤ c₂.checkWork ∧ c₁.proofBytes ≤ c₂.proofBytes ∧
  c₁.delay ≤ c₂.delay ∧ c₁.changedAnswers ≤ c₂.changedAnswers ∧
  c₁.provisionalLoss ≤ c₂.provisionalLoss

theorem scalarCost_mono_of_paretoLe (W : CostWeights) {c₁ c₂ : PolicyCostVector}
    (h : paretoLe c₁ c₂) : scalarCost W c₁ ≤ scalarCost W c₂ := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  unfold scalarCost
  have m1 := Nat.mul_le_mul_left W.wPeak h1
  have m2 := Nat.mul_le_mul_left W.wBitTime h2
  have m3 := Nat.mul_le_mul_left W.wRead h3
  have m4 := Nat.mul_le_mul_left W.wUpdate h4
  have m5 := Nat.mul_le_mul_left W.wCheck h5
  have m6 := Nat.mul_le_mul_left W.wProof h6
  have m7 := Nat.mul_le_mul_left W.wDelay h7
  have m8 := Nat.mul_le_mul_left W.wChanged h8
  have m9 := Nat.mul_le_mul_left W.wLoss h9
  omega

/-! ## 2. Causal policies and their meter -/

/-- What a policy says that it pays at one event.  Reads and changed answers are not among this: the meter counts them by
itself. -/
structure Payment where
  updateWork : ℕ := 0
  checkWork : ℕ := 0
  proofBytes : ℕ := 0
  delay : ℕ := 0
  provisionalLoss : ℕ := 0
  deriving DecidableEq, Repr

/-- A causal policy that keeps `m` answers on display.  What it does at an event depends on its memory and this event
alone.  Whatever else it wants to know about the world it has to ask of the archive, one bit at a time.  The display
belongs to those who look at it: the policy cannot read it again. -/
structure CausalPolicy (World : Type uW) (Event : Type uE) (m : ℕ) (B : Fin m → Type uB) where
  Memory : Type uM
  /-- the memory and the display that are prepared before the first event -/
  start : World → Memory × ∀ i, B i
  /-- the number of bits asked of the archive at an event -/
  asks : Memory → Event → ℕ
  /-- the next memory and the next display -/
  step : ∀ (x : Memory) (e : Event), AdaptiveReader World (Memory × ∀ i, B i) (asks x e)
  /-- The number of bits that a memory takes.  The policy says so; whether it is true is a question about its codes, see
  `HasWidth` and `releasingPolicy_prefix_code`. -/
  retained : Memory → ℕ
  pays : Memory → Event → Payment := fun _ _ => {}

namespace CausalPolicy

variable {World : Type uW} {Event : Type uE} {m : ℕ} {B : Fin m → Type uB}
  (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (w : World) (e : ℕ → Event)

/-- The memory and the display after `n` events. -/
def state : ℕ → π.Memory × ∀ i, B i
  | 0 => π.start w
  | n + 1 => (π.step (state n).1 (e n)).eval w

/-- The display after `n` events: the trace of the policy. -/
def view (n : ℕ) : ∀ i, B i := (π.state w e n).2

variable [∀ i, DecidableEq (B i)]

/-- The display is written cell by cell, and every cell that gets another content counts. -/
def rewritten (old new : ∀ i, B i) : ℕ := (List.finRange m).countP fun i => decide (new i ≠ old i)

/-- The meter runs with the policy.  It counts the bits asked of the archive and the cells that are rewritten, and it adds up
the size of the memory after each event and what the policy says that it pays.  What the policy needs while it works on
one event is not counted. -/
def meter : ℕ → PolicyCostVector
  | 0 => ⟨π.retained (π.start w).1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | n + 1 =>
    let sum := meter n
    let here := π.state w e n
    let next := π.state w e (n + 1)
    let paid := π.pays here.1 (e n)
    { peakBits := max sum.peakBits (π.retained next.1)
      bitTime := sum.bitTime + π.retained next.1
      readBits := sum.readBits + π.asks here.1 (e n)
      updateWork := sum.updateWork + paid.updateWork
      checkWork := sum.checkWork + paid.checkWork
      proofBytes := sum.proofBytes + paid.proofBytes
      delay := sum.delay + paid.delay
      changedAnswers := sum.changedAnswers + rewritten here.2 next.2
      provisionalLoss := sum.provisionalLoss + paid.provisionalLoss }

/-- **A policy does not know what comes**: memory, display and cost after `n` events are the same for two futures that
begin with the same `n` events. -/
theorem state_meter_eq_of_agree {e e' : ℕ → Event} {n : ℕ} (agree : ∀ k < n, e k = e' k) :
    π.state w e n = π.state w e' n ∧ π.meter w e n = π.meter w e' n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨sameState, sameMeter⟩ := ih fun k less => agree k (by omega)
    have next : π.state w e (n + 1) = π.state w e' (n + 1) := by
      rw [state, state, sameState, agree n (by omega)]
    refine ⟨next, ?_⟩
    simp only [meter]
    rw [sameMeter, sameState, agree n (by omega), next]

theorem readBits_eq_sum (n : ℕ) : (π.meter w e n).readBits = ∑ k ∈ Finset.range n, π.asks (π.state w e k).1 (e k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem bitTime_eq_sum (n : ℕ) : (π.meter w e n).bitTime = ∑ k ∈ Finset.range n, π.retained (π.state w e (k + 1)).1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem retained_le_peakBits {k n : ℕ} (le : k ≤ n) : π.retained (π.state w e k).1 ≤ (π.meter w e n).peakBits := by
  induction n, le using Nat.le_induction with
  | base => cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  | succ n _ ih => exact ih.trans (le_max_left _ _)

theorem rewritten_eq_hammingDist (old new : ∀ i, B i) : rewritten old new = _root_.hammingDist old new := by
  have same : (Finset.univ.filter fun i => old i ≠ new i) =
      ((List.finRange m).filter fun i => decide (new i ≠ old i)).toFinset := by
    ext i
    simp [ne_comm]
  rw [rewritten, _root_.hammingDist, same, List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _),
    List.countP_eq_length_filter]

/-- **The changed answers of the cost vector are the length of the walk of the display**: the number of answers that
differ between two stages, added up over the stages. -/
theorem changedAnswers_eq_steps (n : ℕ) : (π.meter w e n).changedAnswers = steps (π.view w e) n := by
  induction n with
  | zero => simp [meter, steps]
  | succ n ih =>
    rw [steps, Finset.sum_range_succ, ← steps, ← ih]
    simp only [meter, rewritten_eq_hammingDist]
    rfl

/-- **Counted question by question they are the same**: for each question the stages at which its answer changes. -/
theorem changedAnswers_eq_sum (n : ℕ) :
    (π.meter w e n).changedAnswers =
      ∑ q, ((Finset.range n).filter fun k => π.view w e (k + 1) q ≠ π.view w e k q).card := by
  rw [changedAnswers_eq_steps, steps]
  simp only [_root_.hammingDist, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by simp [ne_comm]

theorem changedAnswers_mono {n n' : ℕ} (le : n ≤ n') :
    (π.meter w e n).changedAnswers ≤ (π.meter w e n').changedAnswers := by
  induction n', le using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih => exact ih.trans (by simp [meter])

end CausalPolicy

/-! ## 3. Licences that may be withdrawn -/

section Licences

variable {n : ℕ}

/-- The answers that are right when these licences are withdrawn: a claim whose licence stands is reachable, and one whose
licence is withdrawn is reachable exactly when it has a fallback. -/
def rightAnswers (fallback : Fin n → Bool) (withdrawn : Finset (Fin n)) (i : Fin n) : Bool :=
  goalReachable (decide (i ∉ withdrawn)) fallback i

/-- A policy for `n` claims.  The world says which claims have a fallback, and an event says whose licences are withdrawn
at present. -/
abbrev LicencePolicy (n : ℕ) := CausalPolicy.{0, 0, 0, uM} (Fin n → Bool) (Finset (Fin n)) n fun _ => Bool

/-- Along the first `H` events the policy shows the right answers, whatever the world is. -/
def LicencePolicy.RightAlong (π : LicencePolicy.{uM} n) (e : ℕ → Finset (Fin n)) (H : ℕ) : Prop :=
  ∀ x, π.view x e 0 = rightAnswers x ∅ ∧ ∀ k < H, π.view x e (k + 1) = rightAnswers x (e k)

/-- **Policies that answer rightly change the same answers.**  They differ only in what they hold and what they read. -/
theorem changedAnswers_eq_of_right {π : LicencePolicy.{uM} n} {π' : LicencePolicy.{uL} n} {e : ℕ → Finset (Fin n)} {H : ℕ}
    (right : π.RightAlong e H) (right' : π'.RightAlong e H) (x : Fin n → Bool) :
    (π.meter x e H).changedAnswers = (π'.meter x e H).changedAnswers := by
  have same (k : ℕ) (le : k ≤ H) : π.view x e k = π'.view x e k := by
    cases k with
    | zero => rw [(right x).1, (right' x).1]
    | succ k => rw [(right x).2 k (by omega), (right' x).2 k (by omega)]
  rw [CausalPolicy.changedAnswers_eq_steps, CausalPolicy.changedAnswers_eq_steps, steps, steps]
  exact Finset.sum_congr rfl fun k inside => by
    have := Finset.mem_range.mp inside
    rw [same k (by omega), same (k + 1) (by omega)]

/-- Ask for the bits at the given places, one after the other, and use what was got. -/
def readAll {Out : Type uM} (use : (Fin n → Bool) → Out) :
    ∀ places : List (Fin n), (Fin n → Bool) → AdaptiveReader (Fin n → Bool) Out places.length
  | [], got => .leaf (use got)
  | i :: places, got =>
    .branch (fun x => x i) (readAll use places (Function.update got i false)) (readAll use places (Function.update got i true))

theorem eval_readAll {Out : Type uM} (use : (Fin n → Bool) → Out) (x : Fin n → Bool) :
    ∀ (places : List (Fin n)) (got : Fin n → Bool),
      (readAll use places got).eval x = use fun i => if i ∈ places then x i else got i
  | [], got => by simp [readAll, AdaptiveReader.eval]
  | i :: places, got => by
    have next (b : Bool) (is : x i = b) : (fun j => if j ∈ places then x j else Function.update got i b j) =
        fun j => if j ∈ i :: places then x j else got j := by
      funext j
      by_cases same : j = i
      · subst same
        simp [is]
      · simp [same]
    rw [readAll, AdaptiveReader.eval]
    cases is : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eval_readAll use x places, next false is]
    · simp only [↓reduceIte]
      rw [eval_readAll use x places, next true is]

/-- The fallbacks that have to be read when only those in `keep` are held. -/
def missing (keep withdrawn : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun i => i ∈ withdrawn ∧ i ∉ keep

theorem length_missing (keep withdrawn : Finset (Fin n)) : (missing keep withdrawn).length = (withdrawn \ keep).card := by
  rw [missing, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

/-- The policy that holds the fallbacks of the claims in `keep` and asks the archive for the others when they are needed. -/
def splitPolicy (keep : Finset (Fin n)) : LicencePolicy.{0} n where
  Memory := {i // i ∈ keep} → Bool
  start x := (fun i => x i, fun _ => true)
  asks _ withdrawn := (missing keep withdrawn).length
  step kept withdrawn := readAll (fun got => (kept, rightAnswers got withdrawn)) (missing keep withdrawn)
    fun i => if inside : i ∈ keep then kept ⟨i, inside⟩ else false
  retained _ := keep.card

theorem state_splitPolicy (keep : Finset (Fin n)) (x : Fin n → Bool) (e : ℕ → Finset (Fin n)) (k : ℕ) :
    ((splitPolicy keep).state x e k).1 = fun i => x i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CausalPolicy.state]
    simp only [splitPolicy] at ih ⊢
    rw [eval_readAll, ih]

theorem rightAlong_splitPolicy (keep : Finset (Fin n)) (e : ℕ → Finset (Fin n)) (H : ℕ) :
    (splitPolicy keep).RightAlong e H := by
  intro x
  refine ⟨by funext i; simp [CausalPolicy.view, CausalPolicy.state, splitPolicy, rightAnswers, goalReachable], fun k _ => ?_⟩
  have kept := state_splitPolicy keep x e k
  rw [CausalPolicy.view, CausalPolicy.state]
  simp only [splitPolicy] at kept ⊢
  rw [eval_readAll, kept]
  funext i
  by_cases out : i ∈ e k
  · by_cases inside : i ∈ keep <;> simp [rightAnswers, goalReachable, missing, out, inside]
  · simp [rightAnswers, goalReachable, out]

/-! ### The cost of a split, claim by claim -/

/-- How often the first `H` events need the fallback of claim `i`. -/
def visits (e : ℕ → Finset (Fin n)) (H : ℕ) (i : Fin n) : ℕ := ((Finset.range H).filter fun k => i ∈ e k).card

/-- **The cost vector of a split policy**, for every weighting: what it holds, what it reads, and the changed answers that
all policies share. -/
theorem scalarCost_splitPolicy (W : CostWeights) (keep : Finset (Fin n)) (x : Fin n → Bool) (e : ℕ → Finset (Fin n)) (H : ℕ) :
    scalarCost W ((splitPolicy keep).meter x e H) =
      (W.wPeak + H * W.wBitTime) * keep.card + W.wRead * ∑ k ∈ Finset.range H, (e k \ keep).card +
        W.wChanged * ((splitPolicy keep).meter x e H).changedAnswers := by
  have entries (k : ℕ) : ((splitPolicy keep).meter x e k).peakBits = keep.card ∧
      ((splitPolicy keep).meter x e k).bitTime = k * keep.card ∧
      ((splitPolicy keep).meter x e k).readBits = ∑ j ∈ Finset.range k, (e j \ keep).card ∧
      ((splitPolicy keep).meter x e k).updateWork = 0 ∧ ((splitPolicy keep).meter x e k).checkWork = 0 ∧
      ((splitPolicy keep).meter x e k).proofBytes = 0 ∧ ((splitPolicy keep).meter x e k).delay = 0 ∧
      ((splitPolicy keep).meter x e k).provisionalLoss = 0 := by
    induction k with
    | zero => simp [CausalPolicy.meter, splitPolicy]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
      refine ⟨?_, ?_, ?_, h4, h5, h6, h7, h8⟩
      · exact (congrArg (max · keep.card) h1).trans (max_self _)
      · exact (congrArg (· + keep.card) h2).trans (Nat.succ_mul k keep.card).symm
      · rw [Finset.sum_range_succ, ← h3, ← length_missing]
        rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := entries H
  rw [scalarCost, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

theorem sum_card_sdiff_eq (e : ℕ → Finset (Fin n)) (keep : Finset (Fin n)) (H : ℕ) :
    ∑ k ∈ Finset.range H, (e k \ keep).card = ∑ i, if i ∈ keep then 0 else visits e H i := by
  have each (k : ℕ) : (e k \ keep).card = ∑ i, if i ∈ keep then 0 else if i ∈ e k then 1 else 0 := by
    have same : e k \ keep = Finset.univ.filter fun i => i ∉ keep ∧ i ∈ e k := by
      ext i
      simp [and_comm]
    rw [same, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases inside : i ∈ keep <;> simp [inside]
  rw [Finset.sum_congr rfl fun k _ => each k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases inside : i ∈ keep
  · simp [inside]
  · simp only [inside, ↓reduceIte, visits, Finset.card_filter]

/-- The cost of a split is a sum over the claims: a fallback that is held costs its place for the whole time, and one that
is not held costs a read at each visit. -/
theorem scalarCost_splitPolicy_eq_sum (W : CostWeights) (keep : Finset (Fin n)) (x : Fin n → Bool) (e : ℕ → Finset (Fin n))
    (H : ℕ) :
    scalarCost W ((splitPolicy keep).meter x e H) =
      (∑ i, if i ∈ keep then W.wPeak + H * W.wBitTime else W.wRead * visits e H i) +
        W.wChanged * ((splitPolicy keep).meter x e H).changedAnswers := by
  rw [scalarCost_splitPolicy, sum_card_sdiff_eq, Finset.mul_sum]
  congr 1
  have held : (W.wPeak + H * W.wBitTime) * keep.card = ∑ i, if i ∈ keep then W.wPeak + H * W.wBitTime else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [held, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases inside : i ∈ keep <;> simp [inside]

/-- **The best fixed split holds a fallback exactly when its reads would cost at least as much as its place.** -/
theorem best_split (W : CostWeights) (x : Fin n → Bool) (e : ℕ → Finset (Fin n)) (H : ℕ) (keep : Finset (Fin n)) :
    scalarCost W ((splitPolicy (Finset.univ.filter fun i => W.wPeak + H * W.wBitTime ≤ W.wRead * visits e H i)).meter x e H)
      ≤ scalarCost W ((splitPolicy keep).meter x e H) := by
  rw [scalarCost_splitPolicy_eq_sum, scalarCost_splitPolicy_eq_sum,
    changedAnswers_eq_of_right (rightAlong_splitPolicy _ e H) (rightAlong_splitPolicy keep e H) x]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

/-! ### No causal policy of a fixed width does better -/

/-- The memory of the policy fits into `b` bits, and the meter is told no less. -/
structure CausalPolicy.HasWidth {World : Type uW} {Event : Type uE} {m : ℕ} {B : Fin m → Type uB}
    (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (b : ℕ) : Prop where
  few : ∃ code : π.Memory → Fin (2 ^ b), Function.Injective code
  told : ∀ x, b ≤ π.retained x

theorem hasWidth_splitPolicy (keep : Finset (Fin n)) : (splitPolicy keep).HasWidth keep.card where
  few := by
    have size : Fintype.card ({i // i ∈ keep} → Bool) = 2 ^ keep.card := by simp
    exact ⟨Fintype.equivFinOfCardEq size, Equiv.injective _⟩
  told _ := le_rfl

private theorem weight_le (r a d N : ℕ) (few : N ≤ 2 ^ (r + d)) : N * a + N ≤ N * r + 2 ^ (a + d) := by
  rcases Nat.lt_or_ge a r with less | more
  · have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt less)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
    exact this.trans (Nat.le_add_right _ _)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le more
    have grows : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have := Nat.mul_le_mul few grows
    rw [← pow_add, show r + d + t = r + t + d by ring] at this
    nlinarith

/-- **What is not held has to be read.**  A memory of `b` bits was prepared from the `n` hidden bits, and a reader that
depends on it finds out the bits at the withdrawn places.  Then the bits read, added up over all worlds, are at least
`withdrawn.card - b` for each world. -/
theorem two_pow_mul_le_sum_asks {b : ℕ} {Mem Out : Type uM} {code : Mem → Fin (2 ^ b)} (injective : Function.Injective code)
    (held : (Fin n → Bool) → Mem) {asks : Mem → ℕ} (reader : ∀ c, AdaptiveReader (Fin n → Bool) Out (asks c))
    (answers : Out → Fin n → Bool) (withdrawn : Finset (Fin n))
    (right : ∀ x, ∀ i ∈ withdrawn, answers ((reader (held x)).eval x) i = x i) :
    2 ^ n * (withdrawn.card - b) ≤ ∑ x, asks (held x) := by
  classical
  have size : withdrawn.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  -- the worlds that lead to one memory are few
  have few (c : Mem) : (Finset.univ.filter fun x => held x = c).card ≤ 2 ^ (asks c + (n - withdrawn.card)) := by
    have free : Fintype.card ({i // i ∉ withdrawn} → Bool) = 2 ^ (n - withdrawn.card) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
      congr 1
      rw [show (Finset.univ.filter fun i => i ∉ withdrawn) = withdrawnᶜ by ext i; simp, Finset.card_compl, Fintype.card_fin]
    have injection : Set.InjOn (fun x : Fin n → Bool => ((reader c).eval x, fun i : {i // i ∉ withdrawn} => x i))
        (Finset.univ.filter fun x => held x = c : Set (Fin n → Bool)) := by
      intro x hx y hy same
      have hx : held x = c := (Finset.mem_filter.mp hx).2
      have hy : held y = c := (Finset.mem_filter.mp hy).2
      obtain ⟨sameOut, sameFree⟩ := Prod.ext_iff.mp same
      funext i
      by_cases inside : i ∈ withdrawn
      · have rx := right x i inside
        have ry := right y i inside
        rw [hx] at rx
        rw [hy] at ry
        rw [← rx, ← ry]
        exact congrArg (fun o => answers o i) sameOut
      · exact congrFun sameFree ⟨i, inside⟩
    calc (Finset.univ.filter fun x => held x = c).card
        ≤ ((reader c).leaves ×ˢ (Finset.univ : Finset ({i // i ∉ withdrawn} → Bool))).card :=
          Finset.card_le_card_of_injOn _ (fun x _ => Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨AdaptiveReader.eval_mem_leaves _ _, Finset.mem_univ _⟩)) injection
      _ = (reader c).leaves.card * 2 ^ (n - withdrawn.card) := by rw [Finset.card_product, Finset.card_univ, free]
      _ ≤ 2 ^ asks c * 2 ^ (n - withdrawn.card) := Nat.mul_le_mul_right _ (AdaptiveReader.leaves_card_le _)
      _ = _ := (pow_add _ _ _).symm
  rcases Nat.lt_or_ge withdrawn.card b with small | large
  · rw [Nat.sub_eq_zero_of_le small.le, Nat.mul_zero]
    exact Nat.zero_le _
  · -- add up over the codes
    have each (c : Fin (2 ^ b)) :
        (Finset.univ.filter fun x => code (held x) = c).card * (withdrawn.card - b) +
            (Finset.univ.filter fun x => code (held x) = c).card ≤
          (∑ x ∈ Finset.univ.filter fun x => code (held x) = c, asks (held x)) +
            2 ^ (withdrawn.card - b + (n - withdrawn.card)) := by
      rcases (Finset.univ.filter fun x => code (held x) = c).eq_empty_or_nonempty with none | ⟨x₀, inside⟩
      · simp [none]
      · have is : code (held x₀) = c := (Finset.mem_filter.mp inside).2
        have same : (Finset.univ.filter fun x => code (held x) = c) = Finset.univ.filter fun x => held x = held x₀ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← is]
          exact injective.eq_iff
        rw [same, Finset.sum_congr rfl fun x hx => congrArg asks (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul]
        exact weight_le _ _ _ _ (few _)
    have total := Finset.sum_le_sum fun c (_ : c ∈ (Finset.univ : Finset (Fin (2 ^ b)))) => each c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_fiberwise, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_add] at total
    have all : ∑ c : Fin (2 ^ b), (Finset.univ.filter fun x : Fin n → Bool => code (held x) = c).card = 2 ^ n := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    rw [all, show b + (withdrawn.card - b + (n - withdrawn.card)) = n by omega] at total
    omega

/-- For a policy of width `b` that answers rightly, the bits read, added up over all worlds. -/
theorem sum_readBits_ge {b : ℕ} {π : LicencePolicy.{uM} n} (width : π.HasWidth b) {e : ℕ → Finset (Fin n)} {H : ℕ}
    (right : π.RightAlong e H) :
    2 ^ n * ∑ k ∈ Finset.range H, ((e k).card - b) ≤ ∑ x, (π.meter x e H).readBits := by
  obtain ⟨code, injective⟩ := width.few
  simp only [CausalPolicy.readBits_eq_sum]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun k inside => ?_
  refine two_pow_mul_le_sum_asks injective (fun x => (π.state x e k).1) (fun c => π.step c (e k)) (fun o => o.2) (e k)
    fun x i out => ?_
  have shown := congrFun ((right x).2 k (Finset.mem_range.mp inside)) i
  simpa [CausalPolicy.view, CausalPolicy.state, rightAnswers, goalReachable, out] using shown

/-! ### Licences withdrawn all at once -/

/-- What it costs to hold `b` of `n` bits for `H` events, of which `W` need all `n` bits.  A bit that is held costs `cP` once
and `cS` at each event, and a bit that is not held costs `cR` whenever it is needed. -/
def splitPolicyCost (n H W cP cS cR b : ℕ) : ℕ :=
  (cP + H * cS) * b + W * cR * (n - b)

/-- The cost is affine in the number of bits held, so it is least at one of the ends: to hold all `n` bits is at least as good
as any other number when a bit costs no more to hold than to read, and to hold none is when it costs no less. -/
theorem repeated_split_optimal (n H W cP cS cR : ℕ) :
    (cP + H * cS ≤ W * cR → ∀ b ≤ n, splitPolicyCost n H W cP cS cR n ≤ splitPolicyCost n H W cP cS cR b) ∧
    (W * cR ≤ cP + H * cS → ∀ b ≤ n, splitPolicyCost n H W cP cS cR 0 ≤ splitPolicyCost n H W cP cS cR b) := by
  constructor
  · intro hle b hbn
    unfold splitPolicyCost
    have hdiff : n = b + (n - b) := (Nat.add_sub_of_le hbn).symm
    have h1 : (cP + H * cS) * (n - b) ≤ W * cR * (n - b) := Nat.mul_le_mul_right (n - b) hle
    calc (cP + H * cS) * n + W * cR * (n - n)
        = (cP + H * cS) * b + (cP + H * cS) * (n - b) := by
            rw [Nat.sub_self, mul_zero, add_zero]; conv_lhs => rw [hdiff]; rw [Nat.mul_add]
      _ ≤ (cP + H * cS) * b + W * cR * (n - b) := Nat.add_le_add_left h1 _
  · intro hle b hbn
    unfold splitPolicyCost
    have hdiff : n = b + (n - b) := (Nat.add_sub_of_le hbn).symm
    have h1 : W * cR * b ≤ (cP + H * cS) * b := Nat.mul_le_mul_right b hle
    calc (cP + H * cS) * 0 + W * cR * (n - 0)
        = W * cR * b + W * cR * (n - b) := by
            rw [mul_zero, zero_add, Nat.sub_zero]; conv_lhs => rw [hdiff]; rw [Nat.mul_add]
      _ ≤ (cP + H * cS) * b + W * cR * (n - b) := Nat.add_le_add_right h1 _

/-- The stream on which all licences are withdrawn at the stages that `stage` names, and none at the others. -/
def allWithdrawnAt (stage : ℕ → Bool) (k : ℕ) : Finset (Fin n) := if stage k then Finset.univ else ∅

/-- The number of withdrawals among the first `H` events. -/
def withdrawals (stage : ℕ → Bool) (H : ℕ) : ℕ := ((Finset.range H).filter fun k => stage k = true).card

theorem visits_allWithdrawnAt (stage : ℕ → Bool) (H : ℕ) (i : Fin n) : visits (allWithdrawnAt stage) H i = withdrawals stage H := by
  rw [visits, withdrawals]
  congr 1
  refine Finset.filter_congr fun k _ => ?_
  cases is : stage k <;> simp [allWithdrawnAt, is]

/-- On such a stream the cost of a split depends on the number of fallbacks that it holds. -/
theorem scalarCost_splitPolicy_allWithdrawnAt (W : CostWeights) (keep : Finset (Fin n)) (x : Fin n → Bool) (stage : ℕ → Bool) (H : ℕ) :
    scalarCost W ((splitPolicy keep).meter x (allWithdrawnAt stage) H) =
      splitPolicyCost n H (withdrawals stage H) W.wPeak W.wBitTime W.wRead keep.card +
        W.wChanged * ((splitPolicy keep).meter x (allWithdrawnAt stage) H).changedAnswers := by
  rw [scalarCost_splitPolicy, splitPolicyCost]
  congr 2
  have each (k : ℕ) : ((allWithdrawnAt stage k : Finset (Fin n)) \ keep).card = if stage k = true then n - keep.card else 0 := by
    cases is : stage k
    · simp [allWithdrawnAt, is]
    · simp [allWithdrawnAt, is, ← Finset.compl_eq_univ_sdiff, Finset.card_compl]
  rw [Finset.sum_congr rfl fun k _ => each k, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, withdrawals]
  ring

/-- **One fixed split is best among all causal policies of a fixed width.**  When the licences are withdrawn all at once,
either to hold every fallback or to hold none costs no more, added up over all worlds, than any policy that answers rightly and
whose memory has a width.  It does not matter what this width is, how the policy codes its memory, what it asks of the
archive, and which prices the entries have. -/
theorem fixed_split_optimal (W : CostWeights) (stage : ℕ → Bool) (H : ℕ) :
    ∃ keep : Finset (Fin n), ∀ (b : ℕ) (π : LicencePolicy.{uM} n), π.HasWidth b → π.RightAlong (allWithdrawnAt stage) H →
      ∑ x, scalarCost W ((splitPolicy keep).meter x (allWithdrawnAt stage) H) ≤
        ∑ x, scalarCost W (π.meter x (allWithdrawnAt stage) H) := by
  refine ⟨if W.wPeak + H * W.wBitTime ≤ W.wRead * withdrawals stage H then Finset.univ else ∅, fun b π width right => ?_⟩
  -- what the split pays for memory and reads, against what a memory of `b` bits and the average reads cost
  have least : (∑ i : Fin n, if i ∈ (if W.wPeak + H * W.wBitTime ≤ W.wRead * withdrawals stage H then Finset.univ else ∅)
      then W.wPeak + H * W.wBitTime else W.wRead * visits (allWithdrawnAt stage) H i) ≤
        (W.wPeak + H * W.wBitTime) * b + W.wRead * (withdrawals stage H * (n - b)) := by
    simp only [visits_allWithdrawnAt]
    have all : n ≤ b + (n - b) := by omega
    split_ifs with cheap
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc n * (W.wPeak + H * W.wBitTime) ≤ (b + (n - b)) * (W.wPeak + H * W.wBitTime) := Nat.mul_le_mul_right _ all
        _ = (W.wPeak + H * W.wBitTime) * b + (n - b) * (W.wPeak + H * W.wBitTime) := by ring
        _ ≤ (W.wPeak + H * W.wBitTime) * b + (n - b) * (W.wRead * withdrawals stage H) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ cheap) _
        _ = _ := by ring
    · simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc n * (W.wRead * withdrawals stage H) ≤ (b + (n - b)) * (W.wRead * withdrawals stage H) := Nat.mul_le_mul_right _ all
        _ = b * (W.wRead * withdrawals stage H) + (n - b) * (W.wRead * withdrawals stage H) := by ring
        _ ≤ b * (W.wPeak + H * W.wBitTime) + (n - b) * (W.wRead * withdrawals stage H) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (not_le.mp cheap).le) _
        _ = _ := by ring
  -- what the policy pays in one world
  have pays (x : Fin n → Bool) : (W.wPeak + H * W.wBitTime) * b + W.wRead * (π.meter x (allWithdrawnAt stage) H).readBits +
      W.wChanged * (π.meter x (allWithdrawnAt stage) H).changedAnswers ≤ scalarCost W (π.meter x (allWithdrawnAt stage) H) := by
    have peak := Nat.mul_le_mul_left W.wPeak ((width.told _).trans
      (π.retained_le_peakBits x (allWithdrawnAt stage) (Nat.zero_le H)))
    have time : H * b ≤ (π.meter x (allWithdrawnAt stage) H).bitTime := by
      rw [CausalPolicy.bitTime_eq_sum]
      calc H * b = ∑ _k ∈ Finset.range H, b := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => width.told _
    have time := Nat.mul_le_mul_left W.wBitTime time
    have parts : (W.wPeak + H * W.wBitTime) * b = W.wPeak * b + W.wBitTime * (H * b) := by ring
    rw [scalarCost]
    omega
  -- the reads, added up over all worlds
  have reads : 2 ^ n * (withdrawals stage H * (n - b)) ≤ ∑ x, (π.meter x (allWithdrawnAt stage) H).readBits := by
    refine le_of_eq_of_le (congrArg _ ?_) (sum_readBits_ge width right)
    rw [withdrawals, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases is : stage k <;> simp [allWithdrawnAt, is]
  have worlds : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  calc ∑ x, scalarCost W ((splitPolicy _).meter x (allWithdrawnAt stage) H)
      ≤ ∑ x, ((W.wPeak + H * W.wBitTime) * b + W.wRead * (withdrawals stage H * (n - b)) +
          W.wChanged * (π.meter x (allWithdrawnAt stage) H).changedAnswers) := Finset.sum_le_sum fun x _ => by
        rw [scalarCost_splitPolicy_eq_sum, changedAnswers_eq_of_right (rightAlong_splitPolicy _ _ H) right x]
        exact Nat.add_le_add_right least _
    _ ≤ ∑ x, ((W.wPeak + H * W.wBitTime) * b + W.wRead * (π.meter x (allWithdrawnAt stage) H).readBits +
          W.wChanged * (π.meter x (allWithdrawnAt stage) H).changedAnswers) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, worlds, smul_eq_mul, ← Finset.mul_sum]
        have := Nat.mul_le_mul_left W.wRead reads
        rw [show W.wRead * (2 ^ n * (withdrawals stage H * (n - b))) =
          2 ^ n * (W.wRead * (withdrawals stage H * (n - b))) by ring] at this
        omega
    _ ≤ _ := Finset.sum_le_sum fun x _ => pays x

/-- So no such policy is better in every world. -/
theorem fixed_split_not_beaten (W : CostWeights) (stage : ℕ → Bool) (H : ℕ) :
    ∃ keep : Finset (Fin n), ∀ (b : ℕ) (π : LicencePolicy.{uM} n), π.HasWidth b → π.RightAlong (allWithdrawnAt stage) H →
      ∃ x, scalarCost W ((splitPolicy keep).meter x (allWithdrawnAt stage) H) ≤
        scalarCost W (π.meter x (allWithdrawnAt stage) H) := by
  obtain ⟨keep, best⟩ := fixed_split_optimal (n := n) W stage H
  refine ⟨keep, fun b π width right => ?_⟩
  obtain ⟨x, _, less⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (best b π width right)
  exact ⟨x, less⟩

/-! ### Beyond a fixed width -/

/-- The policy that holds all fallbacks as long as they are needed.  At the first event that withdraws nothing it lets them
go, and from then on it asks the archive.  One more bit says which of the two it does. -/
def releasingPolicy (n : ℕ) : LicencePolicy.{0} n where
  Memory := Option (Fin n → Bool)
  start x := (some x, fun _ => true)
  asks held withdrawn := match held with
    | some _ => 0
    | none => (missing ∅ withdrawn).length
  step held withdrawn := match held with
    | some x => .leaf (if withdrawn = ∅ then none else some x, rightAnswers x withdrawn)
    | none => readAll (fun got => (none, rightAnswers got withdrawn)) (missing ∅ withdrawn) fun _ => false
  retained held := match held with
    | some _ => n + 1
    | none => 1

/-- Its bits are counted honestly: there is a way to write its memories down in as many bits, so that none begins like
another. -/
theorem releasingPolicy_prefix_code (n : ℕ) : ∃ code : (releasingPolicy n).Memory → List Bool,
    (∀ held, (code held).length = (releasingPolicy n).retained held) ∧ ∀ held held', code held <+: code held' → held = held' := by
  refine ⟨fun held => match held with
    | some x => true :: List.ofFn x
    | none => [false], fun held => ?_, fun held held' starts => ?_⟩
  · cases held <;> simp [releasingPolicy]
  · cases held with
    | none => cases held' with
      | none => rfl
      | some y => simp at starts
    | some x => cases held' with
      | none => simp at starts
      | some y =>
        have same := (List.cons_prefix_cons.mp starts).2.eq_of_length (by simp)
        exact congrArg some (List.ofFn_injective same)

theorem rightAlong_releasingPolicy (e : ℕ → Finset (Fin n)) (H : ℕ) : (releasingPolicy n).RightAlong e H := by
  intro x
  have held (k : ℕ) : ((releasingPolicy n).state x e k).1 = some x ∨ ((releasingPolicy n).state x e k).1 = none := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [CausalPolicy.state]
      rcases ih with is | is <;> rw [is]
      · by_cases calm : e k = ∅ <;> simp [releasingPolicy, AdaptiveReader.eval, calm]
      · simp only [releasingPolicy]
        rw [eval_readAll]
        exact Or.inr rfl
  refine ⟨by funext i; simp [CausalPolicy.view, CausalPolicy.state, releasingPolicy, rightAnswers, goalReachable], fun k _ => ?_⟩
  rw [CausalPolicy.view, CausalPolicy.state]
  rcases held k with is | is <;> rw [is]
  · rfl
  · simp only [releasingPolicy]
    rw [eval_readAll]
    funext i
    by_cases out : i ∈ e k <;> simp [rightAnswers, goalReachable, missing, out]

/-- When all licences are withdrawn at each of the first `a` events and never again, it holds the fallbacks for `a` events
and reads nothing. -/
theorem releasingPolicy_entries (some_claim : 0 < n) (x : Fin n → Bool) (a c : ℕ) :
    ((releasingPolicy n).meter x (allWithdrawnAt fun k => decide (k < a)) (a + c)).bitTime = a * (n + 1) + c ∧
    ((releasingPolicy n).meter x (allWithdrawnAt fun k => decide (k < a)) (a + c)).readBits = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, some_claim⟩⟩
  have held (k : ℕ) : ((releasingPolicy n).state x (allWithdrawnAt fun k => decide (k < a)) k).1 = if k ≤ a then some x else none := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [CausalPolicy.state, ih]
      rcases Nat.lt_trichotomy k a with less | rfl | more
      · rw [ite_eq_left less.le, ite_eq_left (Nat.succ_le_of_lt less)]
        simp [releasingPolicy, AdaptiveReader.eval, allWithdrawnAt, less, Finset.univ_nonempty.ne_empty]
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]
        simp [releasingPolicy, AdaptiveReader.eval, allWithdrawnAt]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [releasingPolicy]
        rw [eval_readAll]
  rw [CausalPolicy.bitTime_eq_sum, CausalPolicy.readBits_eq_sum]
  constructor
  · rw [Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_congr rfl fun k inside => by rw [held, ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp inside))]]
      simp [releasingPolicy]
    · rw [Finset.sum_congr rfl fun k _ => by rw [held, ite_eq_right (by omega)]]
      simp [releasingPolicy]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [held]
    split_ifs with early
    · rfl
    · have calm : (allWithdrawnAt (fun k => decide (k < a)) k : Finset (Fin n)) = ∅ := by simp [allWithdrawnAt]; omega
      rw [calm]
      simp [releasingPolicy, missing]

/-- Holding a bit for one event costs one, and asking for a bit costs three. -/
def threefoldReads : CostWeights := ⟨0, 1, 3, 0, 0, 0, 0, 0, 0⟩

/-- **The width has to be fixed for that.**  Eight licences are withdrawn at each of the first ten events and at none of the
next twenty.  Then letting go costs 110, and every fixed split costs 240, in every world. -/
theorem releasing_beats_every_split (x : Fin 8 → Bool) (keep : Finset (Fin 8)) :
    scalarCost threefoldReads ((releasingPolicy 8).meter x (allWithdrawnAt fun k => decide (k < 10)) (10 + 20)) = 110 ∧
    scalarCost threefoldReads ((splitPolicy keep).meter x (allWithdrawnAt fun k => decide (k < 10)) (10 + 20)) = 240 := by
  obtain ⟨time, reads⟩ := releasingPolicy_entries (n := 8) (by decide) x 10 20
  constructor
  · simp [scalarCost, threefoldReads, time, reads]
  · rw [scalarCost_splitPolicy_eq_sum]
    simp only [visits_allWithdrawnAt]
    have often : withdrawals (fun k => decide (k < 10)) (10 + 20) = 10 := by decide
    simp [often, threefoldReads]

/-! ### Which split wins depends on what comes -/

/-- Holding a bit for one event costs one, and asking for a bit costs two. -/
def twofoldReads : CostWeights := ⟨0, 1, 2, 0, 0, 0, 0, 0, 0⟩

/-- **Three streams, three winners, at the same prices.**  Two claims and ten events, in every world.  When both licences
are withdrawn at every event, holding both fallbacks is strictly better than any other split; when only the first one is, holding
only its fallback is; and when both are withdrawn only once, holding nothing is. -/
theorem three_regimes_strict_winners (x : Fin 2 → Bool) (keep : Finset (Fin 2)) :
    let cost (keep : Finset (Fin 2)) (e : ℕ → Finset (Fin 2)) := scalarCost twofoldReads ((splitPolicy keep).meter x e 10)
    (keep ≠ {0, 1} → cost {0, 1} (fun _ => {0, 1}) < cost keep fun _ => {0, 1}) ∧
    (keep ≠ {0} → cost {0} (fun _ => {0}) < cost keep fun _ => {0}) ∧
    (keep ≠ ∅ → cost ∅ (fun k => if k = 0 then {0, 1} else ∅) < cost keep fun k => if k = 0 then {0, 1} else ∅) := by
  simp only [scalarCost_splitPolicy, twofoldReads, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  revert keep
  decide

/-- **What is cheapest today need not be cheapest for what comes.**  Two streams begin with the same event, so no policy can
tell them apart after it: its memory, its display and its cost are the same.  At this stage holding nothing is strictly
cheaper than holding the fallback.  It stays so on the calm stream, but on the other one it becomes strictly dearer. -/
theorem cheapest_present_suboptimal_future (x : Fin 1 → Bool) :
    let calm : ℕ → Finset (Fin 1) := fun _ => ∅
    let stormy : ℕ → Finset (Fin 1) := fun k => if k = 0 then ∅ else {0}
    let cost (keep : Finset (Fin 1)) (e : ℕ → Finset (Fin 1)) (H : ℕ) :=
      scalarCost twofoldReads ((splitPolicy keep).meter x e H)
    (∀ π : LicencePolicy.{uM} 1, π.state x calm 1 = π.state x stormy 1 ∧ π.meter x calm 1 = π.meter x stormy 1) ∧
    cost ∅ stormy 1 < cost {0} stormy 1 ∧ cost ∅ calm 11 < cost {0} calm 11 ∧ cost {0} stormy 11 < cost ∅ stormy 11 := by
  refine ⟨fun π => π.state_meter_eq_of_agree x fun k early => ?_, ?_⟩
  · obtain rfl : k = 0 := by omega
    rfl
  · simp only [scalarCost_splitPolicy, twofoldReads, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    decide

/-- **Repeated edits.**  The licences are withdrawn and renewed in turn.  Without fallbacks each of the `H` edits changes
all `n` answers, for every policy that answers rightly.  With all fallbacks none of them changes an answer. -/
theorem changedAnswers_alternating {π : LicencePolicy.{uM} n} {H : ℕ}
    (right : π.RightAlong (allWithdrawnAt fun k => decide (k % 2 = 0)) H) :
    (π.meter (fun _ => false) (allWithdrawnAt fun k => decide (k % 2 = 0)) H).changedAnswers = H * n ∧
    (π.meter (fun _ => true) (allWithdrawnAt fun k => decide (k % 2 = 0)) H).changedAnswers = 0 := by
  have view (x : Fin n → Bool) (k : ℕ) (le : k ≤ H) :
      π.view x (allWithdrawnAt fun k => decide (k % 2 = 0)) k = fun i => decide (k % 2 = 0) || x i := by
    cases k with
    | zero => rw [(right x).1]; funext i; simp [rightAnswers, goalReachable]
    | succ k =>
      rw [(right x).2 k (by omega)]
      funext i
      rcases Nat.mod_two_eq_zero_or_one k with even | odd
      · simp [rightAnswers, goalReachable, allWithdrawnAt, even, show (k + 1) % 2 = 1 by omega]
      · simp [rightAnswers, goalReachable, allWithdrawnAt, odd, show (k + 1) % 2 = 0 by omega]
  constructor <;> rw [CausalPolicy.changedAnswers_eq_steps, steps]
  · have each (k : ℕ) (inside : k ∈ Finset.range H) : _root_.hammingDist
        (π.view (fun _ => false) (allWithdrawnAt fun k => decide (k % 2 = 0)) k)
        (π.view (fun _ => false) (allWithdrawnAt fun k => decide (k % 2 = 0)) (k + 1)) = n := by
      have := Finset.mem_range.mp inside
      rw [view _ k (by omega), view _ (k + 1) (by omega), _root_.hammingDist, Finset.filter_true_of_mem, Finset.card_univ,
        Fintype.card_fin]
      intro i _
      rcases Nat.mod_two_eq_zero_or_one k with even | odd
      · simp [even, show (k + 1) % 2 = 1 by omega]
      · simp [odd, show (k + 1) % 2 = 0 by omega]
    rw [Finset.sum_congr rfl each, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · refine Finset.sum_eq_zero fun k inside => ?_
    have := Finset.mem_range.mp inside
    rw [view _ k (by omega), view _ (k + 1) (by omega)]
    simp

end Licences

/-! ## 4. Rent or buy, when nobody knows how long it will last -/

/-!
A threshold policy that rents `k` times and then builds is studied by itself, with the same costs, in
`Mettapedia/InformationTheory/RelationStoreRentOrBuy.lean`.  Here every policy is allowed, and it is shown to be one of them.
-/

section RentOrBuy

variable {World : Type uW} {Event : Type uE} {m : ℕ} {B : Fin m → Type uB}

/-- What a policy spends at the event number `n`: the bits that it reads, and its updates. -/
def CausalPolicy.spends (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (w : World) (e : ℕ → Event) (n : ℕ) : ℕ :=
  π.asks (π.state w e n).1 (e n) + (π.pays (π.state w e n).1 (e n)).updateWork

/-- The policy serves every event either from an index that it owns, and then for nothing, or for the price `r`, or it
builds the index at this event for the price `b`.  What it owns it keeps.  When it builds is up to the policy, and it may
use everything that it has seen. -/
structure CausalPolicy.RentsOrBuys (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (r b : ℕ) where
  owns : π.Memory → Bool
  not_at_first : ∀ w, owns (π.start w).1 = false
  rents : ∀ w e n, owns (π.state w e n).1 = false → owns (π.state w e (n + 1)).1 = false → π.spends w e n = r
  buys : ∀ w e n, owns (π.state w e n).1 = false → owns (π.state w e (n + 1)).1 = true → π.spends w e n = b
  keeps : ∀ w e n, owns (π.state w e n).1 = true → owns (π.state w e (n + 1)).1 = true ∧ π.spends w e n = 0

namespace CausalPolicy.RentsOrBuys

variable [∀ i, DecidableEq (B i)] {π : CausalPolicy.{uW, uE, uB, uM} World Event m B} {r b : ℕ}

/-- What the policy has paid after `n` events, as entries of its cost vector. -/
def paid (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (w : World) (e : ℕ → Event) (n : ℕ) : ℕ :=
  (π.meter w e n).readBits + (π.meter w e n).updateWork

theorem paid_succ (π : CausalPolicy.{uW, uE, uB, uM} World Event m B) (w : World) (e : ℕ → Event) (n : ℕ) :
    paid π w e (n + 1) = paid π w e n + π.spends w e n := by
  simp only [paid, meter, spends]
  omega

/-- **Along every stream such a policy is a threshold policy.**  Up to any stage it either has not built, and has paid `r`
for each event, or there is one event at which it built, after renting for `k` events. -/
theorem paid_eq (game : π.RentsOrBuys r b) (w : World) (e : ℕ → Event) (N : ℕ) :
    (game.owns (π.state w e N).1 = false ∧ ∀ q ≤ N, paid π w e q = q * r) ∨
    (game.owns (π.state w e N).1 = true ∧ ∃ k < N, ∀ q ≤ N, paid π w e q = if q ≤ k then q * r else k * r + b) := by
  induction N with
  | zero =>
    refine Or.inl ⟨game.not_at_first w, fun q le => ?_⟩
    obtain rfl := Nat.le_zero.mp le
    simp [paid, meter]
  | succ N ih =>
    have split {P : ℕ → Prop} (old : ∀ q ≤ N, P q) (new : P (N + 1)) : ∀ q ≤ N + 1, P q := fun q le =>
      (Nat.lt_or_ge q (N + 1)).elim (fun less => old q (by omega)) fun more => (show N + 1 = q by omega) ▸ new
    rcases ih with ⟨free, rented⟩ | ⟨owned, k, less, bought⟩
    · cases now : game.owns (π.state w e (N + 1)).1 with
      | false =>
        refine Or.inl ⟨rfl, split rented ?_⟩
        rw [paid_succ, rented N le_rfl, game.rents w e N free now]
        ring
      | true =>
        refine Or.inr ⟨rfl, N, by omega, split (fun q le => ?_) ?_⟩
        · rw [rented q le, ite_eq_left le]
        · rw [paid_succ, rented N le_rfl, ite_eq_right (by omega)]
          exact congrArg _ (game.buys w e N free now)
    · obtain ⟨still, free⟩ := game.keeps w e N owned
      refine Or.inr ⟨still, k, by omega, split bought ?_⟩
      rw [paid_succ, bought N le_rfl, free, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_zero]

/-- Whoever knows how many events come pays for each of them or builds at once, whatever is cheaper.  This is a bound for
every such policy. -/
theorem opt_le_paid (game : π.RentsOrBuys r b) (w : World) (e : ℕ → Event) (q : ℕ) : min (q * r) b ≤ paid π w e q := by
  rcases game.paid_eq w e q with ⟨_, rented⟩ | ⟨_, k, less, bought⟩
  · rw [rented q le_rfl]
    exact min_le_left _ _
  · rw [bought q le_rfl, ite_eq_right (by omega)]
    exact (min_le_right _ _).trans (Nat.le_add_left _ _)

/-- **No causal policy is safe from an end at the wrong time.**  Whatever it remembers, along every stream there is a stage
at which it has paid twice what is best in hindsight, less one event. -/
theorem two_mul_opt_le_paid_add (game : π.RentsOrBuys r b) (w : World) (e : ℕ → Event) :
    ∃ q ≥ 1, 2 * min (q * r) b ≤ paid π w e q + r := by
  rcases game.paid_eq w e (2 * b + 1) with ⟨_, rented⟩ | ⟨_, k, less, bought⟩
  · refine ⟨2 * b + 1, by omega, ?_⟩
    rw [rented _ le_rfl]
    rcases Nat.eq_zero_or_pos r with rfl | pos
    · simp
    · have := min_le_right ((2 * b + 1) * r) b
      have := Nat.le_mul_of_pos_right (2 * b + 1) pos
      omega
  · refine ⟨k + 1, by omega, ?_⟩
    rw [bought _ (by omega), ite_eq_right (by omega)]
    have := min_le_left ((k + 1) * r) b
    have := min_le_right ((k + 1) * r) b
    have : (k + 1) * r = k * r + r := Nat.succ_mul k r
    omega

/-- The policy that builds after `k` events.  Its memory is the number of the events so far, as long as it owns nothing. -/
def threshold (r b k : ℕ) : CausalPolicy Unit Unit 0 (fun _ => Bool) where
  Memory := Option ℕ
  start _ := (some 0, fun i => i.elim0)
  asks _ _ := 0
  step before _ := .leaf (before.bind fun j => if j < k then some (j + 1) else none, fun i => i.elim0)
  retained before := before.elim 1 fun j => j + 2
  pays before _ := { updateWork := before.elim 0 fun j => if j < k then r else b }

theorem spends_threshold (r b k : ℕ) (w : Unit) (e : ℕ → Unit) (n : ℕ) : (threshold r b k).spends w e n =
    ((threshold r b k).state w e n).1.elim 0 fun j => if j < k then r else b :=
  Nat.zero_add _

/-- It plays by the rules. -/
def thresholdGame (r b k : ℕ) : (threshold r b k).RentsOrBuys r b where
  owns before := before.isNone
  not_at_first _ := rfl
  rents w e n free still := by
    have rule (before : Option ℕ) (free : before.isNone = false)
        (still : (before.bind fun j => if j < k then some (j + 1) else none).isNone = false) :
        (before.elim 0 fun j => if j < k then r else b) = r := by
      cases before with
      | none => simp at free
      | some j => by_cases less : j < k <;> simp_all
    exact (spends_threshold r b k w e n).trans (rule _ free still)
  buys w e n free now := by
    have rule (before : Option ℕ) (free : before.isNone = false)
        (now : (before.bind fun j => if j < k then some (j + 1) else none).isNone = true) :
        (before.elim 0 fun j => if j < k then r else b) = b := by
      cases before with
      | none => simp at free
      | some j => by_cases less : j < k <;> simp_all
    exact (spends_threshold r b k w e n).trans (rule _ free now)
  keeps w e n owned := by
    have rule (before : Option ℕ) (owned : before.isNone = true) :
        (before.bind fun j => if j < k then some (j + 1) else none).isNone = true ∧
          (before.elim 0 fun j => if j < k then r else b) = 0 := by
      cases before with
      | none => simp
      | some j => simp at owned
    exact ⟨(rule _ owned).1, (spends_threshold r b k w e n).trans (rule _ owned).2⟩

/-- **Some causal policy never pays more than twice the best in hindsight**, wherever the stream ends. -/
theorem paid_threshold_le {r : ℕ} (pos : 0 < r) (b : ℕ) (e : ℕ → Unit) (q : ℕ) :
    paid (threshold r b (b / r)) () e q ≤ 2 * min (q * r) b := by
  have both (q : ℕ) : ((threshold r b (b / r)).state () e q).1 = (if q ≤ b / r then some q else none) ∧
      paid (threshold r b (b / r)) () e q = if q ≤ b / r then q * r else b / r * r + b := by
    induction q with
    | zero => simp [state, threshold, paid, meter]
    | succ q ih =>
      obtain ⟨here, sum⟩ := ih
      rw [state, paid_succ, spends, here, sum]
      rcases Nat.lt_trichotomy q (b / r) with less | same | more
      · simp [threshold, AdaptiveReader.eval, less, less.le, Nat.succ_le_of_lt less]
        ring
      · subst same
        simp [threshold, AdaptiveReader.eval]
      · simp [threshold, AdaptiveReader.eval, show ¬ q ≤ b / r by omega, show ¬ q + 1 ≤ b / r by omega]
  rw [(both q).2]
  have rents : b / r * r ≤ b := Nat.div_mul_le_self b r
  split_ifs with early
  · rw [min_eq_left ((Nat.mul_le_mul_right r early).trans rents)]
    omega
  · have enough : b ≤ q * r := (Nat.lt_mul_of_div_lt (not_le.mp early) pos).le
    rw [min_eq_right enough]
    omega

end CausalPolicy.RentsOrBuys

end RentOrBuy

/-! ## 5. The price of definite views -/

section DefiniteViewsBridge

/-! ### Pictures of yes/no answers, and walks through them -/

/-- Parity (XOR of all coordinates) of a Boolean vector `v : Fin m → Bool`. -/
def vecParity : ∀ {m : ℕ}, (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, v => xor (v 0) (vecParity (fun i => v i.succ))

theorem hammingDist_symm {m : ℕ} (u v : Fin m → Bool) : hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

theorem hammingDist_self {m : ℕ} (u : Fin m → Bool) : hammingDist u u = 0 := by
  simp [hammingDist]

theorem hammingDist_cons {m : ℕ} (a b : Bool) (u v : Fin m → Bool) :
    hammingDist (Fin.cons a u) (Fin.cons b v) = (if a ≠ b then 1 else 0) + hammingDist u v := by
  unfold hammingDist
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> omega

theorem hammingDist_pos_of_ne {m : ℕ} {u v : Fin m → Bool} (h : u ≠ v) :
    0 < hammingDist u v := by
  have hex : ∃ i : Fin m, u i ≠ v i := by
    by_contra hall; push Not at hall; exact h (funext hall)
  rcases hex with ⟨i, hi⟩
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

theorem hammingDist_triangle {m : ℕ} (u v w : Fin m → Bool) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  have hsub : (Finset.univ.filter fun i : Fin m => u i ≠ w i) ⊆
      (Finset.univ.filter fun i : Fin m => u i ≠ v i) ∪
      (Finset.univ.filter fun i : Fin m => v i ≠ w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases huv : u i = v i
    · exact Or.inr (huv ▸ hi)
    · exact Or.inl huv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- **Binary reflected Gray code** `grayCode k : Fin (2^k) → (Fin k → Bool)`. -/
def grayCode : ∀ k : ℕ, Fin (2 ^ k) → (Fin k → Bool)
  | 0, _ => fun i => i.elim0
  | k + 1, idx =>
      if h : idx.val < 2 ^ k then
        Fin.cons false (grayCode k ⟨idx.val, h⟩)
      else
        Fin.cons true (grayCode k ⟨2 ^ (k + 1) - 1 - idx.val, by
          have hlt : idx.val < 2 ^ k + 2 ^ k := by simpa [pow_succ, mul_two] using idx.isLt
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
          omega⟩)

theorem grayCode_injective : ∀ k : ℕ, Function.Injective (grayCode k)
  | 0 => fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; simp at ha hb; omega)
  | k + 1 => by
    intro a b hab
    unfold grayCode at hab
    by_cases ha : a.val < 2 ^ k <;> by_cases hb : b.val < 2 ^ k
    · simp only [dite_eq_left ha, dite_eq_left hb] at hab
      have htail : grayCode k ⟨a.val, ha⟩ = grayCode k ⟨b.val, hb⟩ := by
        funext i
        have := congrFun hab i.succ
        simpa using this
      have heq := grayCode_injective k htail
      have hval : a.val = b.val := congrArg (fun x : Fin (2 ^ k) => x.val) heq
      exact Fin.ext hval
    · simp only [dite_eq_left ha, dite_eq_right hb] at hab
      have h0 := congrFun hab 0
      simp at h0
    · simp only [dite_eq_right ha, dite_eq_left hb] at hab
      have h0 := congrFun hab 0
      simp at h0
    · simp only [dite_eq_right ha, dite_eq_right hb] at hab
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      have ha_lt : a.val < 2 ^ k + 2 ^ k := by simpa [hpow] using a.isLt
      have hb_lt : b.val < 2 ^ k + 2 ^ k := by simpa [hpow] using b.isLt
      have htail : grayCode k ⟨2 ^ (k + 1) - 1 - a.val, by omega⟩ =
          grayCode k ⟨2 ^ (k + 1) - 1 - b.val, by omega⟩ := by
        funext i
        have := congrFun hab i.succ
        simpa using this
      have heq := congrArg Fin.val (grayCode_injective k htail)
      dsimp only at heq
      exact Fin.ext (by omega)

theorem grayCode_surjective (k : ℕ) : Function.Surjective (grayCode k) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by simp
  exact (Fintype.bijective_iff_injective_and_card (grayCode k)).mpr
    ⟨grayCode_injective k, hcard⟩ |>.2

/-- Neighbours in the binary reflected Gray code differ in exactly one place. -/
theorem grayCode_adj_dist_one : ∀ (k j : ℕ) (hj : j + 1 < 2 ^ k),
    hammingDist (grayCode k ⟨j, by omega⟩) (grayCode k ⟨j + 1, hj⟩) = 1
  | 0, j, hj => by simp at hj
  | k + 1, j, hj => by
    unfold grayCode
    dsimp only
    by_cases hlt : j + 1 < 2 ^ k
    · have hj_lt : j < 2 ^ k := by omega
      simp only [dite_eq_left hj_lt, dite_eq_left hlt]
      rw [hammingDist_cons]
      simp [grayCode_adj_dist_one k j hlt]
    · by_cases heq : j + 1 = 2 ^ k
      · have hj_lt : j < 2 ^ k := by omega
        have hj1_nlt : ¬ (j + 1 < 2 ^ k) := by omega
        simp only [dite_eq_left hj_lt, dite_eq_right hj1_nlt]
        rw [hammingDist_cons]
        have hrefl : (⟨2 ^ (k + 1) - 1 - (j + 1), by
            rw [pow_succ, mul_two] at hj ⊢; omega⟩ : Fin (2 ^ k)) = ⟨j, hj_lt⟩ := by
          apply Fin.ext
          dsimp only
          rw [pow_succ, mul_two]
          omega
        rw [hrefl, hammingDist_self]
        simp
      · have hj_nlt : ¬ (j < 2 ^ k) := by omega
        have hj1_nlt : ¬ (j + 1 < 2 ^ k) := by omega
        simp only [dite_eq_right hj_nlt, dite_eq_right hj1_nlt]
        rw [hammingDist_cons]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        let r := 2 ^ (k + 1) - 1 - (j + 1)
        have hr1 : r + 1 < 2 ^ k := by
          simp only [r]; rw [pow_succ, mul_two] at hj ⊢; omega
        have hidx1 : (⟨2 ^ (k + 1) - 1 - j, by
            rw [pow_succ, mul_two] at hj ⊢; omega⟩ : Fin (2 ^ k)) = ⟨r + 1, hr1⟩ := by
          apply Fin.ext; dsimp only [r]; omega
        have hidx2 : (⟨2 ^ (k + 1) - 1 - (j + 1), by
            rw [pow_succ, mul_two] at hj ⊢; omega⟩ : Fin (2 ^ k)) = ⟨r, by omega⟩ := rfl
        rw [hidx1, hidx2, hammingDist_symm]
        exact grayCode_adj_dist_one k r hr1

/-- Two vectors that differ in exactly one place have opposite parities. -/
theorem vecParity_ne_of_hammingDist_one : ∀ {m : ℕ} {u v : Fin m → Bool},
    hammingDist u v = 1 → vecParity u ≠ vecParity v
  | 0, u, v, h => by simp [hammingDist] at h
  | m + 1, u, v, h => by
    have hsplit : hammingDist u v = (if u 0 ≠ v 0 then 1 else 0) +
        hammingDist (fun i : Fin m => u i.succ) (fun i : Fin m => v i.succ) := by
      have hu : u = Fin.cons (u 0) (fun i => u i.succ) := (Fin.cons_self_tail u).symm
      have hv : v = Fin.cons (v 0) (fun i => v i.succ) := (Fin.cons_self_tail v).symm
      conv_lhs => rw [hu, hv]
      exact hammingDist_cons _ _ _ _
    rw [hsplit] at h
    unfold vecParity
    by_cases h0 : u 0 = v 0
    · rw [ite_eq_right (not_not.mpr h0), zero_add] at h
      have htail := vecParity_ne_of_hammingDist_one h
      rw [h0]
      cases hv0 : v 0 <;> cases hpu : vecParity (fun i => u i.succ) <;>
        cases hpv : vecParity (fun i => v i.succ) <;> simp_all
    · rw [ite_eq_left h0] at h
      have htail0 : hammingDist (fun i : Fin m => u i.succ) (fun i : Fin m => v i.succ) = 0 := by omega
      have hteq : (fun i : Fin m => u i.succ) = (fun i : Fin m => v i.succ) := by
        funext i
        by_contra hne
        have hpos : 0 < hammingDist (fun i : Fin m => u i.succ) (fun i : Fin m => v i.succ) :=
          Finset.card_pos.mpr ⟨i, by simp [hne]⟩
        omega
      rw [hteq]
      cases hu0 : u 0 <;> cases hv0 : v 0 <;> cases vecParity (fun i => v i.succ) <;> simp_all

/-- The two unanimous pictures of `m` answers. -/
def unanimitySet (m : ℕ) : Finset (Fin m → Bool) :=
  {fun _ => false, fun _ => true}

/-- The pictures with an even number of yes answers. -/
def evenParitySet (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun v => vecParity v = false

/-- Even-parity Gray walk `evenParityCode k : Fin (2^k) → (Fin (k + 1) → Bool)` obtained by
prepending the parity bit to `grayCode k`. -/
def evenParityCode (k : ℕ) (idx : Fin (2 ^ k)) : Fin (k + 1) → Bool :=
  Fin.cons (vecParity (grayCode k idx)) (grayCode k idx)

theorem evenParityCode_mem (k : ℕ) (idx : Fin (2 ^ k)) :
    evenParityCode k idx ∈ evenParitySet (k + 1) := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [evenParityCode, vecParity]⟩

theorem evenParityCode_injective (k : ℕ) : Function.Injective (evenParityCode k) := by
  intro a b hab
  apply grayCode_injective k
  funext i
  have := congrFun hab i.succ
  simpa [evenParityCode] using this

theorem evenParityCode_card (k : ℕ) : (evenParitySet (k + 1)).card = 2 ^ k := by
  have himg : (Finset.univ : Finset (Fin (2 ^ k))).image (evenParityCode k) = evenParitySet (k + 1) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, evenParitySet, Finset.mem_filter]
    constructor
    · rintro ⟨idx, rfl⟩
      exact (Finset.mem_filter.mp (evenParityCode_mem k idx)).2
    · intro hp
      obtain ⟨idx, hidx⟩ := grayCode_surjective k (fun i => v i.succ)
      refine ⟨idx, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [evenParityCode, Fin.cons_zero, hidx]
        unfold vecParity at hp
        cases hv0 : v 0 <;> cases hpt : vecParity (fun i => v i.succ) <;> simp_all
      · simp only [evenParityCode, Fin.cons_succ, hidx]
  rw [← himg, Finset.card_image_of_injective _ (evenParityCode_injective k), Finset.card_fin]

/-- Neighbours in `evenParityCode k` differ in exactly two places. -/
theorem evenParityCode_adj_dist_two (k j : ℕ) (hj : j + 1 < 2 ^ k) :
    hammingDist (evenParityCode k ⟨j, by omega⟩) (evenParityCode k ⟨j + 1, hj⟩) = 2 := by
  unfold evenParityCode
  rw [hammingDist_cons]
  have hd1 := grayCode_adj_dist_one k j hj
  have hne := vecParity_ne_of_hammingDist_one hd1
  rw [ite_eq_left hne, hd1]

/-- Any two distinct vectors in `evenParitySet m` have Hamming distance `≥ 2`. -/
theorem evenParitySet_min_dist_two {m : ℕ} {u v : Fin m → Bool}
    (hu : u ∈ evenParitySet m) (hv : v ∈ evenParitySet m) (hne : u ≠ v) :
    2 ≤ hammingDist u v := by
  have hpos := hammingDist_pos_of_ne hne
  by_contra hlt
  have hd1 : hammingDist u v = 1 := by omega
  have hpne := vecParity_ne_of_hammingDist_one hd1
  have hpu : vecParity u = false := (Finset.mem_filter.mp hu).2
  have hpv : vecParity v = false := (Finset.mem_filter.mp hv).2
  exact hpne (hpu.trans hpv.symm)

/-! ### Adaptive Elimination Game over Fixed Admissible Set `F` -/

/-- A strategy shows one picture `strat S` for each set `S` of survivors, and the source excludes what is shown, `k` times.
This is the number of answers that change meanwhile. -/
def adaptiveElimFlips {m : ℕ} (strat : Finset (Fin m → Bool) → (Fin m → Bool)) :
    ℕ → Finset (Fin m → Bool) → ℕ
  | 0, _ => 0
  | k + 1, S =>
      let cur := strat S
      let S' := S.erase cur
      let nxt := strat S'
      hammingDist cur nxt + adaptiveElimFlips strat k S'

/-- If every two pictures in `F` differ in at least `d` places and the strategy always shows a survivor, then `k` exclusions
change at least `k * d` answers. -/
theorem hamming_revision_lower_bound {m d : ℕ}
    (F : Finset (Fin m → Bool))
    (hdist : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ hammingDist u v)
    (strat : Finset (Fin m → Bool) → (Fin m → Bool))
    (hlawful : ∀ S : Finset (Fin m → Bool), S.Nonempty → strat S ∈ S) :
    ∀ k : ℕ, ∀ S ⊆ F, S.card = k + 1 → k * d ≤ adaptiveElimFlips strat k S := by
  intro k
  induction k with
  | zero =>
    intro S _ _; simp [adaptiveElimFlips]
  | succ k ih =>
    intro S hSF hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcur : strat S ∈ S := hlawful S hSne
    let S' := S.erase (strat S)
    have hS'card : S'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hcur, hcard]; omega
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hnxt : strat S' ∈ S' := hlawful S' hS'ne
    have hne : strat S ≠ strat S' := (Finset.mem_erase.mp hnxt).1.symm
    have hstep : d ≤ hammingDist (strat S) (strat S') :=
      hdist _ (hSF hcur) _ (hSF (Finset.erase_subset _ _ hnxt)) hne
    have hrec := ih S' ((Finset.erase_subset _ _).trans hSF) hS'card
    unfold adaptiveElimFlips
    dsimp only
    dsimp only [S'] at hstep hrec
    rw [Nat.succ_mul]
    omega

/-- The length of the walk along `order` that starts at the place `a` and has `len` steps, as far as the order goes. -/
def walkLength {m N : ℕ} (order : Fin N → (Fin m → Bool)) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, len + 1 =>
      if h : a + 1 < N then
        hammingDist (order ⟨a, by omega⟩) (order ⟨a + 1, h⟩) + walkLength order (a + 1) len
      else 0

theorem hammingDist_le_walkLength {m N : ℕ} (order : Fin N → (Fin m → Bool)) :
    ∀ (len a : ℕ) (hb : a + len < N),
      hammingDist (order ⟨a, by omega⟩) (order ⟨a + len, hb⟩) ≤ walkLength order a len
  | 0, a, hb => by simp [hammingDist_self]
  | len + 1, a, hb => by
    unfold walkLength
    have ha1 : a + 1 < N := by omega
    rw [dite_eq_left ha1]
    have htri := hammingDist_triangle (order ⟨a, by omega⟩) (order ⟨a + 1, ha1⟩) (order ⟨a + (len + 1), hb⟩)
    have hrec := hammingDist_le_walkLength order len (a + 1) (by omega)
    have hfin : (⟨a + 1 + len, by omega⟩ : Fin N) = ⟨a + (len + 1), hb⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hfin] at hrec
    omega

theorem walkLength_add {m N : ℕ} (order : Fin N → (Fin m → Bool)) :
    ∀ (len1 len2 a : ℕ), a + len1 + len2 < N →
      walkLength order a (len1 + len2) =
        walkLength order a len1 + walkLength order (a + len1) len2
  | 0, len2, a, _ => by simp [walkLength]
  | len1 + 1, len2, a, h => by
    have ha1 : a + 1 < N := by omega
    have hsucc : len1 + 1 + len2 = (len1 + len2) + 1 := by omega
    rw [hsucc]
    simp only [walkLength, dite_eq_left ha1]
    rw [walkLength_add order len1 len2 (a + 1) (by omega)]
    have heq : a + 1 + len1 = a + (len1 + 1) := by omega
    rw [heq]; omega

theorem walkLength_const_step {m N d : ℕ} (order : Fin N → (Fin m → Bool))
    (hstep : ∀ j (hj : j + 1 < N), hammingDist (order ⟨j, by omega⟩) (order ⟨j + 1, hj⟩) = d) :
    ∀ (len a : ℕ), a + len < N → walkLength order a len = len * d
  | 0, a, _ => by simp [walkLength]
  | len + 1, a, h => by
    have ha1 : a + 1 < N := by omega
    simp only [walkLength, dite_eq_left ha1, hstep a ha1, walkLength_const_step order hstep len (a + 1) (by omega)]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Who holds the earliest survivor of a fixed order only jumps forward along it.  Whatever is excluded, the answers that
change are at most the length of the walk along the order between the first and the last place. -/
theorem monotone_jumps_le_walkLength {m N : ℕ} (order : Fin N → (Fin m → Bool)) :
    ∀ (t : ℕ) (seq : Fin (t + 1) → Fin N),
      (∀ i : Fin t, (seq i.castSucc).val < (seq i.succ).val) →
      (∑ i : Fin t, hammingDist (order (seq i.castSucc)) (order (seq i.succ))) ≤
        walkLength order (seq 0).val ((seq ⟨t, Nat.lt_succ_self t⟩).val - (seq 0).val)
  | 0, seq, _ => by simp [walkLength]
  | t + 1, seq, hmono => by
    rw [Fin.sum_univ_castSucc]
    have hprev := monotone_jumps_le_walkLength order t (fun j => seq j.castSucc)
      (fun i => hmono i.castSucc)
    have hlast_lt : (seq ⟨t, by omega⟩).val < (seq ⟨t + 1, by omega⟩).val :=
      hmono ⟨t, Nat.lt_succ_self t⟩
    have h0_le_t : (seq 0).val ≤ (seq ⟨t, by omega⟩).val := by
      clear hprev hlast_lt
      induction t with
      | zero => exact le_rfl
      | succ t ih =>
        have hlt := hmono ⟨t, by omega⟩
        have := ih (fun j => seq j.castSucc) (fun i => hmono i.castSucc)
        exact le_trans this (Nat.le_of_lt hlt)
    have hlast_step : hammingDist (order (seq ⟨t, by omega⟩)) (order (seq ⟨t + 1, by omega⟩)) ≤
        walkLength order (seq ⟨t, by omega⟩).val
          ((seq ⟨t + 1, by omega⟩).val - (seq ⟨t, by omega⟩).val) := by
      have hb : (seq ⟨t, by omega⟩).val + ((seq ⟨t + 1, by omega⟩).val - (seq ⟨t, by omega⟩).val) < N := by
        have := (seq ⟨t + 1, by omega⟩).isLt; omega
      have h := hammingDist_le_walkLength order
        ((seq ⟨t + 1, by omega⟩).val - (seq ⟨t, by omega⟩).val) (seq ⟨t, by omega⟩).val hb
      have hfin : (⟨(seq ⟨t, by omega⟩).val + ((seq ⟨t + 1, by omega⟩).val - (seq ⟨t, by omega⟩).val), hb⟩ : Fin N) =
          seq ⟨t + 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hfin] at h
      exact h
    have hsplit : (seq ⟨t + 1, by omega⟩).val - (seq 0).val =
        ((seq ⟨t, by omega⟩).val - (seq 0).val) +
        ((seq ⟨t + 1, by omega⟩).val - (seq ⟨t, by omega⟩).val) := by omega
    rw [hsplit, walkLength_add order _ _ (seq 0).val (by
        have := (seq ⟨t + 1, by omega⟩).isLt; omega)]
    have hbase : (seq 0).val + ((seq ⟨t, by omega⟩).val - (seq 0).val) = (seq ⟨t, by omega⟩).val := by omega
    rw [hbase]
    exact Nat.add_le_add hprev hlast_step

theorem vecParity_allFalse : ∀ m : ℕ, vecParity (fun _ : Fin m => false) = false
  | 0 => rfl
  | m + 1 => by simp [vecParity, vecParity_allFalse m]

/-- Indecomposability: a set `F ⊆ (Fin m → Bool)` is a nontrivial product if there is a proper
nonempty subset `A ⊂ Fin m` such that combining the `A`-part of any `u ∈ F` with the
`Aᶜ`-part of any `v ∈ F` stays in `F`. -/
def IsProductSet {m : ℕ} (F : Finset (Fin m → Bool)) : Prop :=
  ∃ A : Finset (Fin m), A.Nonempty ∧ A ≠ Finset.univ ∧
    ∀ u ∈ F, ∀ v ∈ F, (fun i => if i ∈ A then u i else v i) ∈ F

/-- **Unanimity against an even number of yes answers.**  Neither set of pictures is a product, and the second leaves the
answers free on every proper part of the questions.  A strategy that looks at the survivors changes at least `m` answers on
the first set when what it shows is excluded, and at least `2 ^ m - 2` on the second when this happens `2 ^ (m - 1) - 1`
times.  Beside these bounds stand walks of the same length: from all no to all yes, and along the reflected Gray code with a
parity bit.  That the numbers are exact for all agents is `exactPrice_unanimous` and `exactPrice_even` below. -/
theorem unanimity_vs_evenParity_exact {m : ℕ} (hm : 2 ≤ m) :
    -- 1. Both are indecomposable
    ¬ IsProductSet (unanimitySet m) ∧
    ¬ IsProductSet (evenParitySet m) ∧
    -- 2. Even parity has complete local freedom on EVERY proper subset S ⊂ Fin m
    (∀ (S : Finset (Fin m)), S ≠ Finset.univ → ∀ (localAssign : Fin m → Bool),
      ∃ v ∈ evenParitySet m, ∀ i ∈ S, v i = localAssign i) ∧
    -- 3. Unanimity exact lower bound = m and matching upper bound = m (1 view switch)
    ((unanimitySet m).card = 2 ∧
      (∀ strat, (∀ S : Finset (Fin m → Bool), S.Nonempty → strat S ∈ S) →
        m ≤ adaptiveElimFlips strat 1 (unanimitySet m)) ∧
      hammingDist (fun _ : Fin m => false) (fun _ : Fin m => true) = m) ∧
    -- 4. Even parity exact lower bound = 2^m - 2 AND matching Gray-walk upper bound = 2^m - 2!
    ((evenParitySet m).card = 2 ^ (m - 1) ∧
      (∀ strat, (∀ S : Finset (Fin m → Bool), S.Nonempty → strat S ∈ S) →
        2 ^ m - 2 ≤ adaptiveElimFlips strat (2 ^ (m - 1) - 1) (evenParitySet m)) ∧
      walkLength (evenParityCode (m - 1)) 0 (2 ^ (m - 1) - 1) = 2 ^ m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1a. Unanimity is indecomposable
    rintro ⟨A, ⟨i, hiA⟩, hAne, hprod⟩
    have hex : ∃ j : Fin (k + 1), j ∉ A := by
      by_contra hall; push Not at hall
      exact hAne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hjA⟩
    have hmix := hprod (fun _ => false) (by simp [unanimitySet]) (fun _ => true) (by simp [unanimitySet])
    simp only [unanimitySet, Finset.mem_insert, Finset.mem_singleton] at hmix
    rcases hmix with hfalse | htrue
    · have := congrFun hfalse j; simp [hjA] at this
    · have := congrFun htrue i; simp [hiA] at this
  · -- 1b. Even parity is indecomposable
    rintro ⟨A, ⟨i, hiA⟩, hAne, hprod⟩
    have hex : ∃ j : Fin (k + 1), j ∉ A := by
      by_contra hall; push Not at hall
      exact hAne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hjA⟩
    -- Take u = allFalse (even parity), v = flip only i and j (even parity, distance 2!)
    let u : Fin (k + 1) → Bool := fun _ => false
    let v : Fin (k + 1) → Bool := fun x => decide (x = i ∨ x = j)
    have hu : u ∈ evenParitySet (k + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, vecParity_allFalse (k + 1)⟩
    have hij : i ≠ j := fun h => hjA (h ▸ hiA)
    have hv : v ∈ evenParitySet (k + 1) := by
      -- flip `i` first, which makes the parity odd, and then `j`, which makes it even again
      let w : Fin (k + 1) → Bool := fun x => decide (x = i)
      have hduw : hammingDist u w = 1 := by
        unfold hammingDist
        have heq : (Finset.univ.filter fun x : Fin (k + 1) => u x ≠ w x) = {i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, w]
          by_cases hx : x = i <;> simp [hx]
        rw [heq, Finset.card_singleton]
      have hdwv : hammingDist w v = 1 := by
        unfold hammingDist
        have heq : (Finset.univ.filter fun x : Fin (k + 1) => w x ≠ v x) = {j} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w, v]
          by_cases hxi : x = i <;> by_cases hxj : x = j <;> simp_all
        rw [heq, Finset.card_singleton]
      have hpu : vecParity u = false := (Finset.mem_filter.mp hu).2
      have hpw : vecParity w = true := by
        have hne := vecParity_ne_of_hammingDist_one hduw
        rw [hpu] at hne; cases hp : vecParity w <;> simp_all
      have hpv : vecParity v = false := by
        have hne := vecParity_ne_of_hammingDist_one hdwv
        rw [hpw] at hne; cases hp : vecParity v <;> simp_all
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩
    -- `u` on `A` and `v` elsewhere differs from `u` only at `j`, so its parity is odd
    have hmix := hprod u hu v hv
    let z : Fin (k + 1) → Bool := fun x => if x ∈ A then u x else v x
    have hduz : hammingDist u z = 1 := by
      unfold hammingDist
      have heq : (Finset.univ.filter fun x : Fin (k + 1) => u x ≠ z x) = {j} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, u, z, v]
        by_cases hxA : x ∈ A
        · simp [hxA]; intro hxj; exact hjA (hxj ▸ hxA)
        · simp only [ite_eq_right hxA]
          have hxi : x ≠ i := fun h => hxA (h ▸ hiA)
          by_cases hxj : x = j <;> simp [hxi, hxj]
      rw [heq, Finset.card_singleton]
    have hpne := vecParity_ne_of_hammingDist_one hduz
    have hpu : vecParity u = false := (Finset.mem_filter.mp hu).2
    have hpz : vecParity z = false := (Finset.mem_filter.mp hmix).2
    exact hpne (hpu.trans hpz.symm)
  · -- 2. Complete local freedom on every proper subset S ⊂ Fin (k + 1)
    intro S hSne localAssign
    have hex : ∃ j : Fin (k + 1), j ∉ S := by
      by_contra hall; push Not at hall
      exact hSne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨j, hjS⟩
    by_cases hp : vecParity localAssign = false
    · exact ⟨localAssign, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, fun _ _ => rfl⟩
    · let v : Fin (k + 1) → Bool := fun x => if x = j then !localAssign j else localAssign x
      have hd1 : hammingDist localAssign v = 1 := by
        unfold hammingDist
        have heq : (Finset.univ.filter fun x : Fin (k + 1) => localAssign x ≠ v x) = {j} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v]
          by_cases hxj : x = j <;> simp [hxj]
        rw [heq, Finset.card_singleton]
      have hpv : vecParity v = false := by
        have hne := vecParity_ne_of_hammingDist_one hd1
        cases hp1 : vecParity localAssign <;> cases hp2 : vecParity v <;> simp_all
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, fun i hiS => ?_⟩
      have hij : i ≠ j := fun h => hjS (h ▸ hiS)
      simp [v, hij]
  · -- 3. Unanimity exact price = k + 1
    have hne_ft : (fun _ : Fin (k + 1) => false) ≠ (fun _ : Fin (k + 1) => true) := fun h => by
      have := congrFun h 0; simp at this
    have hcard_u : (unanimitySet (k + 1)).card = 2 := by
      simp [unanimitySet, Finset.card_pair hne_ft]
    have hdist_u : hammingDist (fun _ : Fin (k + 1) => false) (fun _ : Fin (k + 1) => true) = k + 1 := by
      simp [hammingDist]
    refine ⟨hcard_u, ?_, hdist_u⟩
    intro strat hlawful
    have hlb := hamming_revision_lower_bound (d := k + 1) (unanimitySet (k + 1)) (by
      intro u hu v hv huv
      simp only [unanimitySet, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rw [hdist_u]
      · rw [hammingDist_symm, hdist_u]
      · exact absurd rfl huv) strat hlawful 1 (unanimitySet (k + 1)) (Finset.Subset.refl _) hcard_u
    simpa using hlb
  · -- 4. Even parity exact price = 2^(k + 1) - 2
    have hcard_e : (evenParitySet (k + 1)).card = 2 ^ k := evenParityCode_card k
    have hcard_eq : (evenParitySet (k + 1)).card = (2 ^ k - 1) + 1 := by omega
    refine ⟨by simpa using hcard_e, ?_, ?_⟩
    · intro strat hlawful
      have hlb := hamming_revision_lower_bound (d := 2) (evenParitySet (k + 1))
        (fun u hu v hv hne => evenParitySet_min_dist_two hu hv hne)
        strat hlawful (2 ^ k - 1) (evenParitySet (k + 1)) (Finset.Subset.refl _) hcard_eq
      have hmul : (2 ^ k - 1) * 2 = 2 ^ (k + 1) - 2 := by
        rw [pow_succ]; omega
      simpa [hmul] using hlb
    · have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hw := walkLength_const_step (evenParityCode k) (evenParityCode_adj_dist_two k)
        (2 ^ k - 1) 0 (by omega)
      have hgoal : walkLength (evenParityCode (k + 1 - 1)) 0 (2 ^ (k + 1 - 1) - 1) =
          walkLength (evenParityCode k) 0 (2 ^ k - 1) := by
        cases hk1; rfl
      rw [hgoal, hw, pow_succ]
      omega

/-- The Gray walk through the pictures with an even number of yes answers is a shortest walk through them. -/
theorem walkLength_evenParityCode_eq_shortestWalk (k : ℕ) :
    walkLength (evenParityCode k) 0 (2 ^ k - 1) = shortestWalk {p : Fin (k + 1) → Bool | Even (yesCount p)} := by
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [shortestWalk_even, walkLength_const_step (evenParityCode k) (evenParityCode_adj_dist_two k) (2 ^ k - 1) 0 (by omega),
    pow_succ]
  omega

/-- The policy that remembers the survivors, `m` bits for each, and shows what the strategy says. -/
def strategyPolicy {m : ℕ} (strat : Finset (Fin m → Bool) → Fin m → Bool) (F : Finset (Fin m → Bool)) :
    CausalPolicy Unit (Fin m → Bool) m fun _ => Bool where
  Memory := Finset (Fin m → Bool)
  start _ := (F, strat F)
  asks _ _ := 0
  step rest p := .leaf (rest.erase p, strat (rest.erase p))
  retained rest := rest.card * m

/-- What is left after the source has excluded what was shown, `k` times. -/
def remainingAgainst {m : ℕ} (strat : Finset (Fin m → Bool) → Fin m → Bool) (F : Finset (Fin m → Bool)) : ℕ → Finset (Fin m → Bool)
  | 0 => F
  | k + 1 => (remainingAgainst strat F k).erase (strat (remainingAgainst strat F k))

/-- **The game of elimination is played by a policy, and its count is the entry of the cost vector.** -/
theorem changedAnswers_strategyPolicy {m : ℕ} (strat : Finset (Fin m → Bool) → Fin m → Bool) (F : Finset (Fin m → Bool)) (n : ℕ) :
    ((strategyPolicy strat F).meter () (fun k => strat (remainingAgainst strat F k)) n).changedAnswers = adaptiveElimFlips strat n F := by
  have state (k : ℕ) : (strategyPolicy strat F).state () (fun k => strat (remainingAgainst strat F k)) k =
      (remainingAgainst strat F k, strat (remainingAgainst strat F k)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [CausalPolicy.state, ih]; rfl
  have shift (F : Finset (Fin m → Bool)) (k : ℕ) : remainingAgainst strat (F.erase (strat F)) k = remainingAgainst strat F (k + 1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [remainingAgainst, ih]; rfl
  have game (n : ℕ) : ∀ F, adaptiveElimFlips strat n F =
      ∑ k ∈ Finset.range n, _root_.hammingDist (strat (remainingAgainst strat F k)) (strat (remainingAgainst strat F (k + 1))) := by
    induction n with
    | zero => exact fun F => rfl
    | succ n ih =>
      intro F
      rw [Finset.sum_range_succ', adaptiveElimFlips, ih]
      simp only [shift]
      exact Nat.add_comm _ _
  rw [CausalPolicy.changedAnswers_eq_steps, game, steps]
  simp only [CausalPolicy.view, state]

/-- So every strategy that shows a survivor pays for the distances between the pictures, in this entry. -/
theorem le_changedAnswers_strategyPolicy {m d : ℕ} {F : Finset (Fin m → Bool)} (some_picture : F.Nonempty)
    (apart : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ hammingDist u v) {strat : Finset (Fin m → Bool) → Fin m → Bool}
    (survives : ∀ S : Finset (Fin m → Bool), S.Nonempty → strat S ∈ S) :
    (F.card - 1) * d ≤ ((strategyPolicy strat F).meter () (fun k => strat (remainingAgainst strat F k)) (F.card - 1)).changedAnswers := by
  rw [changedAnswers_strategyPolicy]
  exact hamming_revision_lower_bound F apart strat survives _ F (Finset.Subset.refl _) (by have := some_picture.card_pos; omega)

/-! ### Agents -/

/-- An agent that gives a view of all that it was told is the policy that keeps the whole history. `size` says how
many bits a law takes. -/
def ofAgent {Law : Type uL} {A : ℕ → Type uA} (agent : Agent Law A) (m : ℕ) (size : Law → ℕ) :
    CausalPolicy.{0, uL, uA, uL} Unit Law m fun i => A i where
  Memory := List Law
  start _ := ([], beginning m (agent []))
  asks _ _ := 0
  step told law := .leaf (told ++ [law], beginning m (agent (told ++ [law])))
  retained told := (told.map size).sum

theorem state_ofAgent {Law : Type uL} {A : ℕ → Type uA} (agent : Agent Law A) (m : ℕ) (size : Law → ℕ) (L : ℕ → Law)
    (n : ℕ) : (ofAgent agent m size).state () L n = (history L n, beginning m (run agent L n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have next : run agent L (n + 1) = agent (history L n ++ [L n]) := by rw [run, history_succ]
    rw [CausalPolicy.state, ih, next, history_succ]
    rfl

/-- **For an agent that settles the changed answers are the prices of its questions**, once the first `m` answers rest. -/
theorem changedAnswers_ofAgent {Law : Type uL} {A : ℕ → Type uA} [∀ q, DecidableEq (A q)] {agent : Agent Law A} {m : ℕ}
    {size : Law → ℕ} {L : ℕ → Law} {v : ∀ q, A q} (settles : Settles (run agent L) v) :
    ∃ N, ∀ n ≥ N,
      (((ofAgent agent m size).meter () L n).changedAnswers : ℕ∞) = ∑ q ∈ Finset.range m, price (run agent L) q := by
  obtain ⟨N, equal⟩ := exists_sum_prices_eq (run agent L) m fun q _ => settles.price_ne_top q
  refine ⟨N, fun n late => ?_⟩
  have shown : (ofAgent agent m size).view () L = fun n => beginning m (run agent L n) :=
    funext fun n => congrArg Prod.snd (state_ofAgent agent m size L n)
  rw [CausalPolicy.changedAnswers_eq_steps, shown, equal n late]

/-- Sequences of yes/no answers whose first `m` answers form one of the pictures in `P`. -/
abbrev Constrained {m : ℕ} (P : Set (Fin m → Bool)) := {x : ℕ → Bool // beginning (A := fun _ => Bool) m x ∈ P}

/-- `c` is what it costs to answer `m` questions coherently when the answers have to form one of the pictures in `P`, and
the source excludes finitely many answers at a time.  Some agent settles coherently on every source, and at no stage has it
changed more than `c` answers.  And for every agent there is a source on which it has changed at least `c` answers at some
stage, if it settles coherently on it at all. -/
def ExactPrice {m : ℕ} (P : Set (Fin m → Bool)) (size : Exclusion (fun _ => Bool) → ℕ) (c : ℕ) : Prop :=
  (∃ agent : Agent (Exclusion fun _ => Bool) fun _ => Bool, ∀ L,
    Satisfiable (fun (w : Constrained P) => Exclusion.Holds w.val) L →
      (∃ v, Settles (run agent L) v ∧ Coherent (fun (w : Constrained P) => Exclusion.Holds w.val) Subtype.val L v) ∧
      ∀ n, ((ofAgent agent m size).meter () L n).changedAnswers ≤ c) ∧
  ∀ agent : Agent (Exclusion fun _ => Bool) fun _ => Bool, ∃ L,
    Satisfiable (fun (w : Constrained P) => Exclusion.Holds w.val) L ∧
      ∀ v, Settles (run agent L) v → Coherent (fun (w : Constrained P) => Exclusion.Holds w.val) Subtype.val L v →
        ∃ n, c ≤ ((ofAgent agent m size).meter () L n).changedAnswers

/-- **What a bond between answers costs, read off the cost vector**: the length of the shortest walk through the pictures. -/
theorem changedAnswers_exact_price {m : ℕ} {P : Set (Fin m → Bool)} (some_picture : P.Nonempty)
    (size : Exclusion (fun _ => Bool) → ℕ) : ExactPrice P size (shortestWalk P) := by
  have world (p : Fin m → Bool) (inside : p ∈ P) : ∃ w : Constrained P, beginning (A := fun _ => Bool) m w.val = p := by
    have same : beginning (A := fun _ => Bool) m (fun q => if less : q < m then p ⟨q, less⟩ else false) = p :=
      funext fun i => by simp [beginning]
    exact ⟨⟨fun q => if less : q < m then p ⟨q, less⟩ else false, by rw [same]; exact inside⟩, same⟩
  have : Nonempty (Constrained P) := by
    obtain ⟨p, inside⟩ := some_picture
    exact ⟨(world p inside).choose⟩
  have occurring : (Set.range fun w : Constrained P => beginning (A := fun _ => Bool) m w.val) = P :=
    Set.ext fun p => ⟨fun ⟨w, same⟩ => same ▸ w.2, world p⟩
  have complete : LimitsRealized (A := fun _ => Bool) (Subtype.val : Constrained P → ℕ → Bool) := by
    intro v near
    obtain ⟨w, same⟩ := near m
    have : beginning (A := fun _ => Bool) m v = beginning m w.val := funext fun i => (same i i.isLt).symm
    exact ⟨⟨v, this ▸ w.2⟩, rfl⟩
  obtain ⟨⟨agent, good⟩, forced⟩ := exact_price_of_possible (A := fun _ => Bool) (m := m)
    (Sat := fun (w : Constrained P) => Exclusion.Holds w.val) (ask := Subtype.val)
    (Numbering.ofFintype fun _ => Bool) complete
    (fun law w violated => by
      obtain ⟨stage, confirms⟩ := Exclusion.finitelyRefutable law w.val violated
      exact ⟨stage, fun w' same => confirms w'.val same⟩)
    (fun p => Exclusion.first (A := fun _ => Bool) p) (fun _ _ => Iff.rfl) Exclusion.nothing fun _ => trivial
  rw [occurring] at good forced
  refine ⟨⟨agent, fun L satisfiable => ?_⟩, fun agent => ?_⟩
  · obtain ⟨v, settles, coherent, cheap⟩ := good L satisfiable
    refine ⟨⟨v, settles, coherent⟩, fun n => ?_⟩
    obtain ⟨N, equal⟩ := changedAnswers_ofAgent (m := m) (size := size) settles
    have late := equal (max n N) (le_max_right _ _)
    refine (CausalPolicy.changedAnswers_mono _ _ _ (le_max_left n N)).trans ?_
    exact_mod_cast late.trans_le cheap
  · obtain ⟨L, satisfiable, pays⟩ := forced agent
    refine ⟨L, satisfiable, fun v settles coherent => ?_⟩
    obtain ⟨N, equal⟩ := changedAnswers_ofAgent (m := m) (size := size) settles
    exact ⟨N, by exact_mod_cast (pays v settles coherent).trans_eq (equal N le_rfl).symm⟩

/-- Unanimity of `m` answers costs `m` changed answers. -/
theorem exactPrice_unanimous (m : ℕ) (size : Exclusion (fun _ => Bool) → ℕ) :
    ExactPrice {p : Fin m → Bool | ∀ i j, p i = p j} size m := by
  have := changedAnswers_exact_price (P := {p : Fin m → Bool | ∀ i j, p i = p j}) ⟨fun _ => true, fun _ _ => rfl⟩ size
  rwa [shortestWalk_unanimous] at this

/-- An even number of yes answers among `k + 1` costs `2 ^ (k + 1) - 2` changed answers. -/
theorem exactPrice_even (k : ℕ) (size : Exclusion (fun _ => Bool) → ℕ) :
    ExactPrice {p : Fin (k + 1) → Bool | Even (yesCount p)} size (2 ^ (k + 1) - 2) := by
  have := changedAnswers_exact_price (P := {p : Fin (k + 1) → Bool | Even (yesCount p)})
    ⟨fun _ => false, by simp [yesCount]⟩ size
  rwa [shortestWalk_even] at this

end DefiniteViewsBridge

/-! ## 6. Silence -/

section Silence

variable {m : ℕ}

/-- What is left of a set of pictures after some were excluded, one after the other. -/
def survivors (F : Finset (Fin m → Bool)) (out : List (Fin m → Bool)) : Finset (Fin m → Bool) := out.foldl Finset.erase F

theorem mem_survivors {F : Finset (Fin m → Bool)} {out : List (Fin m → Bool)} {p : Fin m → Bool} :
    p ∈ survivors F out ↔ p ∈ F ∧ p ∉ out := by
  induction out generalizing F with
  | nil => simp [survivors]
  | cons q out ih =>
    have := ih (F := F.erase q)
    simp only [survivors, List.foldl_cons] at this ⊢
    rw [this, Finset.mem_erase, List.mem_cons]
    tauto

/-- **Who never takes an answer back has to be silent as long as the survivors disagree.**  Whatever an agent remembers, its
answers are a function of the exclusions that it was told.  Let it keep every answer that it gave, and let it say what the
last picture says when one is left.  Then it has said nothing about a question to which two survivors give different answers. -/
theorem silent_while_undecided {F : Finset (Fin m → Bool)} {answer : List (Fin m → Bool) → Fin m → Option Bool}
    (keeps : ∀ out more i b, answer out i = some b → answer (out ++ more) i = some b)
    (right : ∀ out p, survivors F out = {p} → ∀ i, answer out i = some (p i))
    {out : List (Fin m → Bool)} {u v : Fin m → Bool} (hu : u ∈ survivors F out) (hv : v ∈ survivors F out) {i : Fin m}
    (differ : u i ≠ v i) : answer out i = none := by
  cases said : answer out i with
  | none => rfl
  | some b =>
    exfalso
    obtain ⟨w, left, other⟩ : ∃ w ∈ survivors F out, w i ≠ b := by
      by_cases same : u i = b
      · exact ⟨v, hv, fun same' => differ (same.trans same'.symm)⟩
      · exact ⟨u, hu, same⟩
    let more := ((survivors F out).erase w).toList
    have last : survivors F (out ++ more) = {w} := by
      ext p
      rw [mem_survivors, List.mem_append, Finset.mem_singleton, Finset.mem_toList, Finset.mem_erase, mem_survivors]
      rw [mem_survivors] at left
      constructor
      · rintro ⟨inF, notOut⟩
        by_contra ne
        exact notOut (Or.inr ⟨ne, inF, fun h => notOut (Or.inl h)⟩)
      · rintro rfl
        exact ⟨left.1, fun h => h.elim left.2 fun h => h.1 rfl⟩
    have := (keeps out more i b said).symm.trans (right _ w last i)
    exact other (Option.some.inj this).symm

/-- **The source can make the silence last until one picture is left.**  If two pictures differ on a question, it excludes
the others first, one by one.  Meanwhile nothing is said about this question, at `F.card - 1` stages in all. -/
theorem silence_lasts {F : Finset (Fin m → Bool)} {answer : List (Fin m → Bool) → Fin m → Option Bool}
    (keeps : ∀ out more i b, answer out i = some b → answer (out ++ more) i = some b)
    (right : ∀ out p, survivors F out = {p} → ∀ i, answer out i = some (p i))
    {u v : Fin m → Bool} (hu : u ∈ F) (hv : v ∈ F) {i : Fin m} (differ : u i ≠ v i) :
    ∃ out : List (Fin m → Bool), out.Nodup ∧ (∀ p ∈ out, p ∈ F) ∧ out.length + 1 = F.card - 1 ∧
      ∀ k, answer (out.take k) i = none := by
  have ne : u ≠ v := fun same => differ (congrFun same i)
  have hv' : v ∈ F.erase u := Finset.mem_erase.mpr ⟨ne.symm, hv⟩
  refine ⟨((F.erase u).erase v).toList, Finset.nodup_toList _, fun p inside => ?_, ?_, fun k => ?_⟩
  · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp inside))
  · rw [Finset.length_toList, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu]
    have : 1 < F.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, ne⟩
    omega
  · have stays {w : Fin m → Bool} (inF : w ∈ F) (spared : w ∉ (F.erase u).erase v) :
        w ∈ survivors F (((F.erase u).erase v).toList.take k) :=
      mem_survivors.mpr ⟨inF, fun h => spared (Finset.mem_toList.mp (List.mem_of_mem_take h))⟩
    exact silent_while_undecided keeps right (stays hu (by simp)) (stays hv (by simp)) differ

/-- The pictures that are left after the first `n` events of a stream of exclusions. -/
def remaining (F : Finset (Fin m → Bool)) (e : ℕ → Fin m → Bool) : ℕ → Finset (Fin m → Bool)
  | 0 => F
  | n + 1 => (remaining F e n).erase (e n)

/-- What the last picture says, and nothing as long as there are several. -/
noncomputable def lastWord (F : Finset (Fin m → Bool)) (i : Fin m) : Option Bool :=
  open Classical in if one : ∃ p, F = {p} then some (one.choose i) else none

theorem lastWord_singleton (p : Fin m → Bool) : lastWord {p} = fun i => some (p i) := by
  funext i
  have one : ∃ q, ({p} : Finset (Fin m → Bool)) = {q} := ⟨p, rfl⟩
  have same : one.choose = p := (Finset.singleton_injective one.choose_spec).symm
  rw [lastWord, dite_eq_left one, same]

theorem lastWord_of_two {F : Finset (Fin m → Bool)} (two : 2 ≤ F.card) : lastWord F = fun _ => none := by
  funext i
  rw [lastWord, dite_eq_right]
  rintro ⟨p, rfl⟩
  simp at two

/-- The policy that is silent until one picture is left, and then says what it says.  Its memory is the set of the
pictures that are left, `m` bits for each.  An event that finds several pictures costs one unit of delay. -/
noncomputable def silentPolicy (F : Finset (Fin m → Bool)) : CausalPolicy Unit (Fin m → Bool) m fun _ => Option Bool where
  Memory := Finset (Fin m → Bool)
  start _ := (F, lastWord F)
  asks _ _ := 0
  step rest p := .leaf (rest.erase p, lastWord (rest.erase p))
  retained rest := rest.card * m
  pays rest _ := { delay := if rest.card ≤ 1 then 0 else 1 }

theorem state_silentPolicy (F : Finset (Fin m → Bool)) (e : ℕ → Fin m → Bool) (n : ℕ) :
    (silentPolicy F).state () e n = (remaining F e n, lastWord (remaining F e n)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [CausalPolicy.state, ih]; rfl

/-- The source excludes a picture that is still there as long as there are two, and never the last one. -/
def Eliminates (F : Finset (Fin m → Bool)) (e : ℕ → Fin m → Bool) : Prop :=
  ∀ n, (2 ≤ (remaining F e n).card → e n ∈ remaining F e n) ∧ (remaining F e (n + 1)).Nonempty

variable {F : Finset (Fin m → Bool)} {e : ℕ → Fin m → Bool}

/-- Two pictures or more can be eliminated. -/
theorem exists_eliminates (two : 2 ≤ F.card) : ∃ e, Eliminates F e := by
  classical
  -- exclude next one that is there when there are two, and one that is gone when there is one
  have next (S : Finset (Fin m → Bool)) (some_picture : S.Nonempty) : ∃ p, (2 ≤ S.card → p ∈ S) ∧ (S.erase p).Nonempty := by
    rcases Nat.lt_or_ge S.card 2 with one | more
    · obtain ⟨p, gone⟩ : ∃ p, p ∉ S := by
        obtain ⟨u, _, v, _, ne⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
        by_contra all
        push Not at all
        exact absurd (Finset.one_lt_card.mpr ⟨u, all u, v, all v, ne⟩) (by omega)
      exact ⟨p, fun _ => by omega, by rwa [Finset.erase_eq_of_notMem gone]⟩
    · obtain ⟨p, inside⟩ := some_picture
      exact ⟨p, fun _ => inside, Finset.card_pos.mp (by rw [Finset.card_erase_of_mem inside]; omega)⟩
  choose! pick good using next
  let rest (n : ℕ) : Finset (Fin m → Bool) := (fun S => S.erase (pick S))^[n] F
  have after (n : ℕ) : rest (n + 1) = (rest n).erase (pick (rest n)) := Function.iterate_succ_apply' _ _ _
  have is (n : ℕ) : remaining F (fun n => pick (rest n)) n = rest n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [remaining, ih, after]
  have some_picture (n : ℕ) : (rest n).Nonempty := by
    induction n with
    | zero => exact Finset.card_pos.mp (show 0 < F.card by omega)
    | succ n ih => rw [after]; exact (good _ ih).2
  exact ⟨fun n => pick (rest n), fun n => ⟨by rw [is]; exact (good _ (some_picture n)).1, by rw [is]; exact some_picture _⟩⟩

theorem card_remaining (some_picture : 1 ≤ F.card) (eliminates : Eliminates F e) :
    ∀ n ≤ F.card - 1, (remaining F e n).card = F.card - n
  | 0, _ => rfl
  | n + 1, le => by
    have before := card_remaining some_picture eliminates n (by omega)
    rw [remaining, Finset.card_erase_of_mem ((eliminates n).1 (by omega)), before]
    omega

theorem remaining_subset (n : ℕ) : remaining F e n ⊆ F := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (Finset.erase_subset _ _).trans ih

/-- **Silence has a price, and it is not zero.**  Along every elimination of at least two pictures the silent policy says
nothing at the first `F.card - 1` stages.  From then on it says what the picture says that is left, and this does
not change any more, so no answer is ever taken back.  Its cost vector shows `m` changes, one for each question that is answered
at last, and a delay of `F.card - 1`, which is the number of the stages without an answer. -/
theorem silent_trace (two : 2 ≤ F.card) (eliminates : Eliminates F e) :
    ∃ p ∈ F, (∀ n < F.card - 1, (silentPolicy F).view () e n = fun _ => none) ∧
      (∀ n ≥ F.card - 1, (silentPolicy F).view () e n = fun i => some (p i)) ∧
      ∀ n ≥ F.card - 1, ((silentPolicy F).meter () e n).changedAnswers = m ∧
        ((silentPolicy F).meter () e n).delay = F.card - 1 ∧
        ((Finset.range n).filter fun k => ∃ i, (silentPolicy F).view () e k i = none).card = F.card - 1 := by
  have sizes := card_remaining (by omega) eliminates
  obtain ⟨p, last⟩ := Finset.card_eq_one.mp ((sizes (F.card - 1) le_rfl).trans (by omega))
  have rests (n : ℕ) (late : F.card - 1 ≤ n) : remaining F e n = {p} := by
    induction n, late using Nat.le_induction with
    | base => exact last
    | succ n late ih =>
      have spared := (eliminates n).2
      rw [remaining, ih] at spared ⊢
      exact (Finset.subset_singleton_iff.mp (Finset.erase_subset _ _)).resolve_left spared.ne_empty
  have silent (n : ℕ) (early : n < F.card - 1) : (silentPolicy F).view () e n = fun _ => none := by
    rw [CausalPolicy.view, state_silentPolicy, lastWord_of_two (by rw [sizes n early.le]; omega)]
  have speaks (n : ℕ) (late : F.card - 1 ≤ n) : (silentPolicy F).view () e n = fun i => some (p i) := by
    rw [CausalPolicy.view, state_silentPolicy, rests n late, lastWord_singleton]
  refine ⟨p, remaining_subset _ (last ▸ Finset.mem_singleton_self p), silent, speaks, fun n late => ⟨?_, ?_, ?_⟩⟩
  · -- every question is answered at stage `F.card - 1`, and nothing else changes
    rw [CausalPolicy.changedAnswers_eq_sum]
    have one (q : Fin m) : ((Finset.range n).filter fun k =>
        (silentPolicy F).view () e (k + 1) q ≠ (silentPolicy F).view () e k q) = {F.card - 2} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, changed⟩
        by_contra other
        rcases Nat.lt_or_ge (k + 1) (F.card - 1) with early | late'
        · exact changed (by rw [silent _ early, silent _ (by omega)])
        · exact changed (by rw [speaks _ late', speaks _ (by omega)])
      · rintro rfl
        refine ⟨by omega, ?_⟩
        rw [speaks _ (by omega), silent _ (by omega)]
        simp
    simp only [one, Finset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · have delays (k : ℕ) : ((silentPolicy F).meter () e k).delay = min k (F.card - 1) := by
      induction k with
      | zero => simp [CausalPolicy.meter]
      | succ k ih =>
        have paid : ((silentPolicy F).meter () e (k + 1)).delay = ((silentPolicy F).meter () e k).delay +
            if (remaining F e k).card ≤ 1 then 0 else 1 := by
          have here := congrArg Prod.fst (state_silentPolicy F e k)
          simp only [CausalPolicy.meter]
          rw [here]
          rfl
        rw [paid, ih]
        rcases Nat.lt_or_ge k (F.card - 1) with early | late'
        · rw [ite_eq_right (by rw [sizes k early.le]; omega)]
          omega
        · rw [ite_eq_left (by rw [rests k late']; simp)]
          omega
    rw [delays]
    omega
  · -- two pictures differ somewhere, so there is a question
    obtain ⟨i⟩ : Nonempty (Fin m) := by
      obtain ⟨u, _, v, _, ne⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
      by_contra none
      rw [not_nonempty_iff] at none
      exact ne (funext fun i => none.elim i)
    have stages : ((Finset.range n).filter fun k => ∃ i, (silentPolicy F).view () e k i = none) = Finset.range (F.card - 1) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨_, i, nothing⟩
        by_contra late'
        rw [speaks k (by omega)] at nothing
        simp at nothing
      · exact fun early => ⟨by omega, i, by rw [silent k early]⟩
    rw [stages, Finset.card_range]

/-- What silence costs on `N` pictures, as entries of the cost vector. -/
theorem silent_costs {N : ℕ} (size : F.card = N) (two : 2 ≤ N) (eliminates : Eliminates F e) {n : ℕ} (late : N - 1 ≤ n) :
    ((silentPolicy F).meter () e n).changedAnswers = m ∧ ((silentPolicy F).meter () e n).delay = N - 1 := by
  subst size
  obtain ⟨_, _, _, _, costs⟩ := silent_trace two eliminates
  exact ⟨(costs n late).1, (costs n late).2.1⟩

/-- For an even number of yes answers among `k + 1`, silence changes `k + 1` answers and waits for `2 ^ k - 1` events.
Definite views change up to `2 ^ (k + 1) - 2` answers (`exactPrice_even`) and never wait. -/
theorem silence_on_even {k : ℕ} (some_question : 1 ≤ k) {e : ℕ → Fin (k + 1) → Bool}
    (eliminates : Eliminates (evenParitySet (k + 1)) e) {n : ℕ} (late : 2 ^ k - 1 ≤ n) :
    ((silentPolicy (evenParitySet (k + 1))).meter () e n).changedAnswers = k + 1 ∧
      ((silentPolicy (evenParitySet (k + 1))).meter () e n).delay = 2 ^ k - 1 := by
  have size : (evenParitySet (k + 1)).card = 2 ^ k := evenParityCode_card k
  have two : 2 ≤ 2 ^ k := calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos some_question
  have costs := silent_costs size two eliminates late
  exact costs

end Silence

/-! ## 7. The same edit after two histories that look alike -/

section SameEdit

/-- The signed balance of what stands: how many laws stand that speak for a claim, less those that speak against it.
A law counts once for each step at which it was told. -/
noncomputable def balance (steps : List (Step Bool)) : ℤ :=
  ({told ∈ standingAt steps | told.2 = true}.ncard : ℤ) - ({told ∈ standingAt steps | told.2 = false}.ncard : ℤ)

/-- For and then against. -/
def forThenAgainst : List (Step Bool) := [.tell true, .tell false]

/-- Against and then for. -/
def againstThenFor : List (Step Bool) := [.tell false, .tell true]

theorem standingAt_forThenAgainst : standingAt forThenAgainst = {(1, false), (0, true)} := by
  change standingAt (([] ++ [Step.tell true]) ++ [Step.tell false]) = _
  rw [standingAt_tell, standingAt_tell, standingAt_nil]
  ext ⟨i, b⟩
  simp

theorem standingAt_againstThenFor : standingAt againstThenFor = {(1, true), (0, false)} := by
  change standingAt (([] ++ [Step.tell false]) ++ [Step.tell true]) = _
  rw [standingAt_tell, standingAt_tell, standingAt_nil]
  ext ⟨i, b⟩
  simp

private theorem balance_of {steps : List (Step Bool)} {yes no : Set (ℕ × Bool)}
    (isYes : {told ∈ standingAt steps | told.2 = true} = yes) (isNo : {told ∈ standingAt steps | told.2 = false} = no) :
    balance steps = (yes.ncard : ℤ) - no.ncard := by
  rw [balance, isYes, isNo]

/-- **Two histories that look alike, and one edit that tells them apart.**  The same laws stand after both, one for the
claim and one against it, so the balance is zero.  The same edit, to take back what was told first, leaves a balance of
`-1` after one of them and of `1` after the other. -/
theorem same_edit_separates :
    standing forThenAgainst = standing againstThenFor ∧
    balance forThenAgainst = 0 ∧ balance againstThenFor = 0 ∧
    balance (forThenAgainst ++ [.takeBack 0]) = -1 ∧ balance (againstThenFor ++ [.takeBack 0]) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [standing, standing, standingAt_forThenAgainst, standingAt_againstThenFor]
    ext b
    cases b <;> simp
  · rw [balance_of (yes := {(0, true)}) (no := {(1, false)})]
    · simp
    all_goals rw [standingAt_forThenAgainst]; ext ⟨i, b⟩; cases b <;> simp
  · rw [balance_of (yes := {(1, true)}) (no := {(0, false)})]
    · simp
    all_goals rw [standingAt_againstThenFor]; ext ⟨i, b⟩; cases b <;> simp
  · rw [balance_of (yes := ∅) (no := {(1, false)})]
    · simp
    all_goals rw [standingAt_takeBack, standingAt_forThenAgainst]; ext ⟨i, b⟩; cases b <;> simp
    rintro rfl
    simp
  · rw [balance_of (yes := {(1, true)}) (no := ∅)]
    · simp
    all_goals rw [standingAt_takeBack, standingAt_againstThenFor]; ext ⟨i, b⟩; cases b <;> simp
    rintro rfl
    simp

/-- So what stands at present is not enough to know: nothing computed from it gives the balance after that edit. -/
theorem no_readout_of_standing_after_edit :
    ¬ ∃ guess : Set Bool → ℤ, ∀ steps, balance (steps ++ [.takeBack 0]) = guess (standing steps) := by
  rintro ⟨guess, right⟩
  obtain ⟨alike, _, _, one, other⟩ := same_edit_separates
  have := right forThenAgainst
  rw [alike, ← right againstThenFor, one, other] at this
  exact absurd this (by decide)

open Mettapedia.GSLT.TaskRelativeMemory in
/-- In the words of task-relative memory: the two histories agree for a task that ends now and differ for a task that
allows one more edit. -/
theorem same_edit_at_horizons :
    MooreEquivalent (fun (steps : List (Step Bool)) (edit : Step Bool) => steps ++ [edit])
      (fun (_ : Unit) steps => balance steps) 0 forThenAgainst againstThenFor ∧
    ¬ MooreEquivalent (fun (steps : List (Step Bool)) (edit : Step Bool) => steps ++ [edit])
      (fun (_ : Unit) steps => balance steps) 1 forThenAgainst againstThenFor := by
  obtain ⟨_, now, now', one, other⟩ := same_edit_separates
  refine ⟨(mooreEquivalent_zero _ _).mpr fun _ => now.trans now'.symm, fun alike => ?_⟩
  have := alike [.takeBack 0] le_rfl ()
  simp only [List.foldl_cons, List.foldl_nil] at this
  rw [one, other] at this
  exact absurd this (by decide)

/-- With names in place of positions: two ledgers with the same numbers for and against, one of which holds the item `0`.
To withdraw this item leaves no support in the first and changes nothing in the second. -/
theorem equal_totals_diverge_on_withdrawal :
    let isPos : Fin 3 → Bool := ![true, false, true]
    let L₁ : Finset (Fin 3) := {0, 1}
    let L₂ : Finset (Fin 3) := {2, 1}
    (L₁.filter fun i => isPos i = true).card = (L₂.filter fun i => isPos i = true).card ∧
    (L₁.filter fun i => isPos i = false).card = (L₂.filter fun i => isPos i = false).card ∧
    ((L₁.erase 0).filter fun i => isPos i = true).card = 0 ∧
    ((L₂.erase 0).filter fun i => isPos i = true).card = 1 := by
  decide

end SameEdit

end Mettapedia.Logic.SaturatedModels.RevisableMemory
