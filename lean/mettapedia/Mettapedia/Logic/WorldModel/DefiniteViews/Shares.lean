module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Opponents
public import Mathlib.Analysis.Convex.Combination

/-!
# How the price of a definite view can be shared

Coherent answers to `m` yes/no questions cost `2 ^ m - 1` changes against a source that reacts
(`Opponents`).  This module answers who has to pay them.

An order of importance decides it: the question asked first changes at most once, the next one twice, the
one after it four times, and so on (`exists_agent_ranked`).  Suppose the mind may draw lots for the order,
and the source sees everything, the lots too.  Then `shares_iff` says which lists of average prices are
possible: exactly those in which any `k` questions together carry at least `2 ^ k - 1`.

* `equal_shares`: `m` questions can carry the price in equal parts, `(2 ^ m - 1) / m` each.
* `shares_of_two`: two people answer `a` and `b` questions, and laws may link all their answers.  Then the
  prices `x` and `y` of the two are possible exactly when `x ≥ 2 ^ a - 1`, `y ≥ 2 ^ b - 1` and
  `x + y ≥ 2 ^ (a + b) - 1`.  Who always goes first pays as if alone.  Who always follows pays `2 ^ a` times
  as much as alone.

That the lists with these inequalities are the mixtures of the rearrangements of `1, 2, 4, …`
(`exists_mixture`) is a theorem of R. Rado (1952); in the theory of games it says what the core of a convex
game is (L. S. Shapley 1971).  Without lots, the possible lists with the smallest sum are the numbers of
steps in the single directions of a path through all corners of a cube.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence
open scoped ENNReal NNReal

universe uW uL

/-! ## Mixtures of rearrangements -/

section Mixtures

variable {m : ℕ}

/-- The first element gets the rank `j`, the others share the remaining ranks as `e` says. -/
noncomputable def insertRank (j : Fin (m + 1)) (e : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.cons j fun i => j.succAbove (e i) : Fin (m + 1) → Fin (m + 1)) <|
    Finite.injective_iff_bijective.mp <| Fin.cons_injective_iff.mpr
      ⟨fun ⟨i, same⟩ => Fin.succAbove_ne j (e i) same, Fin.succAbove_right_injective.comp e.injective⟩

@[simp] theorem insertRank_zero (j : Fin (m + 1)) (e : Equiv.Perm (Fin m)) : insertRank j e 0 = j := rfl

@[simp] theorem insertRank_succ (j : Fin (m + 1)) (e : Equiv.Perm (Fin m)) (i : Fin m) :
    insertRank j e i.succ = j.succAbove (e i) := rfl

theorem val_succAbove (j : Fin (m + 1)) (i : Fin m) :
    (j.succAbove i : ℕ) = if (i : ℕ) < j then (i : ℕ) else i + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- The rearrangements of the first `m` terms of a sequence. -/
def rearrangements (m : ℕ) (d : ℕ → ℝ) : Set (Fin m → ℝ) := range fun e : Equiv.Perm (Fin m) => fun q => d (e q)

/-- What holds for all rearrangements with one more element holds for their mixtures. -/
theorem cons_mem_mixture {d d' : ℕ → ℝ} {a : ℝ}
    (each : ∀ e : Equiv.Perm (Fin m), (Fin.cons a fun q => d' (e q) : Fin (m + 1) → ℝ) ∈
      convexHull ℝ (rearrangements (m + 1) d)) {x : Fin m → ℝ} (mixed : x ∈ convexHull ℝ (rearrangements m d')) :
    (Fin.cons a x : Fin (m + 1) → ℝ) ∈ convexHull ℝ (rearrangements (m + 1) d) := by
  have convex : Convex ℝ {y : Fin m → ℝ | (Fin.cons a y : Fin (m + 1) → ℝ) ∈
      convexHull ℝ (rearrangements (m + 1) d)} := by
    intro y hy z hz s t hs ht one
    have split : (Fin.cons a (s • y + t • z) : Fin (m + 1) → ℝ) = s • Fin.cons a y + t • Fin.cons a z := by
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i
      · simp [← add_mul, one]
      · simp
    change (Fin.cons a (s • y + t • z) : Fin (m + 1) → ℝ) ∈ convexHull ℝ (rearrangements (m + 1) d)
    rw [split]
    exact convex_convexHull ℝ (rearrangements (m + 1) d) hy hz hs ht one
  exact convexHull_min (by rintro _ ⟨e, rfl⟩; exact each e) convex mixed

/-- **Rado's theorem.**  If any `k` of the numbers `p` add up to at least the first `k` terms of `d`, then
some mixture of rearrangements of `d` lies below `p`. -/
theorem exists_mixture : ∀ {m : ℕ} (d : ℕ → ℝ) (p : Fin m → ℝ),
    (∀ S : Finset (Fin m), ∑ i ∈ Finset.range S.card, d i ≤ ∑ q ∈ S, p q) →
      ∃ x ∈ convexHull ℝ (rearrangements m d), x ≤ p
  | 0, d, p, _ => ⟨fun q => d (Equiv.refl _ q), subset_convexHull ℝ _ ⟨Equiv.refl _, rfl⟩, fun q => q.elim0⟩
  | m + 1, d, p, enough => by
    have tail (S : Finset (Fin m)) : ∑ i ∈ Finset.range S.card, d i ≤ ∑ q ∈ S, p q.succ := by
      simpa using enough (S.map (Fin.succEmb m))
    have whole (S : Finset (Fin m)) : ∑ i ∈ Finset.range (S.card + 1), d i ≤ p 0 + ∑ q ∈ S, p q.succ := by
      have fresh : (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := by simp
      simpa [Finset.sum_insert fresh, Finset.card_insert_of_notMem fresh] using
        enough (insert 0 (S.map (Fin.succEmb m)))
    have first : d 0 ≤ p 0 := by simpa using enough {0}
    by_cases between : ∃ r < m, d r ≤ p 0 ∧ p 0 < d (r + 1)
    · obtain ⟨r, small, low, high⟩ := between
      -- the first element gets rank `r` or `r + 1`; who gets the other one pays what is left of the two
      let d' : ℕ → ℝ := fun i =>
        if i < r then d i else if i = r then d r + d (r + 1) - p 0 else d (i + 1)
      have partialSums (k : ℕ) : ∑ i ∈ Finset.range k, d' i =
          if k ≤ r then ∑ i ∈ Finset.range k, d i else ∑ i ∈ Finset.range (k + 1), d i - p 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          rcases lt_trichotomy k r with less | rfl | more
          · rw [ite_eq_left less.le, ite_eq_left (Nat.succ_le_of_lt less), Finset.sum_range_succ _ k]
            simp [d', less]
          · rw [ite_eq_left le_rfl, ite_eq_right (by omega), Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k]
            simp only [d', lt_irrefl, ite_false, ite_true]
            ring
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), Finset.sum_range_succ _ (k + 1)]
            simp only [d', ite_eq_right (show ¬ k < r by omega), ite_eq_right (show ¬ k = r by omega)]
            ring
      obtain ⟨x, mixed, below⟩ := exists_mixture d' (fun q => p q.succ) fun S => by
        rw [partialSums]
        split_ifs
        · exact tail S
        · linarith [whole S]
      refine ⟨Fin.cons (p 0) x, cons_mem_mixture (fun e => ?_) mixed, fun i => ?_⟩
      · let near : Fin (m + 1) := ⟨r, by omega⟩
        let next : Fin (m + 1) := ⟨r + 1, by omega⟩
        have gap : 0 < d (r + 1) - d r := by linarith
        let t : ℝ := (p 0 - d r) / (d (r + 1) - d r)
        have t0 : 0 ≤ t := div_nonneg (by linarith) gap.le
        have t1 : t ≤ 1 := (div_le_one gap).mpr (by linarith)
        have mixes : t * (d (r + 1) - d r) = p 0 - d r := div_mul_cancel₀ _ gap.ne'
        have segment := convex_convexHull ℝ (rearrangements (m + 1) d)
          (subset_convexHull ℝ _ ⟨insertRank near e, rfl⟩) (subset_convexHull ℝ _ ⟨insertRank next e, rfl⟩)
          (sub_nonneg.mpr t1) t0 (by ring)
        refine mem_of_eq_of_mem (funext fun i => ?_) segment
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, insertRank_zero, near, next]
          linarith
        · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, insertRank_succ, val_succAbove,
            near, next, d']
          rcases lt_trichotomy (e i : ℕ) r with less | same | more
          · rw [ite_eq_left less, ite_eq_left less, ite_eq_left (by omega)]
            ring
          · rw [ite_eq_right (by omega), ite_eq_left same, ite_eq_right (by omega), ite_eq_left (by omega), same]
            linarith
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            ring
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using below i
    · have climbs : ∀ r ≤ m, d r ≤ p 0 := by
        intro r
        induction r with
        | zero => exact fun _ => first
        | succ r ih =>
          intro le
          by_contra high
          exact between ⟨r, by omega, ih (by omega), not_le.mp high⟩
      obtain ⟨x, mixed, below⟩ := exists_mixture d (fun q => p q.succ) tail
      refine ⟨Fin.cons (d m) x, cons_mem_mixture (fun e => ?_) mixed, fun i => ?_⟩
      · refine subset_convexHull ℝ _ ⟨insertRank (Fin.last m) e, funext fun i => ?_⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp
      · refine Fin.cases ?_ (fun i => ?_) i
        · simpa using climbs m le_rfl
        · simpa using below i

end Mixtures

/-! ## Laws that forbid combinations of answers -/

/-- A law about the answers to yes/no questions: some answers never occur together, or nothing. -/
inductive Never
  | together (questions : Finset ℕ) (answers : ℕ → Bool)
  | nothing

/-- The sequences of answers that satisfy such a law. -/
def Never.Holds (x : ℕ → Bool) : Never → Prop
  | together S p => ∃ q ∈ S, x q ≠ p q
  | nothing => True

/-- Such laws are refuted by finitely many answers. -/
theorem Never.finitelyRefutable (law : Never) :
    FinitelyRefutable (questionObservation (id : (ℕ → Bool) → ℕ → Bool)) fun x => Holds x law := by
  intro x violated
  cases law with
  | nothing => exact absurd trivial violated
  | together S p =>
    refine ⟨S.sup id + 1, fun y same holds => violated ?_⟩
    obtain ⟨q, member, differs⟩ := holds
    have agree := (questionObservation_eq_iff id _ y x).mp same q
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) member))
    exact ⟨q, member, fun equal => differs (agree.trans equal)⟩

/-- The agent settles on a coherent view for every satisfiable source. -/
def Reliable (agent : Agent Never fun _ => Bool) : Prop :=
  ∀ L, Satisfiable Never.Holds L → ∃ v, Settles (run agent L) v ∧ Coherent Never.Holds id L v

/-! ## An order of importance decides who pays -/

/-- **Any order of the questions gives an agent.**  Let question `q` have the place `rank q`.  One agent settles on
every source whose finite parts can be satisfied, on a view that is coherent so far, and changes its answer to
question `q` at most `2 ^ rank q` times. -/
theorem exists_agent_ranked {World : Type uW} {Law : Type uL} (Sat : World → Law → Prop)
    (ask : World → ℕ → Bool) (rank : Equiv.Perm ℕ) :
    ∃ agent : Agent Law fun _ => Bool, ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
      ∃ v, Settles (run agent L) v ∧ CoherentSoFar Sat ask L v ∧
        ∀ q, price (run agent L) q ≤ (2 ^ rank q : ℕ) := by
  obtain ⟨agent, good⟩ := exists_agent Numbering.bool Sat fun w j => ask w (rank.symm j)
  refine ⟨fun laws q => agent laws (rank q), fun L soFar => ?_⟩
  obtain ⟨v, settles, fits, cheap⟩ := good L soFar
  refine ⟨fun q => v (rank q), fun q => settles (rank q), fun n k => ?_, fun q => ?_⟩
  · obtain ⟨w, member, agrees⟩ := fits n ((Finset.range k).sup rank + 1)
    refine ⟨w, member, fun q less => ?_⟩
    simpa using agrees (rank q) (Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_range.mpr less)))
  · have := cheap (rank q)
    simp only [Numbering.bool, Finset.prod_const, Finset.card_range] at this
    change price (run agent L) (rank q) ≤ _
    simpa using this

/-- **Every set of questions has to pay.**  An agent that settles coherently meets, for every set of `k`
questions, a satisfiable source on which its answers to these questions change at least `2 ^ k - 1` times
altogether. -/
theorem exists_source_for_questions (agent : Agent Never fun _ => Bool) (S : Finset ℕ) :
    ∃ L, Satisfiable Never.Holds L ∧ ∀ v, Settles (run agent L) v → Coherent Never.Holds id L v →
      ((2 ^ S.card : ℕ) : ℕ∞) ≤ ∑ q ∈ S, price (run agent L) q + 1 := by
  classical
  let ask : (ℕ → Bool) → ℕ → Bool := fun x j => if h : j < S.card then x (S.equivFin.symm ⟨j, h⟩) else false
  let code (p : Fin S.card → Bool) : ℕ → Bool := fun q => if h : q ∈ S then p (S.equivFin ⟨q, h⟩) else false
  have ask_apply (x : ℕ → Bool) (i : Fin S.card) : ask x i = x (S.equivFin.symm i) := by simp [ask]
  have code_apply (p : Fin S.card → Bool) (i : Fin S.card) : code p (S.equivFin.symm i) = p i := by simp [code]
  obtain ⟨opponent, good⟩ := exists_opponent (A := fun _ => Bool) (Sat := Never.Holds) (ask := ask)
    (m := S.card) (fun p => ⟨code p, funext fun i => (ask_apply _ i).trans (code_apply p i)⟩)
    (fun p => Never.together S (code p)) (fun w p => by
      rw [Ne, funext_iff, not_forall]
      constructor
      · rintro ⟨q, member, differs⟩
        refine ⟨S.equivFin ⟨q, member⟩, fun same => differs ?_⟩
        have here : w q = p (S.equivFin ⟨q, member⟩) := by simpa [beginning, ask_apply] using same
        simpa [code, member] using here
      · rintro ⟨i, differs⟩
        refine ⟨S.equivFin.symm i, (S.equivFin.symm i).2, fun same => differs ?_⟩
        rw [code_apply] at same
        exact (ask_apply w i).trans same) Never.nothing fun _ => trivial
  let part : Agent Never fun _ => Bool := fun laws => ask (agent laws)
  obtain ⟨satisfiable, forced⟩ := good part
  refine ⟨against opponent part, satisfiable, fun v settles coherent => ?_⟩
  have rests : Settles (run part (against opponent part)) (ask v) := by
    intro j
    by_cases small : j < S.card
    · filter_upwards [settles (S.equivFin.symm ⟨j, small⟩)] with n same
      change ask (run agent _ n) j = ask v j
      simp only [ask, small, dite_true, same]
    · exact Eventually.of_forall fun n => by
        change ask (run agent _ n) j = ask v j
        simp [ask, small]
  have fits : Coherent Never.Holds ask (against opponent part) (ask v) :=
    coherent.imp fun w all => ⟨all.1, congrArg ask all.2⟩
  have many := (forced (ask v) rests fits).trans (add_le_add_left (encard_changes_beginning_le _ _) 1)
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    Finset.sum_range] at many
  refine many.trans (add_le_add_left (le_of_eq ?_) 1)
  rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change {n | ask (run agent _ (n + 1)) i ≠ ask (run agent _ n) i}.encard = _
  simp only [ask_apply]
  rfl

/-! ## Drawing lots for the order -/

/-- The average prices `share` of the first `m` questions are possible for a mind that draws lots at the
start.  A lot names one of finitely many reliable agents.  The source knows the lot: it may tell other laws
for every lot. -/
def Affordable {m : ℕ} (share : Fin m → ℝ≥0) : Prop :=
  ∃ (Lot : Type) (_ : Fintype Lot) (chance : Lot → ℝ≥0) (agent : Lot → Agent Never fun _ => Bool),
    ∑ lot, chance lot = 1 ∧ (∀ lot, Reliable (agent lot)) ∧
      ∀ L : Lot → ℕ → Never, (∀ lot, Satisfiable Never.Holds (L lot)) → ∀ q : Fin m,
        ∑ lot, (chance lot : ℝ≥0∞) * (price (run (agent lot) (L lot)) q : ℝ≥0∞) ≤ share q

/-- **How the price can be shared.**  A list of average prices is possible exactly when any `k` of the
questions together carry at least `2 ^ k - 1`. -/
theorem shares_iff {m : ℕ} (share : Fin m → ℝ≥0) :
    Affordable share ↔ ∀ S : Finset (Fin m), (2 : ℝ≥0) ^ S.card ≤ ∑ q ∈ S, share q + 1 := by
  constructor
  · rintro ⟨Lot, _, chance, agent, one, reliable, cheap⟩ S
    choose L satisfiable forced using fun lot =>
      exists_source_for_questions (agent lot) (S.map Fin.valEmbedding)
    have pays (lot : Lot) : (2 : ℝ≥0∞) ^ S.card ≤ ∑ q ∈ S, (price (run (agent lot) (L lot)) q : ℝ≥0∞) + 1 := by
      obtain ⟨v, settles, coherent⟩ := reliable lot (L lot) (satisfiable lot)
      have := ENat.toENNReal_le.mpr (forced lot v settles coherent)
      rw [ENat.toENNReal_add, ← ENat.toENNRealRingHom_apply, map_sum] at this
      simpa using this
    have total : ∑ lot, (chance lot : ℝ≥0∞) = 1 := by exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) one
    have : (2 : ℝ≥0∞) ^ S.card ≤ ∑ q ∈ S, (share q : ℝ≥0∞) + 1 := by
      calc (2 : ℝ≥0∞) ^ S.card = ∑ lot, (chance lot : ℝ≥0∞) * 2 ^ S.card := by
            rw [← Finset.sum_mul, total, one_mul]
        _ ≤ ∑ lot, (chance lot : ℝ≥0∞) * (∑ q ∈ S, (price (run (agent lot) (L lot)) q : ℝ≥0∞) + 1) := by
            gcongr with lot _
            exact pays lot
        _ = ∑ q ∈ S, ∑ lot, (chance lot : ℝ≥0∞) * (price (run (agent lot) (L lot)) q : ℝ≥0∞) + 1 := by
            simp only [mul_add, mul_one, Finset.sum_add_distrib, total, Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ _ := by
            gcongr with q _
            exact cheap L satisfiable q
    exact_mod_cast this
  · intro enough
    obtain ⟨x, mixed, below⟩ := exists_mixture (fun i => (2 : ℝ) ^ i) (fun q => (share q : ℝ)) fun S => by
      have := enough S
      have real : (2 : ℝ) ^ S.card ≤ ∑ q ∈ S, (share q : ℝ) + 1 := by exact_mod_cast this
      rw [geom_sum_eq (by norm_num)]
      linarith
    obtain ⟨Lot, _, chance, list, positive, one, orders, rfl⟩ := mem_convexHull_iff_exists_fintype.mp mixed
    choose order same using orders
    lift chance to Lot → ℝ≥0 using positive
    choose agent good using fun lot => exists_agent_ranked Never.Holds id
      ((order lot).extendDomain (Fin.equivSubtype (n := m)))
    refine ⟨Lot, inferInstance, chance, agent, NNReal.coe_injective ((NNReal.coe_sum _ _).trans one),
      fun lot L satisfiable => ?_, fun L satisfiable q => ?_⟩
    · obtain ⟨v, settles, soFar, _⟩ := good lot L satisfiable.soFar
      exact ⟨v, settles, coherent_of_coherentSoFar limitsRealized_id (fun i => Never.finitelyRefutable (L i)) soFar⟩
    · have pays (lot : Lot) :
          (price (run (agent lot) (L lot)) q : ℝ≥0∞) ≤ ((2 : ℝ≥0) ^ (order lot q : ℕ) : ℝ≥0) := by
        obtain ⟨_, _, _, cheap⟩ := good lot (L lot) (satisfiable lot).soFar
        have place : (order lot).extendDomain (Fin.equivSubtype (n := m)) (q : ℕ) = order lot q :=
          Equiv.Perm.extendDomain_apply_image (order lot) (Fin.equivSubtype (n := m)) q
        have := ENat.toENNReal_le.mpr (cheap q)
        rw [place] at this
        simpa using this
      calc ∑ lot, (chance lot : ℝ≥0∞) * (price (run (agent lot) (L lot)) q : ℝ≥0∞)
          ≤ ∑ lot, (chance lot : ℝ≥0∞) * ((2 : ℝ≥0) ^ (order lot q : ℕ) : ℝ≥0) := by
            gcongr with lot _
            exact pays lot
        _ = ((∑ lot, chance lot * 2 ^ (order lot q : ℕ) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ ≤ share q := by
            refine ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ?_)
            have := below q
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← same] at this
            push_cast
            exact this

/-! ## Equal shares, and two people -/

/-- `k` different powers of two add up to at least `2 ^ k - 1`. -/
theorem two_pow_card_le (S : Finset ℕ) : 2 ^ S.card ≤ ∑ i ∈ S, 2 ^ i + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S above ih =>
    have fresh : a ∉ S := fun member => lt_irrefl a (above a member)
    have few : S.card ≤ a := by
      simpa using Finset.card_le_card fun i member => Finset.mem_range.mpr (above i member)
    rw [Finset.card_insert_of_notMem fresh, Finset.sum_insert fresh, pow_succ, mul_two]
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) few
    omega

/-- **Equal shares.**  A mind that draws lots for the order can let each of its `m` questions carry the same part
of the price. -/
theorem equal_shares {m : ℕ} (positive : 0 < m) : Affordable fun _ : Fin m => ((2 : ℝ≥0) ^ m - 1) / m := by
  have scaled {k n : ℕ} (le : k ≤ n) : n * (2 ^ k - 1) ≤ k * (2 ^ n - 1) := by
    obtain rfl | some := Nat.eq_zero_or_pos k
    · simp
    · induction n, le using Nat.le_induction with
      | base => exact le_rfl
      | succ n le ih =>
        have grow : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) le
        have one : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have more : 2 ^ n ≤ k * 2 ^ n := Nat.le_mul_of_pos_left _ some
        have split : k * (2 ^ (n + 1) - 1) = k * (2 ^ n - 1) + k * 2 ^ n := by
          rw [← mul_add]
          congr 1
          rw [pow_succ]
          omega
        rw [split, add_mul, one_mul]
        omega
  refine (shares_iff _).mpr fun S => ?_
  have some : (0 : ℝ) < m := by exact_mod_cast positive
  have few : S.card ≤ m := by simpa using S.card_le_univ
  have one (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have real : (m : ℝ) * (2 ^ S.card - 1) ≤ S.card * (2 ^ m - 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr (scaled few)
    push_cast [Nat.cast_sub (one _)] at this
    exact this
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))]
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', ← sub_le_iff_le_add, le_div_iff₀ some]
  linarith

/-- **Who pays for a bond.**  Two people answer `a` and `b` questions, and laws may link all their answers.
Average prices `x` and `y` of the two are possible exactly when each pays at least as much as alone and both
together pay `2 ^ (a + b) - 1`.  So the bond costs `(2 ^ a - 1) * (2 ^ b - 1)` more than two separate lives,
and this can be divided in any way. -/
theorem shares_of_two (a b : ℕ) (x y : ℝ≥0) :
    (∃ share : Fin (a + b) → ℝ≥0, Affordable share ∧
      ∑ i, share (Fin.castAdd b i) ≤ x ∧ ∑ j, share (Fin.natAdd a j) ≤ y) ↔
    (2 : ℝ≥0) ^ a ≤ x + 1 ∧ (2 : ℝ≥0) ^ b ≤ y + 1 ∧ (2 : ℝ≥0) ^ (a + b) ≤ x + y + 1 := by
  constructor
  · rintro ⟨share, possible, one, other⟩
    have all := (shares_iff share).mp possible
    refine ⟨?_, ?_, ?_⟩
    · have := all (Finset.univ.map (Fin.castAddEmb b))
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map] at this
      exact this.trans (add_le_add_left one 1)
    · have := all (Finset.univ.map (Fin.natAddEmb a))
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map] at this
      exact this.trans (add_le_add_left other 1)
    · have := all Finset.univ
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_add] at this
      exact this.trans (add_le_add_left (add_le_add one other) 1)
  · rintro ⟨alone, alone', both⟩
    have ha : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have hb : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have hx : (2 : ℝ) ^ a ≤ x + 1 := by exact_mod_cast alone
    have hy : (2 : ℝ) ^ b ≤ y + 1 := by exact_mod_cast alone'
    have hxy : (2 : ℝ) ^ a * 2 ^ b ≤ x + y + 1 := by rw [← pow_add]; exact_mod_cast both
    -- with chance `t` the first person goes first
    obtain ⟨t, t0, t1, first, second⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        (t + (1 - t) * 2 ^ b) * (2 ^ a - 1) ≤ x ∧ (t * 2 ^ a + (1 - t)) * (2 ^ b - 1) ≤ y := by
      by_cases enough : (2 : ℝ) ^ b * (2 ^ a - 1) ≤ x
      · exact ⟨0, le_rfl, zero_le_one, by linarith, by linarith⟩
      · rw [not_le] at enough
        have some : 0 < ((2 : ℝ) ^ a - 1) * (2 ^ b - 1) := by nlinarith
        refine ⟨(2 ^ b * (2 ^ a - 1) - x) / ((2 ^ a - 1) * (2 ^ b - 1)), div_nonneg (by linarith) some.le,
          (div_le_one some).mpr (by nlinarith), ?_, ?_⟩
        · have := div_mul_cancel₀ ((2 : ℝ) ^ b * (2 ^ a - 1) - x) some.ne'
          nlinarith
        · have := div_mul_cancel₀ ((2 : ℝ) ^ b * (2 ^ a - 1) - x) some.ne'
          nlinarith
    let T : ℝ≥0 := ⟨t + (1 - t) * 2 ^ b, by nlinarith⟩
    let U : ℝ≥0 := ⟨t * 2 ^ a + (1 - t), by nlinarith⟩
    let share : Fin (a + b) → ℝ≥0 := Fin.append (fun i => T * 2 ^ (i : ℕ)) fun j => U * 2 ^ (j : ℕ)
    have powers (n : ℕ) : ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) = 2 ^ n - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i), geom_sum_eq (by norm_num)]
      norm_num
    refine ⟨share, (shares_iff share).mpr fun S => ?_, ?_, ?_⟩
    · classical
      have split {β : Type} [AddCommMonoid β] (f : Fin (a + b) → β) : ∑ q ∈ S, f q =
          ∑ i with Fin.castAdd b i ∈ S, f (Fin.castAdd b i) + ∑ j with Fin.natAdd a j ∈ S, f (Fin.natAdd a j) := by
        calc ∑ q ∈ S, f q = ∑ q, if q ∈ S then f q else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = _ := by rw [Fin.sum_univ_add, Finset.sum_filter, Finset.sum_filter]
      have size : S.card = (Finset.univ.filter fun i => Fin.castAdd b i ∈ S).card +
          (Finset.univ.filter fun j => Fin.natAdd a j ∈ S).card := by
        simpa only [Finset.card_eq_sum_ones] using split fun _ => 1
      have least {n : ℕ} (P : Finset (Fin n)) : (2 : ℝ) ^ P.card - 1 ≤ ∑ i ∈ P, (2 : ℝ) ^ (i : ℕ) := by
        have := two_pow_card_le (P.map Fin.valEmbedding)
        rw [Finset.card_map, Finset.sum_map] at this
        have : (2 : ℝ) ^ P.card ≤ ∑ i ∈ P, (2 : ℝ) ^ (i : ℕ) + 1 := by exact_mod_cast this
        linarith
      have bounded {n : ℕ} (P : Finset (Fin n)) : (1 : ℝ) ≤ 2 ^ P.card ∧ (2 : ℝ) ^ P.card ≤ 2 ^ n :=
        ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) (by simpa using P.card_le_univ)⟩
      rw [size, pow_add, split, ← NNReal.coe_le_coe]
      simp only [share, Fin.append_left, Fin.append_right, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul,
        NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one, ← Finset.mul_sum]
      generalize (Finset.univ.filter fun i => Fin.castAdd b i ∈ S) = P
      generalize (Finset.univ.filter fun j => Fin.natAdd a j ∈ S) = Q
      obtain ⟨p1, pa⟩ := bounded P
      obtain ⟨r1, rb⟩ := bounded Q
      have here : (t + (1 - t) * 2 ^ Q.card) * ((2 : ℝ) ^ P.card - 1) ≤ (T : ℝ) * ∑ i ∈ P, (2 : ℝ) ^ (i : ℕ) := by
        refine mul_le_mul ?_ (least P) (by linarith) T.2
        change _ ≤ t + (1 - t) * 2 ^ b
        have := mul_le_mul_of_nonneg_left rb (sub_nonneg.mpr t1)
        linarith
      have there : (t * 2 ^ P.card + (1 - t)) * ((2 : ℝ) ^ Q.card - 1) ≤ (U : ℝ) * ∑ j ∈ Q, (2 : ℝ) ^ (j : ℕ) := by
        refine mul_le_mul ?_ (least Q) (by linarith) U.2
        change _ ≤ t * 2 ^ a + (1 - t)
        have := mul_le_mul_of_nonneg_left pa t0
        linarith
      have whole : (t + (1 - t) * 2 ^ Q.card) * ((2 : ℝ) ^ P.card - 1) +
          (t * 2 ^ P.card + (1 - t)) * ((2 : ℝ) ^ Q.card - 1) = 2 ^ P.card * 2 ^ Q.card - 1 := by ring
      linarith
    · rw [← NNReal.coe_le_coe]
      simp only [share, Fin.append_left, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
        ← Finset.mul_sum, powers]
      exact first
    · rw [← NNReal.coe_le_coe]
      simp only [share, Fin.append_right, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
        ← Finset.mul_sum, powers]
      exact second

end Mettapedia.Logic.WorldModel.DefiniteViews
