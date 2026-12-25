module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mettapedia.Logic.EvidenceStateInsufficiency
public import Mettapedia.PLN.WorldModel.EvidenceContracts
public import Mettapedia.PLN.TruthValues.EvidenceHorizonInterval
public import Mettapedia.PLN.Evidence.CountRegimes
public import Mathlib.Data.Bool.Count
public import Mathlib.Tactic

/-!
# Minimal memory for two evidence-revision contracts

For fresh observations, future strength readouts determine exactly the two
natural counts. In fact the positive and negative one-step probes suffice,
including at zero evidence. Counts forget observation order.

For identified observations with replay-safe insertion, the declared readout
is the complete evidence pair. Future delivery probes determine the entire
finite ledger, although its current aggregate counts can coincide with those
of another ledger. These contracts have different observations and updates;
count minimality does not authorize forgetting provenance under replay.

When at most `k` further fresh observations can follow and only the decision
"strength at least `a / b`" is asked for, finitely many classes of counts
suffice; for a proper fraction in lowest terms there are
`C(k + 2, 2) - C(k + 2 - b, 2) + 1` of them, for one half `2 k + 2`. The verdict
alone suffices exactly when `a / b` is at most the lower end or above the upper
end of the interval of the strengths that can follow.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.Evidence.RevisionMemory

open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.Logic.EvidenceStateInsufficiency
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts
open Mettapedia.PLN.TruthValues.PLNTruthTower
open Mettapedia.PLN.TruthValues.EvidenceHorizonInterval

namespace Fresh

def observe (_ : Unit) (counts : Counts) : ℚ := counts.strength

def family := futureFamily Counts.revise observe

theorem revised_strength (counts : Counts) (positive : Bool) :
    (counts.revise positive).strength =
      (if positive then (counts.pos : ℚ) + 1 else counts.pos) / ((counts.total : ℚ) + 1) := by
  cases positive <;>
    simp only [Counts.revise, Bool.false_eq_true, ite_false, ite_true, Counts.strength,
      Counts.total, Nat.cast_add, Nat.cast_one] <;> ring

/-- The separation of two one-step probes recovers the evidence total. -/
theorem probe_gap (counts : Counts) :
    (counts.revise true).strength - (counts.revise false).strength =
      1 / ((counts.total : ℚ) + 1) := by
  rw [revised_strength, revised_strength]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

theorem probes_injective : Function.Injective
    (fun counts : Counts => ((counts.revise true).strength, (counts.revise false).strength)) := by
  intro first second same
  have positive := congrArg Prod.fst same
  have negative := congrArg Prod.snd same
  dsimp only at positive negative
  have gap : 1 / ((first.total : ℚ) + 1) = 1 / ((second.total : ℚ) + 1) := by
    rw [← probe_gap, ← probe_gap, positive, negative]
  have totals : first.total = second.total := by
    have denominator : (first.total : ℚ) + 1 = (second.total : ℚ) + 1 := by
      simpa only [one_div, inv_inj] using gap
    exact_mod_cast (add_right_cancel denominator : (first.total : ℚ) = second.total)
  have totalNonzero : (first.total : ℚ) + 1 ≠ 0 := by positivity
  rw [revised_strength, revised_strength, ← totals] at negative
  simp only [Bool.false_eq_true, ite_false] at negative
  have positives : first.pos = second.pos := by
    exact_mod_cast (div_left_inj₀ totalNonzero).mp negative
  have negatives : first.neg = second.neg := by
    dsimp [Counts.total] at totals
    omega
  cases first
  cases second
  simp_all

/-- All continuations distinguish exactly the count pairs. -/
theorem profile_eq_iff_counts (first second : Counts) :
    profile Counts.revise observe first = profile Counts.revise observe second ↔ first = second := by
  constructor
  · intro same
    apply probes_injective
    exact Prod.ext (congrFun (congrFun same [true]) ()) (congrFun (congrFun same [false]) ())
  · rintro rfl
    rfl

/-- Every sufficient fresh-revision memory retains both counts, up to encoding. -/
theorem sufficient_memory_injective {Memory : Type*} (memory : Counts → Memory)
    (sufficient : ConstantOnFibers memory (profile Counts.revise observe)) :
    Function.Injective memory :=
  fun first second same => (profile_eq_iff_counts first second).mp (sufficient first second same)

/-- Counts themselves present the minimal fresh-revision quotient. -/
noncomputable def quotientEquivCounts : MemoryQuotient Counts.revise observe ≃ Counts :=
  (Equiv.ofBijective (classify Counts.revise observe)
    ⟨fun _ _ same => (profile_eq_iff_counts _ _).mp ((classify_eq_iff _ _ _ _).mp same),
      Quotient.mk_surjective⟩).symm

def historyCounts (history : List Bool) : Counts := history.foldl Counts.revise ⟨0, 0⟩

theorem historyCounts_coordinates (history : List Bool) (initial : Counts) :
    history.foldl Counts.revise initial =
      ⟨initial.pos + history.count true, initial.neg + history.count false⟩ := by
  induction history generalizing initial with
  | nil => simp
  | cons observation history ih =>
    cases observation <;>
      simp only [List.foldl_cons, Counts.revise, Bool.false_eq_true, ite_true, ite_false, ih,
        List.count_cons_self, List.count_cons_of_ne Bool.false_ne_true,
        List.count_cons_of_ne (by decide : true ≠ false)] <;>
      congr 1 <;> omega

theorem histories_equivalent_iff (first second : List Bool) :
    profile Counts.revise observe (historyCounts first) =
        profile Counts.revise observe (historyCounts second) ↔
      first.count true = second.count true ∧ first.count false = second.count false := by
  rw [profile_eq_iff_counts]
  simp [historyCounts, historyCounts_coordinates, Counts.mk.injEq]

theorem historyCounts_surjective : Function.Surjective historyCounts := by
  intro counts
  refine ⟨List.replicate counts.pos true ++ List.replicate counts.neg false, ?_⟩
  cases counts
  simp only [historyCounts, historyCounts_coordinates, List.count_append, List.count_replicate,
    beq_self_eq_true, (show (false == true) = false from rfl),
    (show (true == false) = false from rfl), Bool.false_eq_true, ite_true, ite_false, zero_add, add_zero]

/-- Interpret the historical rational fixture in the shared sample-count carrier. -/
def sampleCounts (counts : Counts) : Evidence ℕ := ⟨counts.pos, counts.neg⟩

def countsEquiv : Counts ≃ Evidence ℕ where
  toFun := sampleCounts
  invFun counts := ⟨counts.pos, counts.neg⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sampleCounts_total (counts : Counts) : (sampleCounts counts).total = counts.total := rfl

/-- The rational fixture agrees with the established binary-evidence strength. -/
theorem binary_strength (counts : Counts) :
    (BinaryEvidence.toStrength (CountRegimes.sampleEmbedding (sampleCounts counts))).toReal =
      (counts.strength : ℝ) := by
  rw [BinaryEvidence.toStrength, CountRegimes.sampleEmbedding_total, sampleCounts_total]
  by_cases empty : counts.total = 0
  · have posZero : counts.pos = 0 := by dsimp [Counts.total] at empty; omega
    simp [empty, Counts.strength, posZero]
  · have nonzero : (counts.total : ENNReal) ≠ 0 := by exact_mod_cast empty
    simp only [nonzero, ite_false, CountRegimes.sampleEmbedding_pos,
      ENNReal.toReal_div, ENNReal.toReal_natCast, sampleCounts, Counts.strength]
    push_cast
    rfl

theorem sampleCounts_revise (counts : Counts) (positive : Bool) :
    sampleCounts (counts.revise positive) =
      sampleCounts counts + sampleEvidence id positive := by
  cases positive <;> rfl

theorem strength_only_refused :
    ¬ ConstantOnFibers Counts.strength (profile Counts.revise observe) := by
  intro sufficient
  have same := sufficient light heavy (revision_separates_equal_strengths.1)
  exact revision_separates_equal_strengths.2 (congrFun (congrFun same [true]) ())

theorem reordered_history : historyCounts [true, false] = historyCounts [false, true] := by decide

theorem zero_probes :
    ((⟨0, 0⟩ : Counts).revise true).strength = 1 ∧
      ((⟨0, 0⟩ : Counts).revise false).strength = 0 := by
  norm_num [revised_strength, Counts.total]

/-! ### A decision, and a bounded number of further observations -/

/-- The decision "strength at least `a / b`" on counts, without division. It accepts the counts
without evidence. -/
def strengthAtLeast (a b : ℕ) (_ : Unit) (counts : Counts) : Prop :=
  a * counts.total ≤ b * counts.pos

/-- With some evidence the decision compares the strength with the quotient `a / b`. -/
theorem strengthAtLeast_iff_le_strength (a : ℕ) {b : ℕ} (positive : 0 < b) {counts : Counts}
    (nonzero : counts.total ≠ 0) :
    strengthAtLeast a b () counts ↔ (a : ℚ) / b ≤ counts.strength := by
  rw [Counts.strength, div_le_div_iff₀ (Nat.cast_pos.mpr positive)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nonzero)), strengthAtLeast, mul_comm b]
  exact_mod_cast Iff.rfl

/-- Without evidence the two differ: the decision accepts, and the strength `0 / 0` is `0` by
convention. -/
theorem strengthAtLeast_iff_le_strength_needs_evidence :
    strengthAtLeast 1 2 () ⟨0, 0⟩ ∧ ¬ ((1 : ℕ) : ℚ) / (2 : ℕ) ≤ Counts.strength ⟨0, 0⟩ := by
  norm_num [strengthAtLeast, Counts.strength, Counts.total]

/-- The decision depends only on the fraction, which may therefore be taken in lowest terms. -/
theorem strengthAtLeast_mul_left {c : ℕ} (positive : 0 < c) (a b : ℕ) :
    strengthAtLeast (c * a) (c * b) = strengthAtLeast a b := by
  funext _ counts
  rw [strengthAtLeast, strengthAtLeast, mul_assoc, mul_assoc, Nat.mul_le_mul_left_iff positive]

/-- The weighted difference of positive and negative evidence that decides `strengthAtLeast`. -/
def balance (a b : ℕ) (counts : Counts) : ℤ := ((b : ℤ) - a) * counts.pos - a * counts.neg

theorem strengthAtLeast_iff_balance (a b : ℕ) (counts : Counts) :
    strengthAtLeast a b () counts ↔ 0 ≤ balance a b counts := by
  rw [strengthAtLeast, ← Nat.cast_le (α := ℤ), balance, Counts.total]
  push_cast
  constructor <;> intro <;> linarith

/-- For a proper fraction in lowest terms every integer is the balance of some counts. -/
theorem balance_surjective {a b : ℕ} (positive : 0 < a) (proper : a < b) (coprime : a.Coprime b) :
    Function.Surjective (balance a b) := by
  intro value
  obtain ⟨u, v, bezout⟩ := Nat.isCoprime_iff_coprime.mpr coprime
  have ha : (1 : ℤ) ≤ a := by exact_mod_cast positive
  have hq : (1 : ℤ) ≤ (b : ℤ) - a := by
    have : (a : ℤ) + 1 ≤ b := by exact_mod_cast proper
    linarith
  let shift : ℤ := |v * value| + |(u + v) * value|
  have pos : 0 ≤ v * value + a * shift := by
    have := neg_abs_le (v * value)
    have := abs_nonneg ((u + v) * value)
    nlinarith [show 0 ≤ shift by positivity]
  have neg : 0 ≤ -((u + v) * value) + ((b : ℤ) - a) * shift := by
    have := le_abs_self ((u + v) * value)
    have := abs_nonneg (v * value)
    nlinarith [show 0 ≤ shift by positivity]
  refine ⟨⟨(v * value + a * shift).toNat, (-((u + v) * value) + ((b : ℤ) - a) * shift).toNat⟩, ?_⟩
  rw [balance, Int.toNat_of_nonneg pos, Int.toNat_of_nonneg neg]
  linear_combination value * bezout

/-- What holds for the numbers of positive and negative observations in every word of at most
`horizon` observations holds for all pairs of numbers with a sum of at most `horizon`. -/
theorem forall_word_counts_iff {property : ℕ → ℕ → Prop} {horizon : ℕ} :
    (∀ word : List Bool, word.length ≤ horizon → property (word.count true) (word.count false)) ↔
      ∀ i j, i + j ≤ horizon → property i j := by
  constructor
  · intro all i j short
    have := all (List.replicate i true ++ List.replicate j false) (by simpa using short)
    simpa [List.count_append, List.count_replicate] using this
  · intro all word short
    exact all _ _ ((List.count_true_add_count_false word).le.trans short)

/-- **The decision after at most `horizon` further observations** compares the balance with the
numbers `a * j - (b - a) * i` for `i + j ≤ horizon`. -/
theorem mooreEquivalent_strengthAtLeast_iff {a b horizon : ℕ} {first second : Counts} :
    MooreEquivalent Counts.revise (strengthAtLeast a b) horizon first second ↔
      ∀ i j : ℕ, i + j ≤ horizon →
        ((a : ℤ) * j - ((b : ℤ) - a) * i ≤ balance a b first ↔
          (a : ℤ) * j - ((b : ℤ) - a) * i ≤ balance a b second) := by
  rw [← forall_word_counts_iff]
  refine forall₂_congr fun word _ => ?_
  have shifted : ∀ counts : Counts, strengthAtLeast a b () (word.foldl Counts.revise counts) ↔
      (a : ℤ) * (word.count false : ℕ) - ((b : ℤ) - a) * (word.count true : ℕ) ≤
        balance a b counts := by
    intro counts
    rw [strengthAtLeast_iff_balance, historyCounts_coordinates, balance, balance]
    push_cast
    constructor <;> intro <;> linarith
  exact ⟨fun same => (shifted first).symm.trans ((iff_of_eq (same ())).trans (shifted second)),
    fun same _ => propext ((shifted first).trans (same.trans (shifted second).symm))⟩

/-- **Without a bound on the number of observations the decision needs the balance**, an arbitrary
integer, and nothing else. -/
theorem profile_strengthAtLeast_eq_iff {a b : ℕ} (positive : 0 < a) (proper : a < b)
    (coprime : a.Coprime b) {first second : Counts} :
    profile Counts.revise (strengthAtLeast a b) first =
        profile Counts.revise (strengthAtLeast a b) second ↔
      balance a b first = balance a b second := by
  rw [← forall_mooreEquivalent_iff]
  constructor
  · intro same
    refine eq_of_forall_le_iff fun threshold => ?_
    obtain ⟨counts, hcounts⟩ := balance_surjective positive proper coprime (-threshold)
    have := mooreEquivalent_strengthAtLeast_iff.mp (same (counts.pos + counts.neg)) counts.pos
      counts.neg le_rfl
    rwa [show (a : ℤ) * counts.neg - ((b : ℤ) - a) * counts.pos = threshold by
      rw [balance] at hcounts
      linarith] at this
  · intro same horizon
    refine mooreEquivalent_strengthAtLeast_iff.mpr fun i j _ => ?_
    rw [same]

/-! ### The number of thresholds -/

/-- The pairs of natural numbers with a sum below `n`. -/
def pairsBelow (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).biUnion Finset.antidiagonal

@[simp] theorem mem_pairsBelow {n : ℕ} {pair : ℕ × ℕ} :
    pair ∈ pairsBelow n ↔ pair.1 + pair.2 < n := by
  simp [pairsBelow]

theorem succ_choose_two (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]

theorem card_pairsBelow (n : ℕ) : (pairsBelow n).card = (n + 1).choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split : pairsBelow (n + 1) = Finset.antidiagonal n ∪ pairsBelow n := by
      ext pair
      simp only [mem_pairsBelow, Finset.mem_union, Finset.mem_antidiagonal]
      omega
    have disjoint : Disjoint (Finset.antidiagonal n) (pairsBelow n) := by
      refine Finset.disjoint_left.mpr fun pair => ?_
      simp only [mem_pairsBelow, Finset.mem_antidiagonal]
      omega
    rw [split, Finset.card_union_of_disjoint disjoint, ih, Finset.Nat.card_antidiagonal,
      succ_choose_two (n + 1)]

/-- **The values of a linear form on a triangle.** For positive coprime `a` and `q` two pairs give
the same number `a * j - q * i` exactly when they differ by a multiple of `(a, q)`. So the distinct
values on `i + j < n` are counted by the pairs from which `(a, q)` cannot be subtracted. -/
theorem card_image_pairsBelow {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (coprime : a.Coprime q) (n : ℕ) :
    ((pairsBelow n).image fun pair => (a : ℤ) * pair.2 - q * pair.1).card =
      (n + 1).choose 2 - (n + 1 - (a + q)).choose 2 := by
  let value : ℕ × ℕ → ℤ := fun pair => (a : ℤ) * pair.2 - q * pair.1
  let reduced := (pairsBelow n).filter fun pair => pair.1 < a ∨ pair.2 < q
  have image : (pairsBelow n).image value = reduced.image value := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.filter_subset _ _))
    intro z hz
    obtain ⟨⟨i, j⟩, mem, rfl⟩ := Finset.mem_image.mp hz
    clear hz
    induction i using Nat.strong_induction_on generalizing j with
    | _ i ih =>
      by_cases small : i < a ∨ j < q
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem, small⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (not_or.mp small).1)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (not_or.mp small).2)
        have same : value (a + i, q + j) = value (i, j) := by
          simp only [value]
          push_cast
          ring
        rw [same]
        refine ih i (by omega) j ?_
        rw [mem_pairsBelow] at mem ⊢
        dsimp only at mem ⊢
        omega
  have injective : Set.InjOn value reduced := by
    rintro ⟨i, j⟩ first ⟨i', j'⟩ second same
    have first := (Finset.mem_filter.mp first).2
    have second := (Finset.mem_filter.mp second).2
    simp only [value] at first second same
    obtain ⟨m, hm⟩ : (a : ℤ) ∣ i - i' :=
      (Nat.isCoprime_iff_coprime.mpr coprime).dvd_of_dvd_mul_left ⟨(j : ℤ) - j', by linarith⟩
    have hj : (j : ℤ) - j' = q * m := by
      refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : ℤ) ≠ 0) ?_
      linear_combination same + (q : ℤ) * hm
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    rcases lt_trichotomy m 0 with negative | rfl | positive
    · have := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) ha'.le
      have := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hq'.le
      omega
    · rw [mul_zero] at hm hj
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) ha'.le
      have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hq'.le
      omega
  have rest : ((pairsBelow n).filter fun pair => ¬(pair.1 < a ∨ pair.2 < q)) =
      (pairsBelow (n - (a + q))).map (addRightEmbedding (a, q)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_pairsBelow, Finset.mem_map, addRightEmbedding_apply,
      Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨below, large⟩
      exact ⟨i - a, j - q, by omega, by omega, by omega⟩
    · rintro ⟨i', j', below, rfl, rfl⟩
      omega
  have total := Finset.card_filter_add_card_filter_not (s := pairsBelow n)
    (fun pair => pair.1 < a ∨ pair.2 < q)
  rw [rest, Finset.card_map, card_pairsBelow, card_pairsBelow] at total
  have shift : (n - (a + q) + 1).choose 2 = (n + 1 - (a + q)).choose 2 := by
    rcases le_or_gt (a + q) n with le | lt
    · rw [Nat.sub_add_comm le]
    · rw [Nat.sub_eq_zero_of_le lt.le, Nat.sub_eq_zero_of_le lt]
      rfl
  change ((pairsBelow n).image value).card = _
  rw [image, Finset.card_image_of_injOn injective, ← shift]
  exact Nat.eq_sub_of_add_eq total

/-! ### The exact size of the memory -/

/-- **The exact size of the memory** for the decision "strength at least `a / b`" after at most
`horizon` further observations, for a proper fraction in lowest terms: the classes are the cells
into which the thresholds of `mooreEquivalent_strengthAtLeast_iff` divide the integers. By
`card_mooreSetoid_le_used` no memory that answers the decision uses fewer values.

Without a bound on the number of observations, and with the strength itself as the answer, both
counts are needed (`quotientEquivCounts`). -/
theorem card_mooreSetoid_strengthAtLeast {a b : ℕ} (positive : 0 < a) (proper : a < b)
    (coprime : a.Coprime b) (horizon : ℕ) :
    Nat.card (Quotient (mooreSetoid Counts.revise (strengthAtLeast a b) horizon)) =
      (horizon + 2).choose 2 - (horizon + 2 - b).choose 2 + 1 := by
  have cast : ((b - a : ℕ) : ℤ) = (b : ℤ) - a := Nat.cast_sub proper.le
  have thresholds := card_image_pairsBelow positive (Nat.sub_pos_of_lt proper)
    ((Nat.coprime_sub_self_right proper.le).mpr coprime) (horizon + 1)
  rw [Nat.add_sub_cancel' proper.le] at thresholds
  rw [← thresholds]
  refine card_quotient_of_thresholds (balance_surjective positive proper coprime) _ _ ?_
  intro first second
  refine mooreEquivalent_strengthAtLeast_iff.trans ?_
  simp only [Finset.forall_mem_image, mem_pairsBelow, Prod.forall, cast, Nat.lt_succ_iff]

/-- For the threshold one half there are `2 * horizon + 2` classes. -/
theorem card_mooreSetoid_strengthAtLeast_half (horizon : ℕ) :
    Nat.card (Quotient (mooreSetoid Counts.revise (strengthAtLeast 1 2) horizon)) =
      2 * horizon + 2 := by
  rw [card_mooreSetoid_strengthAtLeast one_pos one_lt_two (Nat.coprime_one_left 2),
    Nat.add_sub_cancel, succ_choose_two (horizon + 1), succ_choose_two horizon]
  omega

/-- One more observation adds `min (horizon + 2) b` classes, so the number of classes grows linearly
with the horizon. -/
theorem card_mooreSetoid_strengthAtLeast_succ {a b : ℕ} (positive : 0 < a) (proper : a < b)
    (coprime : a.Coprime b) (horizon : ℕ) :
    Nat.card (Quotient (mooreSetoid Counts.revise (strengthAtLeast a b) (horizon + 1))) =
      Nat.card (Quotient (mooreSetoid Counts.revise (strengthAtLeast a b) horizon)) +
        min (horizon + 2) b := by
  rw [card_mooreSetoid_strengthAtLeast positive proper coprime,
    card_mooreSetoid_strengthAtLeast positive proper coprime]
  have first := succ_choose_two (horizon + 2)
  rcases le_or_gt b (horizon + 2) with le | lt
  · obtain ⟨rest, hrest⟩ := Nat.exists_eq_add_of_le le
    have second := succ_choose_two rest
    have := Nat.choose_le_choose 2 (show rest ≤ horizon + 2 by omega)
    rw [min_eq_right le, show horizon + 1 + 2 - b = rest + 1 by omega,
      show horizon + 2 - b = rest by omega, show horizon + 1 + 2 = horizon + 2 + 1 by omega]
    omega
  · rw [min_eq_left lt.le, Nat.choose_eq_zero_of_lt (show horizon + 1 + 2 - b < 2 by omega),
      Nat.choose_eq_zero_of_lt (show horizon + 2 - b < 2 by omega),
      show horizon + 1 + 2 = horizon + 2 + 1 by omega]
    omega

/-- The assumptions `0 < a` and `a < b` are needed: whatever the horizon, the threshold `0` leaves
nothing to distinguish, and the threshold `1` only whether there is negative evidence. -/
theorem mooreEquivalent_strengthAtLeast_zero_and_one (horizon : ℕ) (first second : Counts) :
    MooreEquivalent Counts.revise (strengthAtLeast 0 1) horizon first second ∧
      (MooreEquivalent Counts.revise (strengthAtLeast 1 1) horizon first second ↔
        (first.neg = 0 ↔ second.neg = 0)) := by
  simp only [mooreEquivalent_strengthAtLeast_iff, balance]
  push_cast
  refine ⟨fun i j _ => by omega, fun same => ?_, fun same i j _ => by omega⟩
  have := same 0 0 (Nat.zero_le _)
  omega

/-- **An observation shortens the horizon.** A memory for `horizon` further observations need not
distinguish `horizon` from `horizon + 1` positive observations, and one negative observation later
it would have to. -/
theorem mooreEquivalent_strengthAtLeast_half_not_preserved (horizon : ℕ) :
    MooreEquivalent Counts.revise (strengthAtLeast 1 2) horizon ⟨horizon, 0⟩ ⟨horizon + 1, 0⟩ ∧
      ¬ MooreEquivalent Counts.revise (strengthAtLeast 1 2) horizon
        (Counts.revise ⟨horizon, 0⟩ false) (Counts.revise ⟨horizon + 1, 0⟩ false) := by
  constructor
  · refine mooreEquivalent_strengthAtLeast_iff.mpr fun i j short => ?_
    simp only [balance]
    push_cast
    omega
  · intro same
    have := mooreEquivalent_strengthAtLeast_iff.mp same 0 horizon (Nat.zero_add _).le
    simp only [balance, Counts.revise, Bool.false_eq_true, ite_false] at this
    push_cast at this
    omega

/-! ### When the verdict is all that is needed -/

/-- **When only the verdict is needed.** No word of at most `horizon` observations changes the
verdict exactly when the counts are accepted even if all these observations are negative, or
rejected even if all are positive. -/
theorem strengthAtLeast_constant_iff {a b : ℕ} (proper : a ≤ b) {horizon : ℕ} {counts : Counts} :
    (∀ word : List Bool, word.length ≤ horizon →
      (strengthAtLeast a b () (word.foldl Counts.revise counts) ↔
        strengthAtLeast a b () counts)) ↔
      a * (counts.total + horizon) ≤ b * counts.pos ∨
        b * (counts.pos + horizon) < a * (counts.total + horizon) := by
  simp only [historyCounts_coordinates]
  rw [forall_word_counts_iff (property := fun i j =>
    (strengthAtLeast a b () ⟨counts.pos + i, counts.neg + j⟩ ↔ strengthAtLeast a b () counts))]
  simp only [strengthAtLeast, Counts.total]
  constructor
  · intro constant
    by_cases accepted : a * (counts.pos + counts.neg) ≤ b * counts.pos
    · have := (constant 0 horizon (Nat.zero_add _).le).mpr accepted
      exact Or.inl (by simpa only [Nat.add_zero, Nat.add_assoc] using this)
    · have := mt (constant horizon 0 (Nat.add_zero _).le).mp accepted
      refine Or.inr (lt_of_lt_of_eq (not_le.mp this) ?_)
      ring
  · rintro (accepted | rejected) i j short
    · refine iff_of_true ?_ ((Nat.mul_le_mul_left a (Nat.le_add_right _ _)).trans accepted)
      calc a * (counts.pos + i + (counts.neg + j))
          ≤ a * (counts.pos + counts.neg + horizon) := Nat.mul_le_mul_left a (by omega)
        _ ≤ b * counts.pos := accepted
        _ ≤ b * (counts.pos + i) := Nat.mul_le_mul_left b (Nat.le_add_right _ _)
    · have always : ∀ i j : ℕ, i + j ≤ horizon →
          b * (counts.pos + i) < a * (counts.pos + i + (counts.neg + j)) := by
        intro i j short
        obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i j).trans short)
        have := Nat.mul_le_mul_right rest proper
        have := Nat.zero_le (a * j)
        nlinarith
      exact iff_of_false (not_le.mpr (always i j short))
        (not_le.mpr (by simpa using always 0 0 (Nat.zero_le _)))

/-- The assumption `a ≤ b` is needed: for the threshold `2` the counts without evidence are
accepted, and rejected after any observation, although the right side of the criterion holds. -/
theorem strengthAtLeast_constant_iff_needs_le :
    strengthAtLeast 2 1 () ⟨0, 0⟩ ∧
      (∀ observation, ¬ strengthAtLeast 2 1 () (Counts.revise ⟨0, 0⟩ observation)) ∧
      1 * (0 + 1) < 2 * ((⟨0, 0⟩ : Counts).total + 1) := by
  refine ⟨le_rfl, ?_, by decide⟩
  rintro (_ | _) <;> simp [strengthAtLeast, Counts.revise, Counts.total]

/-- Five positive observations and one negative one settle the threshold one half for four further
observations, and not for five. -/
theorem strengthAtLeast_half_constant_example :
    (∀ word : List Bool, word.length ≤ 4 →
      (strengthAtLeast 1 2 () (word.foldl Counts.revise ⟨5, 1⟩) ↔
        strengthAtLeast 1 2 () ⟨5, 1⟩)) ∧
    ¬ ∀ word : List Bool, word.length ≤ 5 →
      (strengthAtLeast 1 2 () (word.foldl Counts.revise ⟨5, 1⟩) ↔
        strengthAtLeast 1 2 () ⟨5, 1⟩) := by
  rw [strengthAtLeast_constant_iff one_le_two, strengthAtLeast_constant_iff one_le_two]
  decide

/-! ### The interval of the strengths that can follow -/

/-- Counts, with at most `horizon` observations to follow, as an evidence horizon. -/
def evidenceHorizon (counts : Counts) {horizon : ℕ} (positive : 0 < horizon) : EvidenceHorizon where
  counts := BinaryCounts.ofNatCounts counts.pos counts.neg
  horizon := horizon
  horizon_pos := Nat.cast_pos.mpr positive

/-- The strengths that at most `horizon` further observations can lead to. -/
def futureStrengths (counts : Counts) (horizon : ℕ) : Set ℝ :=
  {strength | ∃ word : List Bool, word.length ≤ horizon ∧
    ((word.foldl Counts.revise counts).strength : ℝ) = strength}

/-- The strength after a word of observations. -/
theorem strength_foldl (counts : Counts) (word : List Bool) :
    (word.foldl Counts.revise counts).strength =
      ((counts.pos : ℚ) + word.count true) / ((counts.total : ℚ) + word.length) := by
  rw [historyCounts_coordinates, Counts.strength, Counts.total, Counts.total,
    ← List.count_true_add_count_false word]
  push_cast
  congr 1
  ring

section Interval

variable (counts : Counts) {horizon : ℕ} (positive : 0 < horizon)

theorem evidenceHorizon_strength :
    (evidenceHorizon counts positive).counts.strength = counts.strength := by
  simp [evidenceHorizon, BinaryCounts.strength, BinaryCounts.ofNatCounts, Counts.strength,
    Counts.total]

theorem evidenceHorizon_credibility :
    (evidenceHorizon counts positive).credibility =
      counts.total / ((counts.total : ℝ) + horizon) := by
  simp [evidenceHorizon, EvidenceHorizon.credibility, EvidenceHorizon.denominator,
    BinaryCounts.ofNatCounts, Counts.total]

/-- **After every word of at most `horizon` observations the strength lies in the interval.**
Nothing is assumed about the present evidence: without evidence the interval is `[0, 1]`, and the
present strength is `0` by convention. -/
theorem futureStrengths_subset_Icc :
    futureStrengths counts horizon ⊆
      Set.Icc (evidenceHorizon counts positive).lower (evidenceHorizon counts positive).upper := by
  rw [← EvidenceHorizon.futureStrengths_eq_Icc]
  rintro _ ⟨word, short, rfl⟩
  have total : (BinaryCounts.ofNatCounts (word.count true) (word.count false)).total =
      word.length := by
    rw [BinaryCounts.ofNatCounts_total, ← Nat.cast_add, List.count_true_add_count_false]
  refine ⟨_, total.trans_le (Nat.cast_le.mpr short), ?_⟩
  rw [strength_foldl, BinaryCounts.strength, BinaryCounts.add_total, total]
  simp [evidenceHorizon, BinaryCounts.add, BinaryCounts.ofNatCounts, Counts.total]

/-- **The lower end** is reached by `horizon` negative observations. -/
theorem strength_foldl_replicate_false :
    (((List.replicate horizon false).foldl Counts.revise counts).strength : ℝ) =
      (evidenceHorizon counts positive).lower := by
  rw [strength_foldl]
  simp [List.count_replicate, evidenceHorizon, EvidenceHorizon.lower, EvidenceHorizon.denominator,
    BinaryCounts.ofNatCounts, Counts.total]

/-- **The upper end** is reached by `horizon` positive observations. -/
theorem strength_foldl_replicate_true :
    (((List.replicate horizon true).foldl Counts.revise counts).strength : ℝ) =
      (evidenceHorizon counts positive).upper := by
  rw [strength_foldl]
  simp [evidenceHorizon, EvidenceHorizon.upper, EvidenceHorizon.denominator,
    BinaryCounts.ofNatCounts, Counts.total]

theorem isLeast_futureStrengths :
    IsLeast (futureStrengths counts horizon) (evidenceHorizon counts positive).lower :=
  ⟨⟨_, List.length_replicate.le, strength_foldl_replicate_false counts positive⟩,
    fun _ mem => (futureStrengths_subset_Icc counts positive mem).1⟩

theorem isGreatest_futureStrengths :
    IsGreatest (futureStrengths counts horizon) (evidenceHorizon counts positive).upper :=
  ⟨⟨_, List.length_replicate.le, strength_foldl_replicate_true counts positive⟩,
    fun _ mem => (futureStrengths_subset_Icc counts positive mem).2⟩

/-- **The largest change of the strength** by at most `horizon` further observations is
`max s (1 - s) * (1 - c)` for the present strength `s` and the credibility `c`. -/
theorem isGreatest_strength_change :
    IsGreatest
      ((fun strength => |strength - (counts.strength : ℝ)|) '' futureStrengths counts horizon)
      (max (counts.strength : ℝ) (1 - counts.strength) *
        (1 - (evidenceHorizon counts positive).credibility)) := by
  rw [← evidenceHorizon_strength counts positive]
  exact (evidenceHorizon counts positive).isGreatest_strength_change
    (isLeast_futureStrengths counts positive) (isGreatest_futureStrengths counts positive)

/-- One minus the credibility bounds the change of the strength by at most `horizon` further
observations. -/
theorem abs_strength_foldl_sub_strength_le {word : List Bool} (short : word.length ≤ horizon) :
    |((word.foldl Counts.revise counts).strength : ℝ) - counts.strength| ≤
      1 - (evidenceHorizon counts positive).credibility :=
  (evidenceHorizon counts positive).abs_sub_le_one_sub_credibility
    (futureStrengths_subset_Icc counts positive ⟨word, short, rfl⟩)
    (futureStrengths_subset_Icc counts positive ⟨[], Nat.zero_le _, rfl⟩)

/-- **A threshold for the strength is settled** for `horizon` further observations exactly when it
is at most the lower end of the interval or above its upper end. -/
theorem threshold_settled_iff (threshold : ℝ) :
    (∀ word : List Bool, word.length ≤ horizon →
      (threshold ≤ (word.foldl Counts.revise counts).strength ↔ threshold ≤ counts.strength)) ↔
      threshold ≤ (evidenceHorizon counts positive).lower ∨
        (evidenceHorizon counts positive).upper < threshold := by
  rw [← threshold_constant_iff (isLeast_futureStrengths counts positive)
    (isGreatest_futureStrengths counts positive) ⟨[], Nat.zero_le _, rfl⟩ threshold]
  exact ⟨fun settled strength ⟨word, short, same⟩ => same ▸ settled word short,
    fun settled word short => settled _ ⟨word, short, rfl⟩⟩

/-- **The criterion for the verdict in terms of the interval**: the verdict on "strength at least
`a / b`" is settled for `horizon` further observations exactly when `a / b` is at most the lower end
or above the upper end. -/
theorem strengthAtLeast_constant_iff_interval {a b : ℕ} (nonzero : 0 < b) (proper : a ≤ b) :
    (∀ word : List Bool, word.length ≤ horizon →
      (strengthAtLeast a b () (word.foldl Counts.revise counts) ↔
        strengthAtLeast a b () counts)) ↔
      (a : ℝ) / b ≤ (evidenceHorizon counts positive).lower ∨
        (evidenceHorizon counts positive).upper < (a : ℝ) / b := by
  rw [strengthAtLeast_constant_iff proper, EvidenceHorizon.lower, EvidenceHorizon.upper,
    div_le_div_iff₀ (Nat.cast_pos.mpr nonzero) (evidenceHorizon counts positive).denominator_pos,
    div_lt_div_iff₀ (evidenceHorizon counts positive).denominator_pos (Nat.cast_pos.mpr nonzero)]
  simp only [evidenceHorizon, EvidenceHorizon.denominator, BinaryCounts.ofNatCounts,
    BinaryCounts.total, Counts.total]
  rw [mul_comm b, mul_comm b]
  norm_cast

end Interval

end Fresh

namespace Identified

variable {Id W : Type*} [DecidableEq Id]

def deliver (ledger : Finset Id) (identity : Id) : Finset Id := insert identity ledger

def observe (world : Id → W) (query : W → Bool) (_ : Unit) (ledger : Finset Id) : Evidence ℕ :=
  ledgerEvidence world query ledger

/-- Current counts and all one-delivery count probes determine the ledger. -/
theorem probes_separate (world : Id → W) (query : W → Bool) (first second : Finset Id)
    (current : ledgerEvidence world query first = ledgerEvidence world query second)
    (probes : ∀ identity,
      ledgerEvidence world query (deliver first identity) =
        ledgerEvidence world query (deliver second identity)) : first = second := by
  have cards : first.card = second.card := by
    simpa only [ledgerEvidence_total] using congrArg Evidence.total current
  ext identity
  have inserted : (insert identity first).card = (insert identity second).card := by
    simpa only [ledgerEvidence_total, deliver] using congrArg Evidence.total (probes identity)
  by_cases inFirst : identity ∈ first <;> by_cases inSecond : identity ∈ second
  · exact iff_of_true inFirst inSecond
  · simp [Finset.insert_eq_of_mem inFirst, Finset.card_insert_of_notMem inSecond, cards] at inserted
  · simp [Finset.card_insert_of_notMem inFirst, Finset.insert_eq_of_mem inSecond, cards] at inserted
  · exact iff_of_false inFirst inSecond

theorem profile_eq_iff_ledger (world : Id → W) (query : W → Bool) (first second : Finset Id) :
    profile deliver (observe world query) first = profile deliver (observe world query) second ↔
      first = second := by
  constructor
  · intro same
    exact probes_separate world query first second (congrFun (congrFun same []) ())
      (fun identity => congrFun (congrFun same [identity]) ())
  · rintro rfl
    rfl

theorem sufficient_memory_injective (world : Id → W) (query : W → Bool)
    {Memory : Type*} (memory : Finset Id → Memory)
    (sufficient : ConstantOnFibers memory (profile deliver (observe world query))) :
    Function.Injective memory :=
  fun first second same => (profile_eq_iff_ledger world query first second).mp
    (sufficient first second same)

noncomputable def quotientEquivLedgers (world : Id → W) (query : W → Bool) :
    MemoryQuotient deliver (observe world query) ≃ Finset Id :=
  (Equiv.ofBijective (classify deliver (observe world query))
    ⟨fun _ _ same => (profile_eq_iff_ledger world query _ _).mp
      ((classify_eq_iff _ _ _ _).mp same), Quotient.mk_surjective⟩).symm

theorem deliveries_compute_union (history : List Id) (initial : Finset Id) :
    history.foldl deliver initial = initial ∪ history.toFinset := by
  induction history generalizing initial with
  | nil => simp
  | cons identity history ih =>
    simpa only [List.foldl_cons, deliver, List.toFinset_cons, Finset.insert_union,
      Finset.union_insert] using ih (insert identity initial)

theorem histories_equivalent_iff (world : Id → W) (query : W → Bool) (first second : List Id) :
    profile deliver (observe world query) (first.foldl deliver ∅) =
        profile deliver (observe world query) (second.foldl deliver ∅) ↔
      first.toFinset = second.toFinset := by
  rw [profile_eq_iff_ledger]
  simp only [deliveries_compute_union, Finset.empty_union]

theorem replay_idempotent (ledger : Finset Id) (identity : Id) :
    deliver (deliver ledger identity) identity = deliver ledger identity := Finset.insert_idem _ _

namespace Controls

def positive (_ : Bool) : Bool := true

/-- Even equal complete count readouts can react differently to replay. -/
theorem equal_counts_different_replay :
    ledgerEvidence id positive ({true} : Finset Bool) = ledgerEvidence id positive {false} ∧
      ledgerEvidence id positive (deliver {true} true) ≠
      ledgerEvidence id positive (deliver {false} true) := by
  simp only [deliver, ledgerEvidence, Finset.insert_eq_of_mem (Finset.mem_singleton_self true),
    Finset.sum_singleton, Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)),
    sampleEvidence, positive, ite_true]
  constructor
  · trivial
  · intro equal
    have impossible := congrArg Evidence.pos equal
    norm_num [Evidence.positive] at impossible

theorem counts_only_refused : ¬ ConstantOnFibers
    (ledgerEvidence (id : Bool → Bool) positive) (profile deliver (observe id positive)) := by
  intro sufficient
  exact equal_counts_different_replay.2
    (congrFun (congrFun (sufficient _ _ equal_counts_different_replay.1) [true]) ())

end Controls
end Identified

end Mettapedia.PLN.Evidence.RevisionMemory
