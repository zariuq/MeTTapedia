module

public import Mettapedia.Computability.BitGenerator
public import Mettapedia.Computability.ComputableLists
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedLadder
public import Mathlib.Computability.RE
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Coins do not separate what computation cannot separate

A program with coins reads the tosses of a fair coin and gives final answers: after reading the coins `σ` it
has said yes, no or nothing about question `q`, and what it has said stays said (`CoinProgram`).  It reads one
coin per step, so a program that needs more time says nothing yet and reads on.

* `coinMeasure_separates_eq_zero`: let no computable set contain `P` and avoid `Q`.  Then for every program
  with coins the probability is zero that it answers every question, never says no to a member of `P` and
  never says yes to a member of `Q`.
* `coinMeasure_answers_theory_eq_zero`: take a clocked theory with both separator clauses, and a list of
  closed questions along which the two output classes are inseparable.  Then for every program with coins the
  probability is zero that it answers the whole list as some model of the theory does.  The model may depend
  on the coins, and nothing is assumed about its carrier.
* `exists_coinProgram_of_separable`: if some computable set does contain `P` and avoid `Q`, then some program
  succeeds with probability one.  So either every program has probability zero or some program has
  probability one.
* `exists_coinProgram_silent`: the program that never answers is never wrong, with probability one and for all
  `P` and `Q`.  So the demand to answer every question cannot be dropped.

The proof lets a program without coins take a vote.  If the probability were positive, then for some finite
string `σ` it would be more than three quarters among the outcomes that begin with `σ`
(`exists_dense_string`).  Keep this `σ` as a constant, and for each question try all continuations of `σ` by
0, 1, 2, … coins, until more than a third of the continuations of one length agree on an answer.  This
happens, because more than three quarters of the outcomes that begin with `σ` lead to an answer
(`CoinProgram.exists_lt_votes`).  The answer is right, because a wrong one never gets more than a third of the
votes: more than three quarters of these outcomes never lead to it (`CoinProgram.votes_le`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Mettapedia.Computability.EffectivelyClosed

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation
open Mettapedia.UniversalAI.TimeBoundedAIXI (bitstringsOfLength)
open KolmogorovComplexity.FiniteBitStrings (bitstringsOfLength_primrec bitstringsOfLength_length)

/-! ## Outcomes and their beginnings -/

/-- The first `n` coins of an outcome. -/
abbrev coins (ω : CantorSpace) (n : ℕ) : List Bool := BitGenerator.tapePrefix ω n

/-- The outcomes that begin with `σ`. -/
def beginsWith (σ : List Bool) : Set CantorSpace := {ω | coins ω σ.length = σ}

theorem beginsWith_ofFn {n : ℕ} (bits : Fin n → Bool) : beginsWith (List.ofFn bits) = cylinderSet n bits := by
  ext ω
  simp only [beginsWith, List.length_ofFn, Set.mem_ofPred_eq, cylinderSet]
  exact List.ofFn_injective.eq_iff.trans funext_iff

theorem coinMeasure_beginsWith (σ : List Bool) : coinMeasure (beginsWith σ) = (1 / 2) ^ σ.length := by
  rw [← coinMeasure_cylinderSet σ.length σ.get, ← beginsWith_ofFn, List.ofFn_get]

theorem beginsWith_concat (σ : List Bool) (b : Bool) :
    beginsWith (σ ++ [b]) = beginsWith σ ∩ {ω | ω σ.length = b} := by
  ext ω
  simp [beginsWith, BitGenerator.tapePrefix_succ]

/-- What the first `n` coins decide is an event. -/
theorem measurableSet_coins (n : ℕ) (test : List Bool → Prop) : MeasurableSet {ω | test (coins ω n)} :=
  prefixProj_measurable n (MeasurableSet.of_discrete (s := {bits | test (List.ofFn bits)}))

theorem measurableSet_beginsWith_inter (σ : List Bool) (n : ℕ) (test : List Bool → Prop) :
    MeasurableSet (beginsWith σ ∩ {ω | test (coins ω n)}) :=
  (measurableSet_coins σ.length (· = σ)).inter (measurableSet_coins n test)

/-- **Counting strings measures events.**  Among the outcomes that begin with `σ`, those that pass a test
after `k` more coins are measured by the number of strings of length `k` that pass it after `σ`. -/
theorem coinMeasure_test (test : List Bool → Bool) (k : ℕ) (σ : List Bool) :
    coinMeasure (beginsWith σ ∩ {ω | test (coins ω (σ.length + k)) = true}) =
      ((bitstringsOfLength k).countP fun τ => test (σ ++ τ) : ℕ) * (1 / 2) ^ (σ.length + k) := by
  induction k generalizing σ with
  | zero =>
    have same : beginsWith σ ∩ {ω | test (coins ω σ.length) = true} =
        beginsWith σ ∩ {_ω | test σ = true} := by
      ext ω
      exact and_congr_right fun begins => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, show coins ω σ.length = σ from begins]
    rw [Nat.add_zero, same]
    cases passes : test σ <;> simp [bitstringsOfLength, passes, coinMeasure_beginsWith]
  | succ k ih =>
    have split : beginsWith σ ∩ {ω | test (coins ω (σ.length + (k + 1))) = true} =
        beginsWith (σ ++ [false]) ∩ {ω | test (coins ω ((σ ++ [false]).length + k)) = true} ∪
          beginsWith (σ ++ [true]) ∩ {ω | test (coins ω ((σ ++ [true]).length + k)) = true} := by
      ext ω
      simp only [beginsWith_concat, List.length_append, List.length_singleton, Nat.add_right_comm _ 1 k,
        Nat.add_assoc, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases ω σ.length <;> simp
    have disjoint : Disjoint
        (beginsWith (σ ++ [false]) ∩ {ω | test (coins ω ((σ ++ [false]).length + k)) = true})
        (beginsWith (σ ++ [true]) ∩ {ω | test (coins ω ((σ ++ [true]).length + k)) = true}) := by
      refine Set.disjoint_left.mpr fun ω first second => ?_
      rw [beginsWith_concat] at first second
      exact Bool.false_ne_true (first.1.2.symm.trans second.1.2)
    rw [split, measure_union disjoint (measurableSet_beginsWith_inter _ _ (test · = true)), ih, ih,
      BitGenerator.Generator.countP_bitstrings_succ]
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
      Nat.cast_add, add_mul, Nat.add_assoc, Nat.add_comm 1 k]

/-- A string of `n` coins has as much weight as its `2 ^ k` continuations by `k` coins. -/
private theorem half_pow_eq (n k : ℕ) : (1 / 2 : ℝ) ^ n = 2 ^ k * (1 / 2) ^ (n + k) := by
  rw [pow_add, mul_left_comm, ← mul_pow]
  norm_num

/-- **A set of positive measure nearly fills some cylinder**: for every `r < 1` there is a string `σ` such that
the set holds more than the fraction `r` of the outcomes that begin with `σ`.  The set need not be
measurable. -/
theorem exists_dense_string {S : Set CantorSpace} (positive : coinMeasure S ≠ 0) {r : ℝ≥0∞} (small : r < 1) :
    ∃ σ : List Bool, r * (1 / 2) ^ σ.length < coinMeasure (S ∩ beginsWith σ) := by
  classical
  -- an open set around `S` that is little larger than `S`
  obtain ⟨U, around, isOpen, tight⟩ : ∃ U, S ⊆ U ∧ IsOpen U ∧ r * coinMeasure U < coinMeasure S := by
    have room : coinMeasure S < coinMeasure S / r := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inr (measure_ne_top _ _)) (Or.inr positive)]
      calc coinMeasure S * r < coinMeasure S * 1 :=
            ENNReal.mul_lt_mul_right positive (measure_ne_top _ _) small
        _ = coinMeasure S := mul_one _
    obtain ⟨U, around, isOpen, less⟩ := S.exists_isOpen_lt_of_lt _ room
    exact ⟨U, around, isOpen, ENNReal.mul_lt_of_lt_div' less⟩
  -- the outcomes whose first `n` coins already force them into `U`
  let forced (n : ℕ) : Set CantorSpace := {ω | PiNat.cylinder ω n ⊆ U}
  have mono : Monotone fun n => S ∩ forced n := fun n m le =>
    Set.inter_subset_inter_right S fun ω inside => (PiNat.cylinder_anti ω le).trans inside
  have fill : ⋃ n, S ∩ forced n = S := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n => Set.inter_subset_left) fun ω member => ?_
    obtain ⟨_, ⟨x, n, rfl⟩, near, inside⟩ :=
      (PiNat.isTopologicalBasis_cylinders fun _ => Bool).exists_subset_of_mem_open (around member) isOpen
    exact Set.mem_iUnion.mpr ⟨n, member, (PiNat.mem_cylinder_iff_eq.mp near).trans_subset inside⟩
  obtain ⟨n, large⟩ : ∃ n, r * coinMeasure U < coinMeasure (S ∩ forced n) := by
    rwa [← fill, mono.measure_iUnion, lt_iSup_iff] at tight
  by_contra! thin
  refine large.not_ge ?_
  let good : Finset (Fin n → Bool) := Finset.univ.filter fun bits => cylinderSet n bits ⊆ U
  have cover : S ∩ forced n ⊆ ⋃ bits ∈ good, S ∩ cylinderSet n bits := fun ω ⟨member, inside⟩ =>
    Set.mem_biUnion (x := prefixProj n ω) (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun ω' same => inside fun i less => same ⟨i, less⟩⟩)) ⟨member, fun _ => rfl⟩
  have disjoint : (good : Set (Fin n → Bool)).PairwiseDisjoint (cylinderSet n) :=
    fun _ _ _ _ different => Set.disjoint_left.mpr fun ω one other =>
      different (funext fun i => (one i).symm.trans (other i))
  calc coinMeasure (S ∩ forced n)
      ≤ coinMeasure (⋃ bits ∈ good, S ∩ cylinderSet n bits) := measure_mono cover
    _ ≤ ∑ bits ∈ good, coinMeasure (S ∩ cylinderSet n bits) := measure_biUnion_finset_le _ _
    _ ≤ ∑ bits ∈ good, r * coinMeasure (cylinderSet n bits) := Finset.sum_le_sum fun bits _ => by
        simpa [beginsWith_ofFn, coinMeasure_cylinderSet] using thin (List.ofFn bits)
    _ = r * coinMeasure (⋃ bits ∈ good, cylinderSet n bits) := by
        rw [measure_biUnion_finset disjoint fun bits _ => cylinderSet_measurable n bits, Finset.mul_sum]
    _ ≤ r * coinMeasure U := by
        gcongr
        exact Set.iUnion₂_subset fun bits member => (Finset.mem_filter.mp member).2

/-! ## Programs with coins, and the vote over their coins -/

/-- **A program with coins that gives final answers.**  `answer σ q` is what the program has said about
question `q`, if anything, after reading the coins `σ` one by one, hence after `σ.length` steps.  What it has
said stays said. -/
structure CoinProgram where
  /-- What has been said about a question after these coins, if anything. -/
  answer : List Bool → ℕ → Option Bool
  computable : Computable₂ answer
  final : ∀ {σ τ : List Bool} {q : ℕ} {b : Bool}, answer σ q = some b → σ <+: τ → answer τ q = some b

namespace CoinProgram

variable (M : CoinProgram) (σ : List Bool)

/-- The number of votes for the answer `b` to question `q`: how many strings of `k` coins lead the program to
this answer when they follow `σ`. -/
def votes (b : Bool) (q k : ℕ) : ℕ :=
  (bitstringsOfLength k).countP fun τ => decide (M.answer (σ ++ τ) q = some b)

/-- A program without coins can count the votes. -/
theorem computable_votes (b : Bool) : Computable₂ (M.votes σ b) := by
  have test : Computable₂ fun (input : ℕ × ℕ) (τ : List Bool) =>
      decide (M.answer (σ ++ τ) input.1 = some b) :=
    Primrec.eq.decide.to_comp.comp
      (M.computable.comp (Primrec.list_append.to_comp.comp (Computable.const σ) Computable.snd)
        (Computable.fst.comp Computable.fst)) (Computable.const (some b))
  exact (Primrec.list_length.to_comp.comp (Computable.list_filter'
    (bitstringsOfLength_primrec.to_comp.comp Computable.snd) test)).of_eq fun _ =>
      List.countP_eq_length_filter.symm

/-- A program without coins can tell whether more than a third of the `2 ^ k` votes agree on `b`. -/
theorem computablePred_agree (b : Bool) :
    ComputablePred fun input : ℕ × ℕ => 2 ^ input.2 < 3 * M.votes σ b input.1 input.2 := by
  have total : Computable fun k => 2 ^ k :=
    (Primrec.list_length.comp bitstringsOfLength_primrec).to_comp.of_eq bitstringsOfLength_length
  exact (Primrec.nat_lt.decide.to_comp.comp (total.comp Computable.snd)
    (Primrec.nat_mul.to_comp.comp (Computable.const 3) (M.computable_votes σ b))).computablePred

/-- The votes measure the outcomes that begin with `σ` and have led to the answer after `k` more coins. -/
theorem coinMeasure_votes (b : Bool) (q k : ℕ) :
    coinMeasure.real (beginsWith σ ∩ {ω | M.answer (coins ω (σ.length + k)) q = some b}) =
      M.votes σ b q k * (1 / 2) ^ (σ.length + k) := by
  have := congrArg ENNReal.toReal (coinMeasure_test (fun τ => decide (M.answer τ q = some b)) k σ)
  simpa [Measure.real, votes] using this

variable {M σ} {S : Set CantorSpace} {q : ℕ}

/-- When `S` holds more than three quarters of the outcomes that begin with `σ`, an answer that is never
given on `S` gets at most a third of the votes. -/
theorem votes_le (dense : 3 / 4 * (1 / 2) ^ σ.length < coinMeasure (S ∩ beginsWith σ)) {b : Bool}
    (never : ∀ ω ∈ S, ∀ n, M.answer (coins ω n) q ≠ some b) (k : ℕ) : 3 * M.votes σ b q k ≤ 2 ^ k := by
  have apart : Disjoint (S ∩ beginsWith σ)
      (beginsWith σ ∩ {ω | M.answer (coins ω (σ.length + k)) q = some b}) :=
    Set.disjoint_left.mpr fun ω inside said => never ω inside.1 _ said.2
  have room : coinMeasure.real (S ∩ beginsWith σ) +
      coinMeasure.real (beginsWith σ ∩ {ω | M.answer (coins ω (σ.length + k)) q = some b}) ≤
        coinMeasure.real (beginsWith σ) := by
    rw [← measureReal_union apart (measurableSet_beginsWith_inter _ _ (M.answer · q = some b))]
    exact measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left)
  have whole : coinMeasure.real (beginsWith σ) = (1 / 2) ^ σ.length := by
    simp [Measure.real, coinMeasure_beginsWith]
  have large : 3 / 4 * (1 / 2) ^ σ.length < coinMeasure.real (S ∩ beginsWith σ) := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono (measure_ne_top _ _) dense
  rw [M.coinMeasure_votes, whole, half_pow_eq σ.length k] at room
  rw [half_pow_eq σ.length k] at large
  have unit : (0 : ℝ) < (1 / 2) ^ (σ.length + k) := by positivity
  by_contra! more
  have above : (2 : ℝ) ^ k < 3 * M.votes σ b q k := by exact_mod_cast more
  nlinarith [mul_lt_mul_of_pos_right above unit, mul_pos (pow_pos (two_pos (α := ℝ)) k) unit]

/-- When `S` holds more than three quarters of the outcomes that begin with `σ`, and the question is always
answered on `S`, some answer gets more than a third of the votes at some length. -/
theorem exists_lt_votes (dense : 3 / 4 * (1 / 2) ^ σ.length < coinMeasure (S ∩ beginsWith σ))
    (always : ∀ ω ∈ S, ∃ n b, M.answer (coins ω n) q = some b) :
    ∃ k, 2 ^ k < 3 * M.votes σ true q k ∨ 2 ^ k < 3 * M.votes σ false q k := by
  let said (k : ℕ) (b : Bool) : Set CantorSpace :=
    beginsWith σ ∩ {ω | M.answer (coins ω (σ.length + k)) q = some b}
  have mono : Monotone fun k => said k true ∪ said k false := fun k m le =>
    have keep (b : Bool) : said k b ⊆ said m b := Set.inter_subset_inter_right _ fun ω now =>
      M.final now (BitGenerator.tapePrefix_mono ω (Nat.add_le_add_left le _))
    Set.union_subset_union (keep true) (keep false)
  have cover : S ∩ beginsWith σ ⊆ ⋃ k, said k true ∪ said k false := fun ω ⟨member, begins⟩ => by
    obtain ⟨n, b, now⟩ := always ω member
    have later : ω ∈ said n b := ⟨begins, M.final now (BitGenerator.tapePrefix_mono ω (Nat.le_add_left n _))⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    cases b with
    | true => exact Or.inl later
    | false => exact Or.inr later
  have many := dense.trans_le (measure_mono cover)
  rw [mono.measure_iUnion, lt_iSup_iff] at many
  obtain ⟨k, many⟩ := many
  refine ⟨k, ?_⟩
  have large : 3 / 4 * (1 / 2) ^ σ.length < coinMeasure.real (said k true ∪ said k false) := by
    simpa [Measure.real] using ENNReal.toReal_strict_mono (measure_ne_top _ _) many
  have sum := large.trans_le (measureReal_union_le _ _)
  rw [M.coinMeasure_votes, M.coinMeasure_votes, half_pow_eq σ.length k] at sum
  have unit : (0 : ℝ) < (1 / 2) ^ (σ.length + k) := by positivity
  by_contra! few
  have yes : (3 * M.votes σ true q k : ℝ) ≤ 2 ^ k := by exact_mod_cast few.1
  have no : (3 * M.votes σ false q k : ℝ) ≤ 2 ^ k := by exact_mod_cast few.2
  nlinarith [mul_le_mul_of_nonneg_right yes unit.le, mul_le_mul_of_nonneg_right no unit.le,
    mul_pos (pow_pos (two_pos (α := ℝ)) k) unit]

end CoinProgram

/-! ## Coins do not separate -/

/-- **Coins do not separate what computation cannot separate.**  Let no computable set contain `P` and avoid
`Q`.  Then with probability zero a program with coins answers every question, never says no to a member of `P`
and never says yes to a member of `Q`. -/
theorem coinMeasure_separates_eq_zero {P Q : ℕ → Prop}
    (inseparable : ¬ ∃ R : ℕ → Prop, ComputablePred R ∧ (∀ e, P e → R e) ∧ ∀ e, Q e → ¬ R e)
    (M : CoinProgram) :
    coinMeasure {ω | (∀ q, ∃ n b, M.answer (coins ω n) q = some b) ∧
      (∀ q n, P q → M.answer (coins ω n) q ≠ some false) ∧
      (∀ q n, Q q → M.answer (coins ω n) q ≠ some true)} = 0 := by
  by_contra positive
  obtain ⟨σ, dense⟩ := exists_dense_string positive (r := 3 / 4)
    (ENNReal.div_lt_of_lt_mul (by norm_num))
  have stops (q : ℕ) := CoinProgram.exists_lt_votes (M := M) dense fun ω inside => inside.1 q
  -- the length at which the vote on a question ends, and its result
  have ends : Computable fun q => Nat.find (stops q) := Computable.find
    (((Primrec.or.to_comp.comp (M.computablePred_agree σ true).decide
      (M.computablePred_agree σ false).decide).of_eq fun _ => (Bool.decide_or _ _).symm).computablePred) stops
  refine inseparable ⟨fun q => 2 ^ Nat.find (stops q) < 3 * M.votes σ true q (Nat.find (stops q)),
    ((M.computablePred_agree σ true).decide.comp (Computable.id.pair ends)).computablePred,
    fun q yes => ?_, fun q no => ?_⟩
  · exact (Nat.find_spec (stops q)).resolve_right
      (CoinProgram.votes_le dense (fun ω inside n => inside.2.1 q n yes) _).not_gt
  · exact (CoinProgram.votes_le dense (fun ω inside n => inside.2.2 q n no) _).not_gt

/-- **Coins do not answer as a model does.**  Let the output classes of a rule system be inseparable along a
list of closed questions.  Then with probability zero a program with coins answers the whole list as some
model of the clocked theory with both separator clauses does. -/
theorem coinMeasure_answers_theory_eq_zero {S : ClockedMachine.System} {q : ℕ → EqFree.BTree}
    (inseparable : ClockedMachine.InseparableAlong S q) (d : Bool) (M : CoinProgram) :
    coinMeasure {ω | (∀ e, ∃ n b, M.answer (coins ω n) e = some b) ∧
      ∃ I : ClockedMachine.Structure, ClockedMachine.Theory S ⟨d, true, true⟩ I ∧
        ∀ e n b, M.answer (coins ω n) e = some b →
          (I.sep (ClockedMachine.term I (q e)) ↔ b = true)} = 0 := by
  refine measure_mono_null ?_ (coinMeasure_separates_eq_zero inseparable M)
  rintro ω ⟨always, I, model, agrees⟩
  refine ⟨always, fun e n first said => ?_, fun e n second said => ?_⟩
  · exact Bool.false_ne_true ((agrees e n false said).mp (model.sep_of_reach rfl first))
  · exact model.not_sep_of_reach rfl second ((agrees e n true said).mpr rfl)

/-! ## Controls -/

/-- When a computable set does contain `P` and avoid `Q`, a program succeeds with probability one; it needs
no coins. -/
theorem exists_coinProgram_of_separable {P Q : ℕ → Prop}
    (separable : ∃ R : ℕ → Prop, ComputablePred R ∧ (∀ e, P e → R e) ∧ ∀ e, Q e → ¬ R e) :
    ∃ M : CoinProgram, coinMeasure {ω | (∀ q, ∃ n b, M.answer (coins ω n) q = some b) ∧
      (∀ q n, P q → M.answer (coins ω n) q ≠ some false) ∧
      (∀ q n, Q q → M.answer (coins ω n) q ≠ some true)} = 1 := by
  obtain ⟨R, computable, inP, inQ⟩ := separable
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp computable
  let M : CoinProgram :=
    { answer := fun _ q => some (f q)
      computable := Computable.option_some.comp (hf.comp Computable.snd)
      final := fun said _ => said }
  refine ⟨M, ?_⟩
  refine (congrArg coinMeasure (Set.eq_univ_of_forall fun ω => ?_)).trans measure_univ
  refine ⟨fun q => ⟨0, f q, rfl⟩, fun q n first said => ?_, fun q n second said => ?_⟩
  · exact Bool.false_ne_true ((Option.some.inj said).symm.trans (inP q first))
  · exact inQ q second (Option.some.inj said)

/-- The program that never answers is never wrong, whatever `P` and `Q` are. -/
theorem exists_coinProgram_silent :
    ∃ M : CoinProgram, ∀ P Q : ℕ → Prop,
      coinMeasure {ω | (∀ q n, P q → M.answer (coins ω n) q ≠ some false) ∧
        (∀ q n, Q q → M.answer (coins ω n) q ≠ some true)} = 1 := by
  let M : CoinProgram :=
    { answer := fun _ _ => none
      computable := Computable.const none
      final := fun said _ => said }
  refine ⟨M, fun P Q => ?_⟩
  refine (congrArg coinMeasure (Set.eq_univ_of_forall fun ω => ?_)).trans measure_univ
  exact ⟨fun _ _ _ => Option.some_ne_none _ ∘ Eq.symm, fun _ _ _ => Option.some_ne_none _ ∘ Eq.symm⟩

end Mettapedia.Computability.EffectivelyClosed
