module

public import Mettapedia.ProbabilityTheory.BayesianInference.ExpectationMaximization
public import Mettapedia.Logic.MarkovLogicAbstract
public import Mettapedia.PLN.WorldModel.EvidenceContracts

/-!
# Expected evidence: the EM step of a finite latent model as world-model revision

An allocation `q : I → Prob S` divides each observation `data i` among the latent
values. The E-step of EM is the allocation by exact posteriors
(`posteriorShares`). Credited to the latent value `s` with its share `q i s`,
observation `i` is a fractional sample of `data i` (`caseSource`). The state of
`s` is the revision of these samples (`latentState`, a `MassState` world model),
and the evidence it gives the query `o` is `expectedEvidence q data s o`: the
expected numbers of observations equal to `o` and different from `o`.

* **Shares** (`occupancySource_allocated`, `caseSource_evidence_total_sum`,
  `expectedEvidence_total_sum`): an observation's shares make up its whole mass,
  its fractional samples over all latent values total one sample for every
  query, and across latent values the evidence for any query totals the number
  of observations.
* **Expected evidence is revision** (`expectedEvidence_eq_sum`,
  `expectedEvidence_eq_evidence`): it is the sum, in binary evidence, of the
  evidence of each fractional sample, and it is the evidence the world model of
  `s` gives `o`.
* **The M-step reads out strength** (`mStep_channel_eq_strength`,
  `mStep_channel_eq_queryStrength`, `mStep_prior_eq_queryStrength`): the counts
  model `mStep` has the strength of the expected evidence as its channel and the
  strength of the occupancy world model as its prior.
* **The M-step maximizes the Q score** (`qScore_mStep_sub`, `qScore_le_mStep`):
  against any model positive wherever the allocation puts mass, the counts model
  leads by the number of observations times a divergence.
* **EM is monotone** (`logLikelihood_le_emStep`), by
  `ExpectationMaximization.Model.generalized_step`.
* **Crisp allocations give ledger evidence** (`expectedEvidence_dirac`): crediting
  each observation wholly to one latent value gives the ledger evidence
  (`EvidenceContracts.ledgerEvidence`) of the observations credited to it, so
  expected evidence is ledger evidence with fractional credit.

At a latent value credited with no observation the strength is undetermined, and
the counts model keeps a given fallback channel; one EM step keeps the old one.
That latent value has prior zero, so the fallback enters neither the likelihood
(`mStep_observationMass`) nor the Q score (`qScore_eq_sum_jointCount`,
`mStep_joint`), and the next E-step gives it share zero (`eStep_mStep_eq_zero`).

The positivity hypothesis of the Q bound is needed because `Real.log 0 = 0`
scores an impossible term as zero (`Controls.qBound_fails_unsupported`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.WorldModel.ExpectedEvidence

open Mettapedia.InformationTheory
open Mettapedia.InformationTheory.FiniteRV
open Mettapedia.ProbabilityTheory
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.ExpectationMaximization
open Mettapedia.PLN.Evidence
open Mettapedia.Logic.MarkovLogicAbstract
open Mettapedia.PLN.WorldModel.EvidenceSpaces (Evidence sampleEvidence)
open Mettapedia.PLN.WorldModel.EvidenceContracts (ledgerEvidence)
open scoped ENNReal

variable {S O I : Type*} [Fintype S] [Fintype I]

/-! ## Finite revision of binary evidence -/

private theorem evidence_sum_pos {ι : Type*} (t : Finset ι) (e : ι → BinaryEvidence) :
    (∑ i ∈ t, e i).pos = ∑ i ∈ t, (e i).pos := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t fresh ih => rw [Finset.sum_insert fresh, Finset.sum_insert fresh, ← ih]; rfl

private theorem evidence_sum_neg {ι : Type*} (t : Finset ι) (e : ι → BinaryEvidence) :
    (∑ i ∈ t, e i).neg = ∑ i ∈ t, (e i).neg := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t fresh ih => rw [Finset.sum_insert fresh, Finset.sum_insert fresh, ← ih]; rfl

private theorem evidence_sum_total {ι : Type*} (t : Finset ι) (e : ι → BinaryEvidence) :
    (∑ i ∈ t, e i).total = ∑ i ∈ t, (e i).total := by
  simp only [BinaryEvidence.total, evidence_sum_pos, evidence_sum_neg, Finset.sum_add_distrib]

private theorem counts_sum_neg {ι : Type*} (t : Finset ι) (e : ι → Evidence ℕ) :
    (∑ i ∈ t, e i).neg = ∑ i ∈ t, (e i).neg := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t fresh ih =>
      rw [Finset.sum_insert fresh, Finset.sum_insert fresh, Evidence.add_neg, ih]

/-- The evidence of a world-model state listing one source per index. -/
private theorem evidence_map {Q : Type*} (source : I → MassSemantics Q) (query : Q) :
    BinaryWorldModel.evidence (Finset.univ.val.map source : MassState Q) query =
      ∑ i, (source i).binaryMass query := by
  change MassState.evidence _ query = _
  simp only [MassState.evidence, Multiset.map_map]
  rfl

/-! ## Allocations and their shares -/

section Allocation

variable (q : I → Prob S)

/-- Expected number of observations credited to the latent value `s`. -/
noncomputable def latentCount (s : S) : ℝ := ∑ i, (q i).1 s

theorem latentCount_nonneg (s : S) : 0 ≤ latentCount q s :=
  Finset.sum_nonneg fun i _ => (q i).2.1 s

omit [Fintype I] in
/-- No observation credits more than itself to one latent value. -/
theorem share_le_one (i : I) (s : S) : (q i).1 s ≤ 1 :=
  (Finset.single_le_sum (fun t _ => (q i).2.1 t) (Finset.mem_univ s)).trans_eq (q i).2.2

/-- The expected counts of the latent values add up to the number of observations. -/
theorem sum_latentCount : ∑ s, latentCount q s = Fintype.card I := by
  unfold latentCount
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (q i).2.2]
  simp

/-- Observation `i` as a source over latent values: total mass one, of which the share
`q i s` is credited to `s`. -/
noncomputable def occupancySource (i : I) : MassSemantics S where
  queryMass s := ENNReal.ofReal ((q i).1 s)
  totalMass := 1
  queryMass_le_total s := ENNReal.ofReal_le_one.2 (share_le_one q i s)
  totalMass_ne_top := ENNReal.one_ne_top

/-- The occupancy world model: every observation's allocation, revised together. -/
noncomputable def occupancyState : MassState S := Finset.univ.val.map (occupancySource q)

omit [Fintype I] in
/-- **An observation is fully allocated**: its shares over the latent values make up its
whole mass. -/
theorem occupancySource_allocated (i : I) :
    ∑ s, (occupancySource q i).queryMass s = (occupancySource q i).totalMass := by
  simp only [occupancySource]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => (q i).2.1 s, (q i).2.2, ENNReal.ofReal_one]

variable [DecidableEq O] (data : I → O)

/-- Expected number of observations equal to `o` credited to the latent value `s`. -/
noncomputable def jointCount (s : S) (o : O) : ℝ := ∑ i, if data i = o then (q i).1 s else 0

omit [Fintype I] in
private theorem ite_share_nonneg (i : I) (s : S) (o : O) :
    0 ≤ if data i = o then (q i).1 s else 0 := by
  split_ifs
  exacts [(q i).2.1 s, le_rfl]

theorem jointCount_nonneg (s : S) (o : O) : 0 ≤ jointCount q data s o :=
  Finset.sum_nonneg fun i _ => ite_share_nonneg q data i s o

theorem jointCount_le_latentCount (s : S) (o : O) : jointCount q data s o ≤ latentCount q s :=
  Finset.sum_le_sum fun i _ => by
    split_ifs
    exacts [le_rfl, (q i).2.1 s]

/-- An observation's share in a latent value is part of the joint count of its own value. -/
theorem share_le_jointCount (i : I) (s : S) : (q i).1 s ≤ jointCount q data s (data i) := by
  have single := Finset.single_le_sum (fun j _ => ite_share_nonneg q data j s (data i))
    (Finset.mem_univ i)
  simpa [jointCount] using single

theorem sum_jointCount [Fintype O] (s : S) : ∑ o, jointCount q data s o = latentCount q s := by
  unfold jointCount latentCount
  rw [Finset.sum_comm]
  simp

/-- A positive joint count comes from an observation of that value with a positive share. -/
theorem exists_share_of_jointCount_pos {s : S} {o : O} (pos : 0 < jointCount q data s o) :
    ∃ i, data i = o ∧ 0 < (q i).1 s := by
  obtain ⟨i, -, hi⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ => ite_share_nonneg q data i s o).1 pos
  split_ifs at hi with same
  · exact ⟨i, same, hi⟩
  · exact absurd hi (lt_irrefl 0)

/-- **A fractional sample**: observation `i`, credited to the latent value `s` with its share
`q i s`, is a sample of `data i` of mass `q i s`. -/
noncomputable def caseSource (s : S) (i : I) : MassSemantics O where
  queryMass o := if data i = o then ENNReal.ofReal ((q i).1 s) else 0
  totalMass := ENNReal.ofReal ((q i).1 s)
  queryMass_le_total o := by split_ifs <;> simp
  totalMass_ne_top := ENNReal.ofReal_ne_top

/-- The world-model state of the latent value `s`: every observation's fractional sample
credited to `s`, revised together. -/
noncomputable def latentState (s : S) : MassState O := Finset.univ.val.map (caseSource q data s)

/-- **Expected evidence** for the query `o` at the latent value `s`: the shares credited to `s`
of observations equal to `o` support it, and those of the other observations refute it. -/
noncomputable def expectedEvidence (s : S) (o : O) : BinaryEvidence where
  pos := ∑ i, if data i = o then ENNReal.ofReal ((q i).1 s) else 0
  neg := ∑ i, if data i ≠ o then ENNReal.ofReal ((q i).1 s) else 0

omit [Fintype I] in
/-- The evidence of one fractional sample: its share supports `o` if the observation is `o`,
and refutes `o` otherwise. -/
theorem caseSource_binaryMass (s : S) (i : I) (o : O) :
    (caseSource q data s i).binaryMass o =
      if data i = o then ⟨ENNReal.ofReal ((q i).1 s), 0⟩ else ⟨0, ENNReal.ofReal ((q i).1 s)⟩ := by
  unfold MassSemantics.binaryMass caseSource
  by_cases same : data i = o <;> simp [same]

omit [Fintype I] in
/-- **An observation is counted once**: for every query, the evidence of its fractional
samples over all latent values totals one sample. -/
theorem caseSource_evidence_total_sum (i : I) (o : O) :
    ∑ s, ((caseSource q data s i).binaryMass o).total = 1 := by
  simp only [MassSemantics.binaryMass_total, caseSource]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => (q i).2.1 s, (q i).2.2, ENNReal.ofReal_one]

/-- **Expected evidence is revision**: it is the sum, in binary evidence, of the evidence of
each observation's fractional sample. -/
theorem expectedEvidence_eq_sum (s : S) (o : O) :
    expectedEvidence q data s o = ∑ i, (caseSource q data s i).binaryMass o := by
  apply BinaryEvidence.ext'
  · rw [evidence_sum_pos]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [caseSource_binaryMass]
    split_ifs <;> rfl
  · rw [evidence_sum_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [caseSource_binaryMass]
    split_ifs <;> simp_all

/-- **Expected evidence is the world model's evidence**: the state of `s` gives `o` exactly the
expected evidence. -/
theorem expectedEvidence_eq_evidence (s : S) (o : O) :
    expectedEvidence q data s o = BinaryWorldModel.evidence (latentState q data s) o := by
  rw [expectedEvidence_eq_sum, latentState, evidence_map]

theorem expectedEvidence_pos (s : S) (o : O) :
    (expectedEvidence q data s o).pos = ENNReal.ofReal (jointCount q data s o) := by
  simp only [expectedEvidence, jointCount]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ite_share_nonneg q data i s o]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The total expected evidence at `s` is its expected count, whatever the query. -/
theorem expectedEvidence_total (s : S) (o : O) :
    (expectedEvidence q data s o).total = ENNReal.ofReal (latentCount q s) := by
  simp only [BinaryEvidence.total, expectedEvidence, latentCount]
  rw [← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun i _ => (q i).2.1 s]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

/-- **Conservation**: for every query, the expected evidence over all latent values totals the
number of observations. -/
theorem expectedEvidence_total_sum (o : O) :
    ∑ s, (expectedEvidence q data s o).total = Fintype.card I := by
  simp_rw [expectedEvidence_total]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => latentCount_nonneg q s, sum_latentCount,
    ENNReal.ofReal_natCast]

/-- **Crisp allocations give ledger evidence**: when each observation is credited wholly to one
latent value, the expected evidence at `s` is the ledger evidence of the observations credited
to `s`. -/
theorem expectedEvidence_dirac [DecidableEq S] (assign : I → S) (s : S) (o : O) :
    expectedEvidence (fun i => Prob.dirac (assign i)) data s o =
      ⟨(ledgerEvidence data (fun w => decide (w = o))
          (Finset.univ.filter fun i => assign i = s)).pos,
        (ledgerEvidence data (fun w => decide (w = o))
          (Finset.univ.filter fun i => assign i = s)).neg⟩ := by
  apply BinaryEvidence.ext'
  · change _ = ((Evidence.posHom (ledgerEvidence data _ _) : ℕ) : ℝ≥0∞)
    rw [ledgerEvidence, map_sum, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases same : data i = o <;> by_cases credited : assign i = s
    all_goals
      have credited' : s = assign i ↔ assign i = s := eq_comm
      simp [same, credited, credited', sampleEvidence, Evidence.positive, Evidence.negative,
        Evidence.posHom]
  · change _ = ((ledgerEvidence data _ _).neg : ℝ≥0∞)
    rw [ledgerEvidence, counts_sum_neg, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases same : data i = o <;> by_cases credited : assign i = s
    all_goals
      have credited' : s = assign i ↔ assign i = s := eq_comm
      simp [same, credited, credited', sampleEvidence, Evidence.positive, Evidence.negative]

end Allocation

/-! ## The M-step: the counts model -/

section MStep

variable [Fintype O] [DecidableEq O] [Nonempty I] (q : I → Prob S) (data : I → O)
  (fallback : S → Prob O)

private theorem card_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos

/-- **The counts model** of an allocation: the prior of `s` is its expected frequency
`latentCount q s / card I`, and the channel of `s` gives `o` the fraction
`jointCount q data s o / latentCount q s` of the observations credited to `s`. A latent value
credited with no observation keeps the `fallback` channel. -/
noncomputable def mStep : Model S O where
  prior := ⟨fun s => latentCount q s / Fintype.card I,
    fun s => div_nonneg (latentCount_nonneg q s) (Nat.cast_nonneg _), by
      rw [← Finset.sum_div, sum_latentCount, div_self card_pos.ne']⟩
  channel s :=
    if zero : latentCount q s = 0 then fallback s
    else ⟨fun o => jointCount q data s o / latentCount q s,
      fun o => div_nonneg (jointCount_nonneg q data s o) (latentCount_nonneg q s), by
        rw [← Finset.sum_div, sum_jointCount, div_self zero]⟩

theorem mStep_prior (s : S) :
    (mStep q data fallback).prior.1 s = latentCount q s / Fintype.card I := rfl

theorem mStep_channel {s : S} (credited : latentCount q s ≠ 0) (o : O) :
    ((mStep q data fallback).channel s).1 o = jointCount q data s o / latentCount q s := by
  simp only [mStep, dite_eq_right credited]

theorem mStep_channel_of_eq_zero {s : S} (uncredited : latentCount q s = 0) :
    (mStep q data fallback).channel s = fallback s := by
  simp only [mStep, dite_eq_left uncredited]

/-- **The channel is the strength of the expected evidence**, at every latent value credited
with some observation. -/
theorem mStep_channel_eq_strength {s : S} (credited : latentCount q s ≠ 0) (o : O) :
    ((mStep q data fallback).channel s).1 o =
      (BinaryEvidence.toStrength (expectedEvidence q data s o)).toReal := by
  have total : (expectedEvidence q data s o).total ≠ 0 := by
    rw [expectedEvidence_total, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_le_of_ne (latentCount_nonneg q s) (Ne.symm credited)
  rw [mStep_channel q data fallback credited, BinaryEvidence.toStrength, ite_eq_right total,
    expectedEvidence_pos, expectedEvidence_total, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (jointCount_nonneg q data s o),
    ENNReal.toReal_ofReal (latentCount_nonneg q s)]

/-- **The channel is the strength view of the world model** of each credited latent value. -/
theorem mStep_channel_eq_queryStrength {s : S} (credited : latentCount q s ≠ 0) (o : O) :
    ((mStep q data fallback).channel s).1 o =
      (BinaryWorldModel.queryStrength (latentState q data s) o).toReal := by
  rw [mStep_channel_eq_strength q data fallback credited, BinaryWorldModel.queryStrength,
    ← expectedEvidence_eq_evidence]

/-- **The prior is the strength view of the occupancy world model.** -/
theorem mStep_prior_eq_queryStrength (s : S) :
    (mStep q data fallback).prior.1 s =
      (BinaryWorldModel.queryStrength (occupancyState q) s).toReal := by
  have total : (BinaryWorldModel.evidence (occupancyState q) s).total = Fintype.card I := by
    rw [occupancyState, evidence_map, evidence_sum_total]
    simp [MassSemantics.binaryMass_total, occupancySource]
  have pos : (BinaryWorldModel.evidence (occupancyState q) s).pos =
      ENNReal.ofReal (latentCount q s) := by
    rw [occupancyState, evidence_map, evidence_sum_pos, latentCount,
      ENNReal.ofReal_sum_of_nonneg fun i _ => (q i).2.1 s]
    rfl
  have nonzero : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [mStep_prior, BinaryWorldModel.queryStrength, BinaryEvidence.toStrength, total,
    ite_eq_right nonzero, pos, ENNReal.toReal_div, ENNReal.toReal_ofReal (latentCount_nonneg q s),
    ENNReal.toReal_natCast]

/-- The joint law of the counts model is the expected joint frequency; the fallback does not
enter it. -/
theorem mStep_joint (s : S) (o : O) :
    (mStep q data fallback).prior.1 s * (mStep q data fallback).likelihood o s =
      jointCount q data s o / Fintype.card I := by
  by_cases credited : latentCount q s = 0
  · have zero : jointCount q data s o = 0 :=
      le_antisymm (credited ▸ jointCount_le_latentCount q data s o) (jointCount_nonneg q data s o)
    rw [mStep_prior, credited, zero, zero_div, zero_mul]
  · rw [Model.likelihood, mStep_prior, mStep_channel q data fallback credited]
    field_simp

/-- **The counts model predicts the empirical frequencies**: under any allocation, it gives each
observation value the fraction of observations equal to it, whatever the fallback. -/
theorem mStep_observationMass (y : O) :
    (mStep q data fallback).observationMass y =
      ((Finset.univ.filter fun i => data i = y).card : ℝ) / Fintype.card I := by
  rw [Model.observationMass, BayesianInference.evidence]
  simp_rw [mStep_joint]
  rw [← Finset.sum_div]
  congr 1
  unfold jointCount
  rw [Finset.sum_comm]
  have each : ∀ i, (∑ s, if data i = y then (q i).1 s else 0) = if data i = y then (1 : ℝ) else 0 :=
    fun i => by by_cases h : data i = y <;> simp [h, (q i).2.2]
  simp_rw [each]
  rw [Finset.sum_boole]

/-- A latent value credited with no observation has prior zero, so the next E-step gives it
share zero. -/
theorem eStep_mStep_eq_zero {s : S} (uncredited : latentCount q s = 0) (y : O)
    (possible : 0 < (mStep q data fallback).observationMass y) :
    ((mStep q data fallback).eStep y possible).1 s = 0 := by
  change (mStep q data fallback).prior.1 s * (mStep q data fallback).likelihood y s /
    (mStep q data fallback).observationMass y = 0
  rw [mStep_prior, uncredited, zero_div, zero_mul, zero_div]

/-- The counts model is positive wherever the allocation puts mass. -/
theorem mStep_supported (i : I) :
    SupportedBy (q i) fun s => (mStep q data fallback).prior.1 s *
      (mStep q data fallback).likelihood (data i) s := by
  intro s share
  change 0 < (mStep q data fallback).prior.1 s * (mStep q data fallback).likelihood (data i) s
  rw [mStep_joint]
  exact div_pos (share.trans_le (share_le_jointCount q data i s)) card_pos

end MStep

/-! ## The M-step maximizes the Q score -/

section QScore

variable [Fintype O] [DecidableEq O] (q : I → Prob S) (data : I → O)

/-- The Q score of any model depends on the allocation only through the expected joint counts. -/
theorem qScore_eq_sum_jointCount (model : Model S O) :
    model.qScore data q = ∑ x : S × O,
      jointCount q data x.1 x.2 * Real.log (model.prior.1 x.1 * model.likelihood x.2 x.1) := by
  unfold Model.qScore Model.completeScore
  rw [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [jointCount, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- A positive expected joint count is a supported point of every model positive wherever the
allocation puts mass. -/
theorem jointCount_supported (new : Model S O)
    (support : ∀ i, SupportedBy (q i) fun s => new.prior.1 s * new.likelihood (data i) s)
    {s : S} {o : O} (pos : 0 < jointCount q data s o) :
    0 < new.prior.1 s * new.likelihood o s := by
  obtain ⟨i, same, share⟩ := exists_share_of_jointCount_pos q data pos
  rw [← same]
  exact support i s share

omit [Fintype I] [DecidableEq O] in
/-- Every model's joint law has total mass one. -/
theorem sum_joint (model : Model S O) :
    ∑ x : S × O, model.prior.1 x.1 * model.likelihood x.2 x.1 = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ s, ∑ o, model.prior.1 s * model.likelihood o s = ∑ s, model.prior.1 s :=
        Finset.sum_congr rfl fun s _ => by
          rw [← Finset.mul_sum, show ∑ o, model.likelihood o s = 1 from (model.channel s).2.2,
            mul_one]
    _ = 1 := model.prior.2.2

variable [Nonempty I] (fallback : S → Prob O)

/-- **The Q gap is a divergence**: against any model positive wherever the allocation puts mass,
the counts model leads by the number of observations times the divergence of the expected joint
frequencies from that model's joint law. -/
theorem qScore_mStep_sub (new : Model S O)
    (support : ∀ i, SupportedBy (q i) fun s => new.prior.1 s * new.likelihood (data i) s) :
    (mStep q data fallback).qScore data q - new.qScore data q =
      Fintype.card I * klSum (fun x : S × O => jointCount q data x.1 x.2 / Fintype.card I)
        (fun x => new.prior.1 x.1 * new.likelihood x.2 x.1) := by
  rw [qScore_eq_sum_jointCount, qScore_eq_sum_jointCount, ← Finset.sum_sub_distrib, klSum_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mStep_joint]
  have card : (Fintype.card I : ℝ) ≠ 0 := card_pos.ne'
  rcases (jointCount_nonneg q data x.1 x.2).lt_or_eq with pos | zero
  · have model := jointCount_supported q data new support pos
    rw [Real.log_div (div_pos pos card_pos).ne' model.ne']
    field_simp
  · rw [← zero]
    simp

/-- **The M-step maximizes the Q score** over every model positive wherever the allocation puts
mass. -/
theorem qScore_le_mStep (new : Model S O)
    (support : ∀ i, SupportedBy (q i) fun s => new.prior.1 s * new.likelihood (data i) s) :
    new.qScore data q ≤ (mStep q data fallback).qScore data q := by
  have frequencies : ∑ x : S × O, jointCount q data x.1 x.2 / Fintype.card I = 1 := by
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [sum_jointCount]
    rw [sum_latentCount, div_self card_pos.ne']
  have divergence := klSumOn_nonneg Finset.univ
    (fun x : S × O => jointCount q data x.1 x.2 / Fintype.card I)
    (fun x => new.prior.1 x.1 * new.likelihood x.2 x.1)
    (fun x _ => div_nonneg (jointCount_nonneg q data x.1 x.2) card_pos.le)
    (fun x _ => mul_nonneg (new.prior.2.1 x.1) (new.likelihood_nonneg x.2 x.1))
    (fun x _ pos => jointCount_supported q data new support
      ((div_pos_iff_of_pos_right card_pos).1 pos))
    (by rw [sum_joint, frequencies])
  have gap := qScore_mStep_sub q data fallback new support
  have scaled := mul_nonneg (card_pos (I := I)).le divergence
  rw [← klSum_eq_klSumOn_univ] at scaled
  linarith

end QScore

/-! ## One EM step -/

section EM

variable [Fintype O] [DecidableEq O]

/-- **The E-step allocation**: each observation's exact posterior over the latent values. -/
noncomputable def posteriorShares (old : Model S O) (data : I → O)
    (possible : ∀ i, 0 < old.observationMass (data i)) : I → Prob S :=
  fun i => old.eStep (data i) (possible i)

omit [Fintype I] [DecidableEq O] in
/-- The posterior puts mass only where the model's joint density is positive. -/
theorem posteriorShares_supported (old : Model S O) (data : I → O)
    (possible : ∀ i, 0 < old.observationMass (data i)) (i : I) :
    SupportedBy (posteriorShares old data possible i)
      fun s => old.prior.1 s * old.likelihood (data i) s :=
  fun _ share => (div_pos_iff_of_pos_right (possible i)).1 share

variable [Nonempty I]

/-- **One EM step**: the counts model of the posterior allocation, keeping the old channel at
latent values credited with no observation. -/
noncomputable def emStep (old : Model S O) (data : I → O)
    (possible : ∀ i, 0 < old.observationMass (data i)) : Model S O :=
  mStep (posteriorShares old data possible) data old.channel

/-- **EM never decreases the likelihood.** -/
theorem logLikelihood_le_emStep (old : Model S O) (data : I → O)
    (possible : ∀ i, 0 < old.observationMass (data i)) :
    old.logLikelihood data ≤ (emStep old data possible).logLikelihood data := by
  refine old.generalized_step (emStep old data possible) data possible (fun i => ?_)
    (mStep_supported (posteriorShares old data possible) data old.channel)
    (qScore_le_mStep (posteriorShares old data possible) data old.channel old
      (posteriorShares_supported old data possible))
  rw [emStep, mStep_observationMass]
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)) card_pos

end EM

/-! ## Controls -/

namespace Controls

/-- A coin landing `true` with probability `p`. -/
noncomputable def coin (p : ℝ) (low : 0 ≤ p) (high : p ≤ 1) : Prob Bool :=
  ⟨fun b => if b then p else 1 - p, fun b => by cases b <;> simp [low, high], by simp⟩

/-- Latent `true` emits `true` with probability `3/4`, latent `false` with probability `1/4`,
under a uniform prior. -/
noncomputable def old : Model Bool Bool where
  prior := coin (1 / 2) (by norm_num) (by norm_num)
  channel s := coin (if s then 3 / 4 else 1 / 4) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)

theorem old_observationMass (y : Bool) : old.observationMass y = 1 / 2 := by
  cases y <;>
    simp [Model.observationMass, BayesianInference.evidence, Model.likelihood, old, coin] <;>
    norm_num

theorem old_posterior (y : Bool) (possible : 0 < old.observationMass y) (s : Bool) :
    (old.eStep y possible).1 s = if s = y then 3 / 4 else 1 / 4 := by
  change old.prior.1 s * old.likelihood y s / old.observationMass y = _
  rw [old_observationMass]
  cases s <;> cases y <;> simp [Model.likelihood, old, coin] <;> norm_num

/-! ### Positive control: every hypothesis holds, and the step strictly improves -/

/-- Three observations: `true`, `true`, `false`. -/
def data : Fin 3 → Bool := ![true, true, false]

theorem possible : ∀ i, 0 < old.observationMass (data i) := fun i => by
  rw [old_observationMass]
  norm_num

/-- The hypothesis of the Q bound holds for `new := old` at the E-step allocation. -/
theorem old_supported :
    ∀ i, SupportedBy (posteriorShares old data possible i)
      fun s => old.prior.1 s * old.likelihood (data i) s :=
  posteriorShares_supported old data possible

theorem latentCount_true : latentCount (posteriorShares old data possible) true = 7 / 4 := by
  simp [latentCount, posteriorShares, old_posterior, Fin.sum_univ_three, data]
  norm_num

theorem jointCount_true_true :
    jointCount (posteriorShares old data possible) data true true = 3 / 2 := by
  simp [jointCount, posteriorShares, old_posterior, Fin.sum_univ_three, data]
  norm_num

/-- The EM step moves the prior of `true` from `1/2` to `7/12`. -/
theorem emStep_prior_true : (emStep old data possible).prior.1 true = 7 / 12 := by
  rw [emStep, mStep_prior, latentCount_true]
  norm_num

/-- After the step, latent `true` emits `true` with probability `6/7`; before, with `3/4`. -/
theorem emStep_channel_true : ((emStep old data possible).channel true).1 true = 6 / 7 := by
  rw [emStep, mStep_channel _ _ _ (by rw [latentCount_true]; norm_num), latentCount_true,
    jointCount_true_true]
  norm_num

/-- The strength of the expected evidence for emitting `true` at latent `true` is `6/7`. -/
theorem expectedEvidence_strength_true :
    (BinaryEvidence.toStrength
      (expectedEvidence (posteriorShares old data possible) data true true)).toReal = 6 / 7 := by
  rw [← mStep_channel_eq_strength _ _ old.channel (by rw [latentCount_true]; norm_num)]
  exact emStep_channel_true

/-- After the step, each observation value is predicted with its empirical frequency. -/
theorem emStep_observationMass (y : Bool) :
    (emStep old data possible).observationMass y = if y then 2 / 3 else 1 / 3 := by
  rw [emStep, mStep_observationMass]
  cases y
  · rw [show (Finset.univ.filter fun i => data i = false).card = 1 by decide]
    norm_num
  · rw [show (Finset.univ.filter fun i => data i = true).card = 2 by decide]
    norm_num

theorem old_logLikelihood : old.logLikelihood data = Real.log (1 / 8) := by
  simp only [Model.logLikelihood, old_observationMass, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, Real.log_pow]

theorem emStep_logLikelihood :
    (emStep old data possible).logLikelihood data = Real.log (4 / 27) := by
  simp only [Model.logLikelihood, emStep_observationMass, Fin.sum_univ_three]
  simp only [data, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ite_true, Bool.false_eq_true, ite_false]
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- **The EM step strictly increases the log-likelihood here.** -/
theorem emStep_strictly_improves :
    old.logLikelihood data < (emStep old data possible).logLikelihood data := by
  rw [old_logLikelihood, emStep_logLikelihood]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-! ### Negative control: a model zero where the E-step puts mass breaks the Q bound -/

/-- One observation: `true`. -/
def data₁ : Fin 1 → Bool := fun _ => true

theorem possible₁ : ∀ i, 0 < old.observationMass (data₁ i) := fun i => by
  rw [old_observationMass]
  norm_num

/-- Certain that the latent value is `true` and that it emits `true`. -/
noncomputable def certain : Model Bool Bool where
  prior := Prob.dirac true
  channel _ := Prob.dirac true

/-- The E-step credits the single observation `3/4` to latent `true` and `1/4` to latent
`false`. -/
theorem share₁ (s : Bool) :
    (posteriorShares old data₁ possible₁ 0).1 s = if s then 3 / 4 else 1 / 4 := by
  rw [posteriorShares, old_posterior]
  cases s <;> simp [data₁]

/-- `certain` is zero where the E-step puts mass: latent `false` has share `1/4` and prior
zero. -/
theorem certain_unsupported :
    ¬ ∀ i, SupportedBy (posteriorShares old data₁ possible₁ i)
      fun s => certain.prior.1 s * certain.likelihood (data₁ i) s := fun support => by
  have positive := support 0 false (by rw [share₁]; norm_num)
  simp [certain, Model.likelihood] at positive

/-- The Q score of `certain` is `0`. Its term at latent `false` is `(1/4) * Real.log 0`, which
`Real.log 0 = 0` scores as zero; the expected complete-data log probability it stands for is
`-∞`. -/
theorem certain_qScore : certain.qScore data₁ (posteriorShares old data₁ possible₁) = 0 := by
  simp [Model.qScore, Model.completeScore, certain, Model.likelihood, data₁]

theorem emStep_qScore₁ :
    (emStep old data₁ possible₁).qScore data₁ (posteriorShares old data₁ possible₁) =
      3 / 4 * Real.log (3 / 4) + 1 / 4 * Real.log (1 / 4) := by
  have counts : ∀ s, jointCount (posteriorShares old data₁ possible₁) data₁ s true =
      if s then 3 / 4 else 1 / 4 := fun s => by
    simp [jointCount, data₁, share₁]
  simp only [Model.qScore, Model.completeScore, Fin.sum_univ_one, Fintype.sum_bool]
  rw [emStep, mStep_joint, mStep_joint, share₁, share₁]
  simp only [data₁, counts, Fintype.card_fin]
  norm_num

/-- **Without positivity the Q bound fails**: `certain` violates the positivity hypothesis and its
Q score exceeds the Q score of the EM step. -/
theorem qBound_fails_unsupported :
    ¬ (∀ i, SupportedBy (posteriorShares old data₁ possible₁ i)
        fun s => certain.prior.1 s * certain.likelihood (data₁ i) s) ∧
      (emStep old data₁ possible₁).qScore data₁ (posteriorShares old data₁ possible₁) <
        certain.qScore data₁ (posteriorShares old data₁ possible₁) := by
  refine ⟨certain_unsupported, ?_⟩
  rw [certain_qScore, emStep_qScore₁]
  have first := Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have second := Real.log_neg (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  nlinarith

end Controls

end Mettapedia.PLN.WorldModel.ExpectedEvidence
