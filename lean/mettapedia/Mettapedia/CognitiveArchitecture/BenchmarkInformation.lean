module

public import Mettapedia.CognitiveArchitecture.DelegatedChoice
public import Mettapedia.ProbabilityTheory.BayesianInference.ExperimentDecision

/-!
# What a finite benchmark can distinguish

A type specifies the behaviour under study, including any tools, memory and
controller held fixed by the experiment. A world specifies the other side of
the interaction. The probability of a trace includes every round of the
protocol. The examiner chooses which part of the trace to retain.

We separate three questions. Can a single observation identify a trait?
How much Shannon information does a report discard? When does the discarded
detail change an optimal response, such as which repair to try?
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.CognitiveArchitecture.BenchmarkInformation

open Mettapedia.InformationTheory
open Mettapedia.InformationTheory.FiniteRV
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.DecisionValueOfInformation
open Mettapedia.CognitiveArchitecture.InformationAndChoice
open Mettapedia.CognitiveArchitecture.DelegatedChoice

variable {Θ W T R A : Type*}

/-- A decoder exists precisely when every shared observation forces the
same label. Use equality of report laws for population identifiability,
or positive probability for identification in one run. -/
theorem decoder_iff [Nonempty A] (possible : Θ → R → Prop) (label : Θ → A) :
    (∃ read : R → A, ∀ θ r, possible θ r → read r = label θ) ↔
      ∀ r θ φ, possible θ r → possible φ r → label θ = label φ := by
  classical
  constructor
  · rintro ⟨read, h⟩ r θ φ hθ hφ
    exact (h θ r hθ).symm.trans (h φ r hφ)
  · intro agree
    have choose (r : R) : ∃ a, ∀ θ, possible θ r → a = label θ := by
      by_cases h : ∃ θ, possible θ r
      · exact ⟨label h.choose, fun θ ht => agree r h.choose θ h.choose_spec ht⟩
      · exact ⟨Classical.arbitrary A, fun θ ht => (h ⟨θ, ht⟩).elim⟩
    exact ⟨fun r => (choose r).choose, fun θ r => (choose r).choose_spec θ⟩

/-- Count the histories on a *single* public view that need pairwise
incompatible responses. A visible log belongs in the view. -/
theorem memory_bound {M : Type*} [Fintype W] [Fintype M]
    (view : W → R) (remember : W → M) (act : R → M → A) (ok : W → A → Prop)
    (works : ∀ w, ok w (act (view w) (remember w)))
    (hidden : ∀ w v, view w = view v)
    (apart : ∀ w v a, ok w a → ok v a → w = v) :
    Fintype.card W ≤ Fintype.card M := by
  refine Fintype.card_le_of_injective remember ?_
  intro w v eq
  have hw := works w
  rw [hidden w v, eq] at hw
  exact apart w v _ hw (works v)

section Readout

variable [Fintype T] [Fintype R] [DecidableEq R]

/-- Draw the scenario, then run the interaction in that scenario.
The scoring rule can use the scenario even if the agent cannot. -/
def reports [Fintype W] (worlds : Prob W) (run : Θ → W → Prob T)
    (score : W → T → R) (θ : Θ) : Prob R :=
  worlds.bind fun w => (run θ w).coarsen (score w)

/-- Include the scenario in the full record to apply the readout laws
below to a scenario-dependent score. -/
theorem reports_eq_coarsen [Fintype W] (worlds : Prob W) (run : Θ → W → Prob T)
    (score : W → T → R) (θ : Θ) :
    reports worlds run score θ =
      (joint worlds (run θ)).coarsen (fun wt => score wt.1 wt.2) := by
  apply Subtype.ext
  funext r
  simp only [reports, Prob.bind_apply, Prob.coarsen_apply, pushforward_eq_sum_ite,
    Fintype.sum_prod_type, joint_apply, Finset.mul_sum, mul_ite, mul_zero]

/-- Agreement is needed only on scenarios of positive probability. -/
theorem indistinguishable [Fintype W] (worlds : Prob W) (run : Θ → W → Prob T)
    (score : W → T → R) (θ φ : Θ)
    (agree : ∀ w, 0 < worlds.1 w →
      (run θ w).coarsen (score w) = (run φ w).coarsen (score w)) :
    reports worlds run score θ = reports worlds run score φ := by
  apply Subtype.ext
  funext r
  simp only [reports, Prob.bind_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (worlds.2.1 w).eq_or_lt with h | h
  · simp [← h]
  · rw [agree w h]

variable [Fintype Θ] (prior : Prob Θ) (run : Θ → Prob T) (score : T → R)

/-- Exact information discarded by the score, in nats. The two
observations can be arbitrarily dependent. -/
theorem discarded_information [DecidableEq Θ] [DecidableEq T] :
    expectedInformationGain prior run =
      expectedInformationGain prior (fun θ => (run θ).coarsen score) +
      condMutualInfo (joint prior run).1 Prod.fst (score ∘ Prod.snd) Prod.snd := by
  let μ := joint prior run
  let pair (z : Θ × T) := (score z.2, z.2)
  have he : mutualInfo μ.1 Prod.fst pair = mutualInfo μ.1 Prod.fst Prod.snd :=
    le_antisymm (mutualInfo_map_right_le μ.1 μ.2.1 Prod.fst Prod.snd (fun t => (score t, t)))
      (mutualInfo_map_right_le μ.1 μ.2.1 Prod.fst pair Prod.snd)
  rw [expectedInformationGain_eq_mutualInfo, expectedInformationGain_eq_mutualInfo,
    joint_coarsen_eq_pushforward, mutualInfo_of_pushforward]
  exact he.symm.trans (mutualInfo_pair_eq μ.1 μ.2.1 Prod.fst (score ∘ Prod.snd) Prod.snd)

/-- A decision using a score is the same decision on the original trace
with its input restricted to the score. -/
theorem risk_on_report (loss : Θ → A → ℝ) (read : R → A) :
    signalRisk (decisionExperiment prior (fun θ => (run θ).coarsen score) loss) read =
    signalRisk (decisionExperiment prior run loss) (read ∘ score) := by
  unfold signalRisk
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [decisionExperiment, joint_apply, mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun z => prior.1 θ * z)
    (Prob.coarsen_expectation (run θ) score (fun r => loss θ (read r)))

/-- The expected loss strictly increases exactly when there is a score
for which the original traces have no common optimal remedy. -/
theorem strict_loss_iff (loss : Θ → A → ℝ) (fine : T → A) (coarse : R → A)
    (hf : IsRiskMinimizing (decisionExperiment prior run loss) fine)
    (hc : IsRiskMinimizing
      (decisionExperiment prior (fun θ => (run θ).coarsen score) loss) coarse) :
    signalRisk (decisionExperiment prior run loss) fine <
      signalRisk (decisionExperiment prior (fun θ => (run θ).coarsen score) loss) coarse ↔
    ¬ ∀ r, ∃ a, ∀ t, score t = r → ∀ b,
      cell (decisionExperiment prior run loss) t a ≤ cell (decisionExperiment prior run loss) t b := by
  let d := decisionExperiment prior run loss
  have best : Best d (fun table => table ∘ score) coarse := by
    intro q
    simpa only [risk_on_report, d] using hc q
  rw [risk_on_report, ← table_lossless_iff d score coarse best fine hf]
  exact (lt_iff_le_and_ne.trans (and_iff_right (hf (coarse ∘ score)))).trans ne_comm

end Readout

section FollowUp

/- The examiner sees x, then either stops or pays to learn y. The joint
law may correlate x and y arbitrarily. This comparison assumes a fixed
population and loss. A probe which changes the subject's target state
requires a model of its consequences. Charges add to expected loss.
There is no shared hard constraint coupling the choices across branches. -/
variable {X Y : Type*} [Fintype Θ] [Fintype X] [Fintype Y]
variable (d : DecisionExperiment Θ (X × Y) A)

/-- A loss contribution already weighted by the probability of reaching x. -/
def stopLoss (x : X) (a : A) := ∑ y, cell d (x, y) a
def followLoss (x : X) (p : X × Y → A) := ∑ y, cell d (x, y) (p (x, y))

/-- The expected charge contributed by a branch. It can include the
different costs of successful responses, refusals and timeouts. -/
def charge (price : Θ → X × Y → ℝ) (x : X) :=
  ∑ y, ∑ θ, d.jointWeight θ (x, y) * price θ (x, y)

def FirstBest (q : X → A) := ∀ x a, stopLoss d x (q x) ≤ stopLoss d x a

omit [Fintype X] in
theorem first_exists [Fintype A] [Nonempty A] : ∃ q, FirstBest d q := by
  have choose (x : X) : ∃ a, ∀ b, stopLoss d x a ≤ stopLoss d x b := by
    obtain ⟨a, _, best⟩ := Finset.exists_min_image Finset.univ (stopLoss d x)
      ⟨Classical.arbitrary A, Finset.mem_univ _⟩
    exact ⟨a, fun b => best b (Finset.mem_univ b)⟩
  exact ⟨fun x => (choose x).choose, fun x => (choose x).choose_spec⟩

variable {d} {q : X → A} {p : X × Y → A}

theorem follow_le (hp : IsRiskMinimizing d p) (x : X) (a : A) :
    followLoss d x p ≤ stopLoss d x a :=
  Finset.sum_le_sum fun y _ => (optimal_iff_cells d p).mp hp (x, y) a

/-- Different failure causes may warrant the same remedy, including when
several remedies are tied. A null branch cannot force a follow-up. -/
theorem skip_iff (hq : FirstBest d q) (hp : IsRiskMinimizing d p) (x : X) :
    followLoss d x p = stopLoss d x (q x) ↔
      ∃ a, ∀ y b, cell d (x, y) a ≤ cell d (x, y) b := by
  have fine := (optimal_iff_cells d p).mp hp
  constructor
  · intro eq
    have same := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ) (fun y _ => fine (x, y) (q x))).mp eq
    exact ⟨q x, fun y b => (same y (Finset.mem_univ y)) ▸ fine (x, y) b⟩
  · rintro ⟨a, ha⟩
    exact le_antisymm (follow_le hp x _) ((hq x a).trans
      (Finset.sum_le_sum fun y _ => ha y _))

def staged (ask : X → Bool) (first : X → A) (both : X × Y → A) (s : X × Y) :=
  if ask s.1 then both s else first s.1

variable (d) (price : Θ → X × Y → ℝ)

def total (ask : X → Bool) (first : X → A) (both : X × Y → A) :=
  signalRisk d (staged ask first both) + ∑ x, if ask x then charge d price x else 0

theorem total_branches (ask : X → Bool) (first : X → A) (both : X × Y → A) :
    total d price ask first both =
      ∑ x, if ask x then followLoss d x both + charge d price x
           else stopLoss d x (first x) := by
  rw [total, signal_cells, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by
    cases h : ask x <;> simp [staged, h, followLoss, stopLoss]

/-- At a tie, finish now. The comparison uses the same units for the
reduction in expected loss and the price of another experiment. -/
def askAgain (first : X → A) (both : X × Y → A) (x : X) : Bool :=
  decide (followLoss d x both + charge d price x < stopLoss d x (first x))

variable {d} {price}

/-- Optimize over all two-round policies, including competitors using
different remedies and selecting different branches for follow-up. -/
theorem askAgain_optimal (hq : FirstBest d q) (hp : IsRiskMinimizing d p)
    (ask : X → Bool) (first : X → A) (both : X × Y → A) :
    total d price (askAgain d price q p) q p ≤ total d price ask first both := by
  rw [total_branches, total_branches]
  refine Finset.sum_le_sum fun x _ => ?_
  have h₁ := hq x (first x)
  have h₂ : followLoss d x p ≤ followLoss d x both :=
    Finset.sum_le_sum fun y _ => (optimal_iff_cells d p).mp hp (x, y) _
  simp only [askAgain, decide_eq_true_eq]
  split_ifs <;> linarith

/-- This includes the policy of running the next round only after a pass.
It preserves the quality of the best decision exactly under this condition
on the omitted branches. The policy need not preserve Shannon information. -/
theorem selective_lossless_iff (hq : FirstBest d q) (hp : IsRiskMinimizing d p)
    (ask : X → Bool) :
    signalRisk d (staged ask q p) = signalRisk d p ↔
      ∀ x, ask x = false → ∃ a, ∀ y b, cell d (x, y) a ≤ cell d (x, y) b := by
  have hle (x : X) : followLoss d x p ≤ followLoss d x (staged ask q p) := by
    cases h : ask x
    · simpa only [followLoss, stopLoss, staged, h, Bool.false_eq_true, ite_false] using
        follow_le hp x (q x)
    · simp [followLoss, staged, h]
  rw [eq_comm, signal_cells, signal_cells, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change ((∑ x, followLoss d x p) = ∑ x, followLoss d x (staged ask q p)) ↔ _
  rw [Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun x _ => hle x)]
  simp only [Finset.mem_univ, forall_const]
  apply forall_congr'
  intro x
  rw [← skip_iff hq hp x]
  cases h : ask x <;> simp [followLoss, stopLoss, staged, h]

end FollowUp

end Mettapedia.CognitiveArchitecture.BenchmarkInformation
