module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mettapedia.GSLT.Causality.DoCalculus.ExchangeDelete
public import Mettapedia.GSLT.Causality.DoCalculus.RegimeGraph

/-!
# Regime variables carry the do-calculus

An intervention on `Z` is conditioning on a regime parent. Each vertex `v` of
`Z` gains a parent `F_v` with two values: `idle` keeps the conditional table,
and `force` replaces that table by the point mass of the intervention.
The joint of `do(Z = z)` is the augmented joint conditioned on every regime
in `Z` taking `force`, up to the positive finite prior of those regimes;
the observational joint is the same augmentation conditioned on `idle`.

Both Rule 2 (action/observation exchange) and Rule 3 (insertion/deletion of
actions) of Pearl's do-calculus follow from a single Dawid–Pearl regime
invariance theorem (`regime_condMass_eq_of_dsep`): d-separation of `Y` from
`F_Z` given observed coordinates `C` equates the `do(X ∪ Z)` and `do(X)`
conditional masses of `Y` given `C`.

## References

- A. P. Dawid, *Influence Diagrams for Causal Modelling and Inference*,
  International Statistical Review 70(2):161–189, 2002 (regime-indicator
  augmentation of causal DAGs).
- J. Pearl, *Causal Diagrams for Empirical Research*, Biometrika
  82(4):669–688, 1995; *Causality: Models, Reasoning, and Inference*,
  2nd ed., Cambridge University Press, 2009, §3.4 (the three rules of the
  do-calculus).
- S. L. Lauritzen, *Causal Inference from Graphical Models*, in *Complex
  Stochastic Systems*, Chapman & Hall/CRC, 2001 (augmented-DAG conditional
  independence characterization of interventional invariance).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.DoCalculus

open Mettapedia.ProbabilityTheory.BayesianNetworks
open Mettapedia.ProbabilityTheory.BayesianNetworks.DiscreteLocalMarkov
open BayesianNetwork
open DirectedGraph
open DSeparation
open MeasureTheory
open scoped BigOperators ENNReal

/-- Idle keeps the conditional table. `force` replaces it by a point mass. -/
inductive Regime where
  | idle
  | force
  deriving DecidableEq, Inhabited

instance : Fintype Regime where
  elems := {Regime.idle, Regime.force}
  complete r := by cases r <;> simp

instance : MeasurableSpace Regime := ⊤

def regimeBool : Regime ≃ Bool where
  toFun
    | .idle => false
    | .force => true
  invFun
    | false => .idle
    | true => .force
  left_inv r := by cases r <;> rfl
  right_inv b := by cases b <;> rfl

lemma half_sums : ∑ _r : Regime, (2 : ℝ≥0∞)⁻¹ = 1 := by
  have hswap : ∑ _r : Regime, (2 : ℝ≥0∞)⁻¹ = ∑ _b : Bool, (2 : ℝ≥0∞)⁻¹ :=
    (Equiv.sum_comp regimeBool.symm fun _ => (2 : ℝ≥0∞)⁻¹).symm
  rw [hswap, Fintype.sum_bool, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

noncomputable def halfRegime : PMF Regime :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) half_sums

variable {V : Type} [Fintype V] [DecidableEq V]

variable (β : Type) [Fintype β] [DecidableEq β] [Inhabited β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [StandardBorelSpace β]

/-- Observed vertices keep the model alphabet. Regime vertices are binary. -/
abbrev augState : AugV V → Type
  | .obs _ => β
  | .regime _ => Regime

instance (a : AugV V) : Fintype (augState β a) := by cases a <;> infer_instance
instance (a : AugV V) : Inhabited (augState β a) := by cases a <;> infer_instance
instance (a : AugV V) : MeasurableSpace (augState β a) := by cases a <;> infer_instance
instance (a : AugV V) : MeasurableSingletonClass (augState β a) := by cases a <;> infer_instance
instance (a : AugV V) : StandardBorelSpace (augState β a) := by cases a <;> infer_instance

def obsOf (ω : ∀ a : AugV V, augState β a) : V → β :=
  fun v => ω (AugV.obs v)

def regimeOf (ω : ∀ a : AugV V, augState β a) : V → Regime :=
  fun v => ω (AugV.regime v)

def joinAug (p : (V → β) × (V → Regime)) : ∀ a : AugV V, augState β a
  | .obs v => p.1 v
  | .regime v => p.2 v

def augSplit : (∀ a : AugV V, augState β a) ≃ ((V → β) × (V → Regime)) where
  toFun ω := (obsOf β ω, regimeOf β ω)
  invFun := joinAug β
  left_inv ω := by funext a; cases a <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

variable (graph : DirectedGraph V) [DecidableRel graph.edges]
variable (hAcyclic : graph.IsAcyclic)

abbrev augNet (X Z : Finset V) : BayesianNetwork (AugV V) where
  graph := ga graph X Z
  acyclic := ga_acyclic graph hAcyclic X Z
  stateSpace := augState β
  measurableSpace := fun _ => inferInstance

instance (X Z : Finset V) :
    StandardBorelSpace ((augNet β graph hAcyclic X Z).JointSpace) :=
  StandardBorelSpace.pi_countable

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma regimeParent_mem {X Z : Finset V} {v : V} (hvZ : v ∈ Z) (hvX : v ∉ X) :
    AugV.regime v ∈ (augNet β graph hAcyclic X Z).parents (AugV.obs v) := by
  simpa [BayesianNetwork.parents, DirectedGraph.parents] using ga_regime_at graph X Z hvZ hvX

def copiedAssign {X Z : Finset V} {v : V}
    (pa : (augNet β graph hAcyclic X Z).ParentAssignment (AugV.obs v))
    (hvX : v ∉ X) :
    (network (β := β) graph hAcyclic).ParentAssignment v :=
  fun u hu =>
    pa (AugV.obs u) <| by
      have hedge : graph.edges u v := by
        simpa [network, BayesianNetwork.parents, DirectedGraph.parents] using hu
      simpa [BayesianNetwork.parents, DirectedGraph.parents] using
        (ga_obs_edge graph X Z).2 ⟨hedge, hvX⟩

noncomputable def augCPT
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (X Z : Finset V) (x z : V → β) :
    (augNet β graph hAcyclic X Z).DiscreteCPT where
  cpt
    | .regime _, _ => halfRegime
    | .obs v, pa =>
        if hvX : v ∈ X then
          PMF.pure (x v)
        else if hvZ : v ∈ Z then
          if _hforce : pa (AugV.regime v) (regimeParent_mem β graph hAcyclic hvZ hvX) =
              Regime.force then
            PMF.pure (z v)
          else
            cpt.cpt v (copiedAssign β graph hAcyclic pa hvX)
        else
          cpt.cpt v (copiedAssign β graph hAcyclic pa hvX)

lemma aug_parts_disjoint :
    Disjoint (Finset.univ.image (AugV.obs : V → AugV V))
      (Finset.univ.image (AugV.regime : V → AugV V)) := by
  rw [Finset.disjoint_left]
  intro a hobs hreg
  rcases Finset.mem_image.mp hobs with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hreg with ⟨_, _, h⟩
  cases h

lemma aug_univ :
    (Finset.univ : Finset (AugV V)) =
      Finset.univ.image AugV.obs ∪ Finset.univ.image AugV.regime := by
  ext a; cases a <;> simp

omit [Fintype V] [DecidableEq V] in
lemma obs_injective {u v : V} (h : AugV.obs u = AugV.obs v) : u = v := by cases h; rfl

omit [Fintype V] [DecidableEq V] in
lemma regime_injective {u v : V} (h : AugV.regime u = AugV.regime v) : u = v := by cases h; rfl

lemma prod_aug (f : AugV V → ℝ≥0∞) :
    ∏ a, f a = (∏ v, f (AugV.obs v)) * (∏ v, f (AugV.regime v)) := by
  rw [aug_univ, Finset.prod_union aug_parts_disjoint,
    Finset.prod_image (fun _ _ _ _ h => obs_injective h),
    Finset.prod_image (fun _ _ _ _ h => regime_injective h)]

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma aug_regime_node
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (X Z : Finset V) (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace) (v : V) :
    DiscreteCPT.nodeProb (augCPT β graph hAcyclic cpt X Z x z) ω (AugV.regime v) =
      (2 : ℝ≥0∞)⁻¹ := by
  unfold DiscreteCPT.nodeProb DiscreteCPT.parentAssignOfConfig augCPT halfRegime
  simp [PMF.ofFintype_apply]

omit [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma aug_regime_prod
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (X Z : Finset V) (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace) :
    ∏ v, DiscreteCPT.nodeProb (augCPT β graph hAcyclic cpt X Z x z) ω (AugV.regime v) =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V := by
  simp only [aug_regime_node β graph hAcyclic cpt X Z x z ω]
  rw [Finset.prod_const, Finset.card_univ]

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma aug_obs_force
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (_hXZ : Disjoint X Z) (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace)
    (hreg : ∀ v ∈ Z, regimeOf β ω v = Regime.force) (v : V) :
    DiscreteCPT.nodeProb (augCPT β graph hAcyclic cpt X Z x z) ω (AugV.obs v) =
      truncatedFactor graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (obsOf β ω) v := by
  simp only [DiscreteCPT.nodeProb, DiscreteCPT.parentAssignOfConfig, augCPT]
  by_cases hvX : v ∈ X
  · rw [dif_pos hvX, PMF.pure_apply, truncatedFactor,
      doFinset_eq_some (Finset.mem_union_left Z hvX)]
    simp [mergeAssign, hvX, obsOf]
  · by_cases hvZ : v ∈ Z
    · have hr : ω (AugV.regime v) = Regime.force := by simpa [regimeOf] using hreg v hvZ
      rw [dif_neg hvX, dif_pos hvZ]
      unfold copiedAssign DiscreteCPT.parentAssignOfConfig
      split
      · rw [PMF.pure_apply, truncatedFactor, doFinset_eq_some (Finset.mem_union_right X hvZ)]
        have hzv : mergeAssign X x z v = z v := by simp [mergeAssign, hvX]
        by_cases hEq : ω (AugV.obs v) = z v <;> simp [obsOf, hzv, hEq]
      · rename_i hneg; exact absurd hr hneg
    · have hnot : v ∉ X ∪ Z := by simp [hvX, hvZ]
      rw [dif_neg hvX, dif_neg hvZ, truncatedFactor, doFinset_eq_none hnot]
      unfold cptAt; congr

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma aug_obs_idle
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace)
    (hreg : ∀ v ∈ Z, regimeOf β ω v = Regime.idle) (v : V) :
    DiscreteCPT.nodeProb (augCPT β graph hAcyclic cpt X Z x z) ω (AugV.obs v) =
      truncatedFactor graph hAcyclic cpt (doFinset X x) (obsOf β ω) v := by
  simp only [DiscreteCPT.nodeProb, DiscreteCPT.parentAssignOfConfig, augCPT]
  by_cases hvX : v ∈ X
  · rw [dif_pos hvX, PMF.pure_apply, truncatedFactor, doFinset_eq_some hvX]
    by_cases hEq : ω (AugV.obs v) = x v <;> simp [obsOf, hEq]
  · by_cases hvZ : v ∈ Z
    · have hr : ω (AugV.regime v) = Regime.idle := by simpa [regimeOf] using hreg v hvZ
      rw [dif_neg hvX, dif_pos hvZ]
      unfold copiedAssign DiscreteCPT.parentAssignOfConfig
      split
      · rename_i hforce; rw [hr] at hforce; cases hforce
      · rw [truncatedFactor, doFinset_eq_none hvX]
        unfold cptAt toParentAssignment parentFunOf obsOf; rfl
    · rw [dif_neg hvX, dif_neg hvZ, truncatedFactor, doFinset_eq_none hvX]
      unfold cptAt; congr

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
private lemma aug_weight_of_obs
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z : V → β) (doSpec : V → Option β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace)
    (hobs : ∀ v : V, DiscreteCPT.nodeProb (augCPT β graph hAcyclic cpt X Z x z) ω (AugV.obs v) =
      truncatedFactor graph hAcyclic cpt doSpec (obsOf β ω) v) :
    (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V * truncatedWeight graph hAcyclic cpt doSpec (obsOf β ω) := by
  unfold DiscreteCPT.jointWeight truncatedWeight
  rw [prod_aug, aug_regime_prod β graph hAcyclic cpt X Z x z ω, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun v _ => hobs v

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma aug_weight_force
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (hXZ : Disjoint X Z) (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace)
    (hreg : ∀ v ∈ Z, regimeOf β ω v = Regime.force) :
    (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V *
        truncatedWeight graph hAcyclic cpt
          (doFinset (X ∪ Z) (mergeAssign X x z)) (obsOf β ω) :=
  aug_weight_of_obs β graph hAcyclic cpt x z _ ω
    (aug_obs_force β graph hAcyclic cpt hXZ x z ω hreg)

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma aug_weight_idle
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace)
    (hreg : ∀ v ∈ Z, regimeOf β ω v = Regime.idle) :
    (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω =
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V *
        truncatedWeight graph hAcyclic cpt (doFinset X x) (obsOf β ω) :=
  aug_weight_of_obs β graph hAcyclic cpt x z _ ω
    (aug_obs_idle β graph hAcyclic cpt x z ω hreg)

/-- Sum of the indicator of one fixed regime pattern on `Z`. -/
lemma regimePattern_mass (target : Regime) (Z : Finset V) :
    ∑ r : V → Regime, (if ∀ v ∈ Z, r v = target then (1 : ℝ≥0∞) else 0) ≠ 0 ∧
      ∑ r : V → Regime, (if ∀ v ∈ Z, r v = target then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
  let ind : (V → Regime) → ℝ≥0∞ := fun r => if ∀ v ∈ Z, r v = target then 1 else 0
  have hge : (1 : ℝ≥0∞) ≤ ∑ r, ind r := by
    have hterm : ind (fun _ => target) = 1 := by simp [ind]
    rw [← hterm]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
  have hle : ∑ r, ind r ≤ ∑ _ : V → Regime, (1 : ℝ≥0∞) :=
    Finset.sum_le_sum fun r _ => by simp only [ind]; split_ifs <;> [exact le_rfl; exact bot_le]
  refine ⟨fun h0 => one_ne_zero (le_antisymm (hge.trans_eq h0) bot_le),
    ne_top_of_le_ne_top ?_ hle⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top

lemma const_ne (Z : Finset V) (target : Regime) :
    let mass := ∑ r : V → Regime, (if ∀ v ∈ Z, r v = target then (1 : ℝ≥0∞) else 0)
    (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V * mass ≠ 0 ∧
      (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V * mass ≠ ⊤ := by
  intro mass
  have hmass := regimePattern_mass target Z
  have hpow0 : (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V ≠ 0 :=
    ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num)) _
  have hpowTop : (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V ≠ ⊤ :=
    ENNReal.pow_ne_top_iff.mpr (Or.inl (ENNReal.inv_ne_top.mpr (by norm_num)))
  exact ⟨mul_ne_zero hpow0 hmass.1, ENNReal.mul_ne_top hpowTop hmass.2⟩

omit [Fintype β] [DecidableEq β] [Inhabited β] [StandardBorelSpace β]
  [MeasurableSingletonClass β] [DecidableRel graph.edges] in
lemma mem_assignEvent
    (X Z : Finset V) {S : Finset (AugV V)}
    (xS : ∀ p : ((S : Set (AugV V))),
      (augNet β graph hAcyclic X Z).stateSpace p.1)
    (ω : (augNet β graph hAcyclic X Z).JointSpace) :
    ω ∈ assignEvent (bn := augNet β graph hAcyclic X Z) S xS ↔
      restrictToSet (bn := augNet β graph hAcyclic X Z) (S : Set (AugV V)) ω = xS := by
  rw [assignEvent, eventOfConstraints_constraintsOfRestrict]
  simp [Set.mem_preimage, Set.mem_singleton_iff]

/-! ## Slice of the augmented joint -/

abbrev obsImage (S : Finset V) : Finset (AugV V) :=
  Finset.image AugV.obs S

abbrev regimeImage (Z : Finset V) : Finset (AugV V) :=
  Finset.image AugV.regime Z

/-- Read the anchor on observed coordinates. The regime branch is unused. -/
def obsRead (S : Finset V) (anchor : V → β)
    (p : ((obsImage S : Finset (AugV V)) : Set (AugV V))) : augState β p.1 :=
  match p.1 with
  | .obs v => anchor v
  | .regime _ => Regime.idle

/-- Read one regime value on the regime coordinates. The observed branch is unused. -/
def regimeRead (Z : Finset V) (target : Regime)
    (p : ((regimeImage Z : Finset (AugV V)) : Set (AugV V))) : augState β p.1 :=
  match p.1 with
  | .obs _ => default
  | .regime _ => target

omit [Fintype V] [Fintype β] [Inhabited β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] hAcyclic in
lemma regime_mem_image {Z : Finset V} {v : V} :
    AugV.regime v ∈ regimeImage Z ↔ v ∈ Z := by
  constructor
  · intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, hu, heq⟩; cases heq; exact hu
  · intro hmem; exact Finset.mem_image.mpr ⟨v, hmem, rfl⟩

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma restrict_obs_iff (X Z S : Finset V) (anchor : V → β)
    (ω : (augNet β graph hAcyclic X Z).JointSpace) :
    restrictToSet (bn := augNet β graph hAcyclic X Z)
        ((obsImage S : Finset (AugV V)) : Set (AugV V)) ω = obsRead β S anchor ↔
      ∀ v ∈ S, obsOf β ω v = anchor v := by
  constructor
  · intro h v hv
    have hv' : AugV.obs v ∈ obsImage S := obs_mem_image.2 hv
    simpa [restrictToSet, obsRead, obsOf] using congrFun h ⟨AugV.obs v, Finset.mem_coe.mpr hv'⟩
  · intro h; ext ⟨a, ha⟩
    cases a with
    | obs v =>
        simp [restrictToSet, obsRead]
        simpa [obsOf] using h v (obs_mem_image.1 (Finset.mem_coe.mp ha))
    | regime _ =>
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨_, _, heq⟩; cases heq

omit [Fintype V] [Fintype β] [DecidableEq β] [MeasurableSingletonClass β]
  [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma restrict_regime_iff (X Z0 Z : Finset V) (target : Regime)
    (ω : (augNet β graph hAcyclic X Z0).JointSpace) :
    restrictToSet (bn := augNet β graph hAcyclic X Z0)
        ((regimeImage Z : Finset (AugV V)) : Set (AugV V)) ω =
      regimeRead β Z target ↔
      ∀ v ∈ Z, regimeOf β ω v = target := by
  constructor
  · intro h v hv
    have hv' : AugV.regime v ∈ regimeImage Z := (regime_mem_image (Z := Z)).2 hv
    simpa [restrictToSet, regimeRead, regimeOf] using
      congrFun h ⟨AugV.regime v, Finset.mem_coe.mpr hv'⟩
  · intro h; ext ⟨a, ha⟩
    cases a with
    | regime v =>
        simp [restrictToSet, regimeRead]
        simpa [regimeOf] using h v ((regime_mem_image (Z := Z)).1 (Finset.mem_coe.mp ha))
    | obs _ =>
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨_, _, heq⟩; cases heq

/-- Prior mass of one regime pattern on `Z`, including the free regimes. -/
noncomputable def regimeConst (Z : Finset V) (target : Regime) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V *
    ∑ r : V → Regime, if ∀ v ∈ Z, r v = target then (1 : ℝ≥0∞) else 0

lemma regimeConst_spec (Z : Finset V) (target : Regime) :
    regimeConst Z target ≠ 0 ∧ regimeConst Z target ≠ ⊤ :=
  const_ne Z target

omit [DecidableEq β] [Inhabited β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma measurable_aug (X Z : Finset V)
    (s : Set ((augNet β graph hAcyclic X Z).JointSpace)) : MeasurableSet s := by
  rw [show s = ⋃ ω ∈ s, {ω} by ext; simp]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun ω _ => measurableSet_singleton ω

omit [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
private lemma slice_sum_regime
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z anchor : V → β) (S : Finset V) (target : Regime)
    (doSpec : V → Option β)
    (hweight : ∀ ω : (augNet β graph hAcyclic X Z).JointSpace,
      (∀ v ∈ Z, regimeOf β ω v = target) →
        (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω =
          (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V *
            truncatedWeight graph hAcyclic cpt doSpec (obsOf β ω)) :
    (∑ ω : (augNet β graph hAcyclic X Z).JointSpace,
        if agreesOn S anchor (obsOf β ω) = true ∧
            ∀ v ∈ Z, regimeOf β ω v = target then
          (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω else 0) =
      regimeConst Z target * truncSlice graph hAcyclic cpt doSpec S anchor := by
  let g : (augNet β graph hAcyclic X Z).JointSpace → ℝ≥0∞ := fun ω =>
    if agreesOn S anchor (obsOf β ω) = true ∧ ∀ v ∈ Z, regimeOf β ω v = target then
      (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω else 0
  rw [(Equiv.sum_comp (augSplit β).symm g).symm, Fintype.sum_prod_type]
  have hterm : ∀ f r,
      g ((augSplit β).symm (f, r)) =
        (if agreesOn S anchor f = true then
          truncatedWeight graph hAcyclic cpt doSpec f else 0) *
        (if ∀ v ∈ Z, r v = target then (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V else 0) := by
    intro f r
    change g (joinAug β (f, r)) = _
    have hobs : obsOf β (joinAug β (f, r)) = f := rfl
    have hregIff : (∀ v ∈ Z, regimeOf β (joinAug β (f, r)) v = target) ↔
        (∀ v ∈ Z, r v = target) := Iff.rfl
    by_cases hA : agreesOn S anchor f = true
    · by_cases hR : ∀ v ∈ Z, r v = target
      · have hw := hweight (joinAug β (f, r)) hR
        rw [hobs] at hw
        simp [g, hobs, hregIff, hA, hw, mul_comm]
      · simp [g, hobs, hregIff, hA, hR]
    · simp [g, hobs, hregIff, hA]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hconst : ∑ r : V → Regime,
      (if ∀ v ∈ Z, r v = target then (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V else 0) =
      regimeConst Z target := by
    unfold regimeConst
    have hscale : ∀ r : V → Regime,
        (if ∀ v ∈ Z, r v = target then (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V else 0) =
          (2 : ℝ≥0∞)⁻¹ ^ Fintype.card V *
            (if ∀ v ∈ Z, r v = target then (1 : ℝ≥0∞) else 0) :=
      fun r => by by_cases hr : ∀ v ∈ Z, r v = target <;> simp [hr]
    simp_rw [hscale, ← Finset.mul_sum]
  rw [hconst, mul_comm]; rfl

omit [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma slice_sum_force
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (hXZ : Disjoint X Z) (x z anchor : V → β) (S : Finset V) :
    (∑ ω : (augNet β graph hAcyclic X Z).JointSpace,
        if agreesOn S anchor (obsOf β ω) = true ∧
            ∀ v ∈ Z, regimeOf β ω v = Regime.force then
          (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω else 0) =
      regimeConst Z Regime.force *
        truncSlice graph hAcyclic cpt
          (doFinset (X ∪ Z) (mergeAssign X x z)) S anchor :=
  slice_sum_regime β graph hAcyclic cpt x z anchor S Regime.force _
    (fun ω hreg => aug_weight_force β graph hAcyclic cpt hXZ x z ω hreg)

omit [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma slice_sum_idle
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z anchor : V → β) (S : Finset V) :
    (∑ ω : (augNet β graph hAcyclic X Z).JointSpace,
        if agreesOn S anchor (obsOf β ω) = true ∧
            ∀ v ∈ Z, regimeOf β ω v = Regime.idle then
          (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω else 0) =
      regimeConst Z Regime.idle *
        truncSlice graph hAcyclic cpt (doFinset X x) S anchor :=
  slice_sum_regime β graph hAcyclic cpt x z anchor S Regime.idle _
    (fun ω hreg => aug_weight_idle β graph hAcyclic cpt x z ω hreg)

/-- Configurations that agree with `anchor` on `S` and carry one regime pattern. -/
noncomputable def patternEvent (X Z S : Finset V) (anchor : V → β) (target : Regime) :
    Set ((augNet β graph hAcyclic X Z).JointSpace) :=
  assignEvent (bn := augNet β graph hAcyclic X Z) (obsImage S) (obsRead β S anchor) ∩
    assignEvent (bn := augNet β graph hAcyclic X Z) (regimeImage Z)
      (regimeRead β Z target)

omit [Fintype β] [StandardBorelSpace β] [MeasurableSingletonClass β] [DecidableRel graph.edges] in
lemma mem_patternEvent (X Z S : Finset V) (anchor : V → β) (target : Regime)
    (ω : (augNet β graph hAcyclic X Z).JointSpace) :
    ω ∈ patternEvent β graph hAcyclic X Z S anchor target ↔
      agreesOn S anchor (obsOf β ω) = true ∧ ∀ v ∈ Z, regimeOf β ω v = target := by
  rw [patternEvent, Set.mem_inter_iff, mem_assignEvent, mem_assignEvent,
    restrict_obs_iff, restrict_regime_iff, agreesOn_eq_true_iff]

omit [StandardBorelSpace β] [DecidableRel graph.edges] in
private lemma measure_pattern_regime
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z anchor : V → β) (S : Finset V) (target : Regime) :
    (augCPT β graph hAcyclic cpt X Z x z).jointMeasure
        (patternEvent β graph hAcyclic X Z S anchor target) =
      ∑ ω : (augNet β graph hAcyclic X Z).JointSpace,
        if agreesOn S anchor (obsOf β ω) = true ∧ ∀ v ∈ Z, regimeOf β ω v = target then
          (augCPT β graph hAcyclic cpt X Z x z).jointWeight ω else 0 := by
  rw [DiscreteCPT.jointMeasure_apply_as_sum _ (measurable_aug β graph hAcyclic X Z _)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [mem_patternEvent]

omit [StandardBorelSpace β] in
lemma measure_pattern_force
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (hXZ : Disjoint X Z) (x z anchor : V → β) (S : Finset V) :
    (augCPT β graph hAcyclic cpt X Z x z).jointMeasure
        (patternEvent β graph hAcyclic X Z S anchor Regime.force) =
      regimeConst Z Regime.force *
        truncSlice graph hAcyclic cpt
          (doFinset (X ∪ Z) (mergeAssign X x z)) S anchor :=
  (measure_pattern_regime β graph hAcyclic cpt x z anchor S Regime.force).trans
    (slice_sum_force β graph hAcyclic cpt hXZ x z anchor S)

omit [StandardBorelSpace β] in
lemma measure_pattern_idle
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    {X Z : Finset V} (x z anchor : V → β) (S : Finset V) :
    (augCPT β graph hAcyclic cpt X Z x z).jointMeasure
        (patternEvent β graph hAcyclic X Z S anchor Regime.idle) =
      regimeConst Z Regime.idle *
        truncSlice graph hAcyclic cpt (doFinset X x) S anchor :=
  (measure_pattern_regime β graph hAcyclic cpt x z anchor S Regime.idle).trans
    (slice_sum_idle β graph hAcyclic cpt x z anchor S)

omit [Fintype β] [DecidableEq β] [Inhabited β] [MeasurableSingletonClass β]
  [StandardBorelSpace β] in
lemma zFactor_le_one
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT) (Z : Finset V) (f : V → β) :
    zFactor graph hAcyclic cpt Z f ≤ 1 := by
  unfold zFactor
  induction Z using Finset.induction with
  | empty => simp
  | insert v Z hv ih =>
      rw [Finset.prod_insert hv]
      have hle : cptAt graph hAcyclic cpt v (parentFunOf graph f v) (f v) ≤ 1 := by
        simpa [cptAt] using
          PMF.coe_le_one (cpt.cpt v (toParentAssignment graph hAcyclic v
            (parentFunOf graph f v))) (f v)
      exact (mul_le_mul_left hle _).trans (by rw [one_mul]; exact ih)

omit [Fintype β] [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma truncWeight_doX_le_doXZ
    {X Z : Finset V} (hdisj : Disjoint X Z)
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z f : V → β) (hz : ∀ v ∈ Z, f v = z v) :
    truncatedWeight graph hAcyclic cpt (doFinset X x) f ≤
      truncatedWeight graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z)) f := by
  rw [truncatedWeight_mul_zFactor graph hAcyclic hdisj cpt x z f hz]
  exact (mul_le_mul_of_nonneg_left (zFactor_le_one β graph hAcyclic cpt Z f) zero_le).trans
    (by rw [mul_one])

omit [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma truncSlice_doX_le_doXZ
    {X Z : Finset V} (hdisj : Disjoint X Z)
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β) (hz : ∀ v ∈ Z, anchor v = z v)
    {S : Finset V} (hZS : Z ⊆ S) :
    truncSlice graph hAcyclic cpt (doFinset X x) S anchor ≤
      truncSlice graph hAcyclic cpt
        (doFinset (X ∪ Z) (mergeAssign X x z)) S anchor := by
  unfold truncSlice
  refine Finset.sum_le_sum fun f _ => ?_
  cases hbit : agreesOn S anchor f with
  | false => simp
  | true =>
      have hall := agreesOn_eq_true_iff.mp hbit
      exact truncWeight_doX_le_doXZ β graph hAcyclic hdisj cpt x z f
        (fun v hv => (hall v (hZS hv)).trans (hz v hv))

omit [Inhabited β] [MeasurableSingletonClass β] [StandardBorelSpace β] in
lemma truncSlice_doXZ_ne_zero_of_doX
    {X Z : Finset V} (hdisj : Disjoint X Z)
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β) (hz : ∀ v ∈ Z, anchor v = z v)
    {S : Finset V} (hZS : Z ⊆ S)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) S anchor ≠ 0) :
    truncSlice graph hAcyclic cpt
      (doFinset (X ∪ Z) (mergeAssign X x z)) S anchor ≠ 0 :=
  fun h0 => hpos (le_antisymm
    ((truncSlice_doX_le_doXZ β graph hAcyclic hdisj cpt x z anchor hz hZS).trans_eq h0) bot_le)

/-! ## Rules 2 and 3 -/

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma obs_regime_images_disjoint (S T : Finset V) :
    Disjoint (obsImage S) (regimeImage T) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨_, _, h⟩
  cases h

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β]
  [DecidableRel graph.edges] hAcyclic in
private lemma active_pair {G : DirectedGraph V} {C : Set V} {p : List V}
    (hact : ActiveTrail G C p) (hlen : p.length = 2) :
    ∃ (u vNode : V) (_hedge : UndirectedEdge G u vNode), p = [u, vNode] :=
  ActiveTrail.rec
    (motive := fun trail _ => trail.length = 2 →
      ∃ (u vNode : V) (_hedge : UndirectedEdge G u vNode), trail = [u, vNode])
    (fun _ hlen1 => by simp at hlen1)
    (fun {u vNode} hedge _ => ⟨u, vNode, hedge, rfl⟩)
    (fun {a b c} {rest} _ _ _ _ _ _ hlen3 => by simp at hlen3)
    hact hlen

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β]
  graph [DecidableRel graph.edges] hAcyclic in
private lemma active_last_triple {G : DirectedGraph V} {C : Set V} {p : List V}
    (hact : ActiveTrail G C p) (hlen : 3 ≤ p.length) :
    ∃ (a b c : V) (hab : UndirectedEdge G a b) (hbc : UndirectedEdge G b c)
      (hac : a ≠ c),
      IsActive G C ⟨a, b, c, hab, hbc, hac⟩ ∧
        p.getLast? = some c ∧ p.dropLast.getLast? = some b := by
  obtain ⟨a, b, c, rest, hab, hbc, hac, rfl, hAct, hTail⟩ := active_cons_of_long hact hlen
  cases rest with
  | nil =>
      exact ⟨a, b, c, hab, hbc, hac, hAct, by simp, by simp⟩
  | cons d rest =>
      rcases active_last_triple hTail (by simp) with
        ⟨a', b', c', hab', hbc', hac', hAct', hc, hb⟩
      exact ⟨a', b', c', hab', hbc', hac', hAct',
        by simpa [List.getLast?] using hc, by simpa [List.dropLast, List.getLast?] using hb⟩
termination_by p.length

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β]
  [DecidableRel graph.edges] in
lemma gout_no_leave {X Z : Finset V} {u v : V} (hu : u ∈ Z) :
    ¬ (gout graph X Z).edges u v :=
  fun h => h.2 hu

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma gout_enter_parent
    {X Z W : Finset V}
    (hparents : ∀ v ∈ Z, ∀ u, graph.edges u v → u ∈ X ∪ Z ∪ W)
    {u v : V} (hv : v ∈ Z) (hedge : (gout graph X Z).edges u v) :
    u ∈ X ∪ W := by
  have hmem := hparents v hv u hedge.1.1
  have huZ := hedge.2
  simp only [Finset.mem_union] at hmem ⊢
  tauto

omit [Fintype V] [Fintype β] [DecidableEq β] [Inhabited β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [StandardBorelSpace β] [DecidableRel graph.edges] in
lemma slice_of_trimmed (X Y Z W : Finset V) :
    X ∪ (Y \ (X ∪ Z ∪ W)) ∪ Z ∪ W = X ∪ Y ∪ Z ∪ W := by
  ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

omit [Fintype V] [DecidableRel graph.edges] in
/-- In the rule-2 mutilation, a parent of `Z` that also lies in `X ∪ W` blocks
every trail out of `Y \ (X ∪ Z ∪ W)`. -/
theorem dsep_gout_of_parents
    {X Y Z W : Finset V}
    (hparents : ∀ v ∈ Z, ∀ u, graph.edges u v → u ∈ X ∪ Z ∪ W)
    (acyclic : graph.IsAcyclic) :
    DSeparatedFull (gout graph X Z)
      (((Y \ (X ∪ Z ∪ W)) : Finset V) : Set V)
      ((Z : Finset V) : Set V)
      (((X ∪ W) : Finset V) : Set V) := by
  intro y0 hy0 z0 hz0 _ ⟨p, hp, hpe, hact⟩
  have hyNot : y0 ∉ X ∪ Z ∪ W := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy0)).2
  have hyZ : y0 ∉ Z := fun h => hyNot (by simp [h])
  have hyXW : y0 ∉ X ∪ W := fun h => hyNot (by simp only [Finset.mem_union] at h ⊢; tauto)
  have hjoin : some (p.head hp, p.getLast hp) = some (y0, z0) := by
    rw [← pathEndpoints_head_last hp, hpe]
  have hyHead : p.head hp = y0 := (Prod.ext_iff.mp (by injection hjoin)).1
  have hzLast : p.getLast hp = z0 := (Prod.ext_iff.mp (by injection hjoin)).2
  have hzMem : z0 ∈ p := hzLast ▸ List.getLast_mem hp
  rcases firstHit_of_mem Z hzMem (Finset.mem_coe.mp hz0) with ⟨front, hit, back, hfh⟩
  have hspec := firstHit_spec Z p
  simp only [hfh] at hspec
  rcases hspec with ⟨hpEq, hhit, _⟩
  let C : Set V := ((X ∪ W : Finset V) : Set V)
  have htake := activeTrail_take hact (front.length + 1) (by omega)
    (by simp [hpEq, List.length_append])
  rw [take_firstHit hfh] at htake
  have hfrontNe : front ≠ [] := by
    intro hnil; subst hnil; subst hpEq; exact hyZ (hyHead ▸ hhit)
  let q : List V := front ++ [hit]
  have hq : ActiveTrail (gout graph X Z) C q := htake
  have hqNe : q ≠ [] := by simp [q]
  have hqHead : q.head hqNe = y0 := by
    cases front with
    | nil => exact absurd rfl hfrontNe
    | cons a as =>
        have hph : p.head hp = a := by subst hpEq; rfl
        exact (show q.head hqNe = a from rfl).trans (hph.symm.trans hyHead)
  have hqLast : q.getLast hqNe = hit :=
    (List.getLast_congr hqNe (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      rfl).trans (List.getLast_append_singleton front)
  by_cases hshort : q.length = 2
  · rcases active_pair hq hshort with ⟨u, vNode, hedge, hqEq⟩
    have hlen1 : front.length = 1 := by
      have : (front ++ [hit]).length = 2 := hshort
      simp [List.length_append] at this; omega
    rcases List.length_eq_one_iff.mp hlen1 with ⟨a, ha⟩
    have hlists : [a, hit] = [u, vNode] := by simpa [q, ha] using hqEq
    obtain ⟨rfl, rfl⟩ : a = u ∧ hit = vNode := by simpa using hlists
    have hu : a = y0 := (by simp [q, ha] : q.head hqNe = a).symm.trans hqHead
    have hdir : (gout graph X Z).edges a hit :=
      hedge.elim id (fun hrev => absurd hrev (gout_no_leave graph hhit))
    exact hyXW (hu ▸ gout_enter_parent graph hparents hhit hdir)
  · have hlong : 3 ≤ q.length := by
      have : 1 ≤ front.length := by cases front with | nil => exact absurd rfl hfrontNe | cons _ _ => simp
      simp only [q, List.length_append, List.length_singleton] at hshort ⊢; omega
    rcases active_last_triple hq hlong with ⟨a, pred, last, hab, hbc, hac, hAct, hlast, _⟩
    have hlastEq : last = hit := by
      have hsome : q.getLast? = some hit :=
        (List.getLast?_eq_getLast_of_ne_nil hqNe).trans (congrArg some hqLast)
      exact Option.some.inj (hlast.symm.trans hsome)
    have hdir : (gout graph X Z).edges pred last :=
      hbc.elim id (fun hrev => absurd hrev (gout_no_leave graph (hlastEq ▸ hhit)))
    have hparent := gout_enter_parent graph hparents (hlastEq ▸ hhit) hdir
    have hnon : IsNonCollider (gout graph X Z) ⟨a, pred, last, hab, hbc, hac⟩ :=
      noncollider_of_out (gout_acyclic graph acyclic X Z)
        (hab := hab) (hbc := hbc) (hac := hac) (Or.inr hdir)
    exact active_nonCollider_not_in_Z (gout graph X Z) C _ hAct hnon
      (Finset.mem_coe.mpr hparent)

omit [Fintype β] [StandardBorelSpace β] [MeasurableSingletonClass β] [DecidableRel graph.edges] in
private lemma patternEvent_eq_inter_union (X Z Y C : Finset V) (anchor : V → β) (target : Regime) :
    patternEvent β graph hAcyclic X Z (Y ∪ C) anchor target =
      assignEvent (bn := augNet β graph hAcyclic X Z) (obsImage Y) (obsRead β Y anchor) ∩
        assignEvent (bn := augNet β graph hAcyclic X Z) (regimeImage Z) (regimeRead β Z target) ∩
        assignEvent (bn := augNet β graph hAcyclic X Z) (obsImage C) (obsRead β C anchor) := by
  ext ω
  rw [mem_patternEvent, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_assignEvent, mem_assignEvent, mem_assignEvent,
    restrict_obs_iff, restrict_regime_iff, restrict_obs_iff, agreesOn_eq_true_iff]
  constructor
  · intro ⟨hYC, hR⟩
    exact ⟨⟨fun v hv => hYC v (Finset.mem_union_left C hv), hR⟩,
      fun v hv => hYC v (Finset.mem_union_right Y hv)⟩
  · intro ⟨⟨hY, hR⟩, hC⟩
    refine ⟨fun v hv => ?_, hR⟩
    rcases Finset.mem_union.mp hv with hvY | hvC
    · exact hY v hvY
    · exact hC v hvC

omit [Fintype β] [StandardBorelSpace β] [MeasurableSingletonClass β] [DecidableRel graph.edges] in
private lemma patternEvent_eq_inter (X Z C : Finset V) (anchor : V → β) (target : Regime) :
    patternEvent β graph hAcyclic X Z C anchor target =
      assignEvent (bn := augNet β graph hAcyclic X Z) (regimeImage Z) (regimeRead β Z target) ∩
        assignEvent (bn := augNet β graph hAcyclic X Z) (obsImage C) (obsRead β C anchor) := by
  ext ω
  rw [mem_patternEvent, Set.mem_inter_iff, mem_assignEvent, mem_assignEvent,
    restrict_regime_iff, restrict_obs_iff, agreesOn_eq_true_iff]
  exact and_comm

/-- **Dawid–Pearl regime invariance.** In the regime-augmented network for
`(X, Z)`, d-separation of `Y` from `F_Z` given observed coordinates `C` equates
the `do(X ∪ Z)` and `do(X)` conditional masses of `Y` given `C` whenever both
conditioning denominators are positive.  Both Rules 2 and 3 of the do-calculus
are direct instances of this invariance theorem. -/
theorem regime_condMass_eq_of_dsep
    {X Y Z C : Finset V} (hXZ : Disjoint X Z)
    (hsep : DSeparatedFull (ga graph X Z) (AugV.obs '' (Y : Set V))
      (AugV.regime '' (Z : Set V)) (AugV.obs '' (C : Set V)))
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) C anchor ≠ 0)
    (hposZ : truncSlice graph hAcyclic cpt
      (doFinset (X ∪ Z) (mergeAssign X x z)) C anchor ≠ 0) :
    truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (Y ∪ C) anchor /
      truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        C anchor =
    truncSlice graph hAcyclic cpt (doFinset X x) (Y ∪ C) anchor /
      truncSlice graph hAcyclic cpt (doFinset X x) C anchor := by
  let bn := augNet β graph hAcyclic X Z
  let cptA := augCPT β graph hAcyclic cpt X Z x z
  let μ := cptA.jointMeasure
  let Yo := obsImage Y
  let Zr := regimeImage Z
  let Co := obsImage C
  have hci : CondIndepVertices bn μ (Yo : Set (AugV V)) (Zr : Set (AugV V))
      (Co : Set (AugV V)) := by
    have hover : ((Yo : Set (AugV V)) ∩ (Zr : Set (AugV V))) ⊆ (Co : Set (AugV V)) :=
      fun _ ha => False.elim <| Finset.disjoint_left.mp (obs_regime_images_disjoint Y Z)
        (Finset.mem_coe.mp ha.1) (Finset.mem_coe.mp ha.2)
    have hsep' : DSeparatedFull (ga graph X Z) (Yo : Set (AugV V))
        (Zr : Set (AugV V)) (Co : Set (AugV V)) := by
      simpa [Yo, Zr, Co, obsImage, regimeImage, Finset.coe_image] using hsep
    exact dsep_implies_condIndepVertices (bn := bn) (μ := μ) hover hsep'
  have hconstF := regimeConst_spec Z Regime.force
  have hconstI := regimeConst_spec Z Regime.idle
  have hdenF : μ (patternEvent β graph hAcyclic X Z C anchor Regime.force) ≠ 0 := by
    rw [measure_pattern_force β graph hAcyclic cpt hXZ x z anchor C]
    exact mul_ne_zero hconstF.1 hposZ
  have hdenI : μ (patternEvent β graph hAcyclic X Z C anchor Regime.idle) ≠ 0 := by
    rw [measure_pattern_idle β graph hAcyclic cpt x z anchor C]
    exact mul_ne_zero hconstI.1 hpos
  have hCIforce := condIndepVertices_condMass (bn := bn) (μ := μ) Yo Zr Co
    (obsRead β Y anchor) (regimeRead β Z Regime.force) (obsRead β C anchor) hci
    (by simpa [patternEvent_eq_inter] using hdenF)
  have hCIidle := condIndepVertices_condMass (bn := bn) (μ := μ) Yo Zr Co
    (obsRead β Y anchor) (regimeRead β Z Regime.idle) (obsRead β C anchor) hci
    (by simpa [patternEvent_eq_inter] using hdenI)
  have hratio := hCIforce.trans hCIidle.symm
  rw [← patternEvent_eq_inter_union β graph hAcyclic X Z Y C anchor Regime.force,
    ← patternEvent_eq_inter_union β graph hAcyclic X Z Y C anchor Regime.idle,
    ← patternEvent_eq_inter β graph hAcyclic X Z C anchor Regime.force,
    ← patternEvent_eq_inter β graph hAcyclic X Z C anchor Regime.idle,
    measure_pattern_force β graph hAcyclic cpt hXZ x z anchor (Y ∪ C),
    measure_pattern_force β graph hAcyclic cpt hXZ x z anchor C,
    measure_pattern_idle β graph hAcyclic cpt x z anchor (Y ∪ C),
    measure_pattern_idle β graph hAcyclic cpt x z anchor C,
    ENNReal.mul_div_mul_left _ _ hconstF.1 hconstF.2,
    ENNReal.mul_div_mul_left _ _ hconstI.1 hconstI.2] at hratio
  exact hratio

/-- **Rule 2.** Separation of `Y` from `Z` given `X ∪ W` in the graph with the
arrows into `X` and out of `Z` deleted is `Y ⫫ F_Z | X, Z, W` in the regime
augmentation. The resulting conditional masses are the g-formula ratios.
Positivity is the `do(X)` mass of `X ∪ Z ∪ W`; the `do(X ∪ Z)` denominator
follows because each intervened factor is at most one. -/
theorem rule2_regime
    {X Y Z W : Finset V}
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hsep : DSeparatedFull (gout graph X Z) (Y : Set V) (Z : Set V)
      ((X ∪ W : Finset V) : Set V))
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β)
    (hz : ∀ v ∈ Z, anchor v = z v)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Z ∪ W) anchor ≠ 0) :
    truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Y ∪ Z ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Z ∪ W) anchor =
    truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Y ∪ Z ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Z ∪ W) anchor := by
  have hZS : Z ⊆ X ∪ Z ∪ W := fun v hv => by simp [hv]
  have hposZ := truncSlice_doXZ_ne_zero_of_doX β graph hAcyclic hXZ cpt x z anchor hz hZS hpos
  have hUnion : Y ∪ (X ∪ Z ∪ W) = X ∪ Y ∪ Z ∪ W := by
    ext v; simp only [Finset.mem_union]; tauto
  have h := regime_condMass_eq_of_dsep β graph hAcyclic hXZ
    (dsep_regime_rule2 graph hAcyclic hYZ hsep) cpt x z anchor hpos hposZ
  rwa [hUnion] at h

/-- **Rule 3.** Separation of `Y` from `Z` given `X ∪ W` in the graph with the
arrows into `X` and into `Z(W)` deleted is `Y ⫫ F_Z | X, W`. Both denominator
masses are hypotheses: the idle conditional uses `do(X)`, and the forced
conditional uses `do(X, Z)`. -/
theorem rule3_regime
    {X Y Z W : Finset V}
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hsep : DSeparatedFull (g3 graph X Z W) (Y : Set V) (Z : Set V)
      ((X ∪ W : Finset V) : Set V))
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ W) anchor ≠ 0)
    (hposZ : truncSlice graph hAcyclic cpt
      (doFinset (X ∪ Z) (mergeAssign X x z)) (X ∪ W) anchor ≠ 0) :
    truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Y ∪ W) anchor /
      truncSlice graph hAcyclic cpt
        (doFinset (X ∪ Z) (mergeAssign X x z)) (X ∪ W) anchor =
    truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Y ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ W) anchor := by
  have hUnion : Y ∪ (X ∪ W) = X ∪ Y ∪ W := by
    ext v; simp only [Finset.mem_union]; tauto
  simpa [hUnion] using regime_condMass_eq_of_dsep β graph hAcyclic hXZ
    (dsep_regime_rule3 graph hAcyclic hXZ hYZ hWZ hsep) cpt x z anchor hpos hposZ

/-- The parent condition is the special case of rule 2 on
`Y \ (X ∪ Z ∪ W)`. That deletion does not change the summed coordinates. -/
theorem rule2_parents_of_regime
    {X Y Z W : Finset V}
    (hdisj : Disjoint X Z)
    (hparents : ∀ v ∈ Z, ∀ u, graph.edges u v → u ∈ X ∪ Z ∪ W)
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β)
    (hz : ∀ v ∈ Z, anchor v = z v)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Z ∪ W) anchor ≠ 0) :
    truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Y ∪ Z ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Z ∪ W) anchor =
    truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Y ∪ Z ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Z ∪ W) anchor := by
  let Y' : Finset V := Y \ (X ∪ Z ∪ W)
  have hYZ : Disjoint Y' Z := Finset.disjoint_left.mpr fun v hv hvZ =>
    (Finset.mem_sdiff.mp hv).2 (by simp [hvZ])
  have hsep : DSeparatedFull (gout graph X Z) (Y' : Set V) (Z : Set V)
      ((X ∪ W : Finset V) : Set V) := by
    simpa [Y'] using dsep_gout_of_parents graph hparents hAcyclic (Y := Y) (X := X) (Z := Z) (W := W)
  have hrule := rule2_regime (β := β) (graph := graph) (hAcyclic := hAcyclic)
    hdisj hYZ hsep cpt x z anchor hz hpos
  rwa [slice_of_trimmed] at hrule

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β]
  [DecidableRel graph.edges] in
lemma zWitness_eq_zOf (X Z W : Finset V) :
    zWitness graph X Z W = zOf graph X Z W := rfl

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [Inhabited β]
  [MeasurableSpace β] [MeasurableSingletonClass β] [StandardBorelSpace β]
  [DecidableRel graph.edges] in
lemma g3_eq_deleteIncoming_z {X Z W : Finset V}
    (h : zWitness graph X Z W = ((Z : Finset V) : Set V)) :
    g3 graph X Z W = deleteIncoming (gx graph X) Z := by
  ext u v; simp [g3, deleteIncoming, deleteIncomingSet, h]

/-- No outside child makes `Z(W) = Z`, so rule 3's separation holds, and the
two denominators agree. -/
theorem rule3_no_external_of_regime
    {X Y Z W : Finset V}
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hWZ : Disjoint W Z)
    (hout0 : ∀ u ∈ Z, ∀ v, graph.edges u v → v ∈ X ∪ Z)
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (x z anchor : V → β)
    (hpos : truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ W) anchor ≠ 0) :
    truncSlice graph hAcyclic cpt (doFinset (X ∪ Z) (mergeAssign X x z))
        (X ∪ Y ∪ W) anchor /
      truncSlice graph hAcyclic cpt
        (doFinset (X ∪ Z) (mergeAssign X x z)) (X ∪ W) anchor =
    truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ Y ∪ W) anchor /
      truncSlice graph hAcyclic cpt (doFinset X x) (X ∪ W) anchor ∧
    truncSlice graph hAcyclic cpt
      (doFinset (X ∪ Z) (mergeAssign X x z)) (X ∪ W) anchor ≠ 0 := by
  have hzw : zWitness graph X Z W = ((Z : Finset V) : Set V) :=
    (zWitness_eq_zOf graph X Z W).trans (zOf_eq_of_no_external_child graph hout0 hWZ)
  have hg : g3 graph X Z W = deleteIncoming (deleteIncoming graph X) Z := by
    simpa [gx] using g3_eq_deleteIncoming_z graph hzw
  have hsep : DSeparatedFull (g3 graph X Z W) (Y : Set V) (Z : Set V)
      ((X ∪ W : Finset V) : Set V) := by
    simpa [hg] using rule3_isolated_separated graph hout0 (Y : Set V) ((X ∪ W : Finset V) : Set V)
  have hposZ : truncSlice graph hAcyclic cpt
      (doFinset (X ∪ Z) (mergeAssign X x z)) (X ∪ W) anchor ≠ 0 := by
    rw [truncSlice_no_external_child graph hAcyclic hXZ
      (Finset.disjoint_union_left.mpr ⟨hXZ, hWZ⟩) hout0 cpt x z anchor]
    exact hpos
  exact ⟨rule3_regime (β := β) (graph := graph) (hAcyclic := hAcyclic)
    hXZ hYZ hWZ hsep cpt x z anchor hpos hposZ, hposZ⟩

end Mettapedia.GSLT.Causality.DoCalculus
