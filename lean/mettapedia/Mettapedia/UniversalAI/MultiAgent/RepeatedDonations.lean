module

public import Mettapedia.UniversalAI.MultiAgent.DonationGame
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Conditional help in an indefinitely repeated donation game

Both players help while the public record remains unbroken, then
withhold forever. At either public state a unilateral deviation can
choose any stream of actions. Discounted payoffs are actual convergent
series. The criterion checks sequential incentives, not just the value
of cooperation on an equilibrium path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.RepeatedDonations

open DonationGame
noncomputable section

variable {b c δ : ℝ} {care : Bool → ℝ} {i : Bool}

def joint (i live move : Bool) : Bool → Bool :=
  fun player => if player = i then move else live

def active (init : Bool) (deviation : ℕ → Bool) : ℕ → Bool
  | 0 => init
  | k+1 => active init deviation k && deviation k

def flow (b c : ℝ) (care : Bool → ℝ) (i live move : Bool) :=
  (game b c care).payoff i (joint i live move)

def income (b c : ℝ) (care : Bool → ℝ) (i : Bool) := b - care i*c
def margin (b c : ℝ) (care : Bool → ℝ) (i : Bool) := care i*b - c

theorem decompose (live move : Bool) :
    flow b c care i live move =
      (if live then income b c care i else 0) +
      (if move then margin b c care i else 0) := by
  cases i <;> cases live <;> cases move <;>
    simp [flow,game,joint,net,income,margin] <;> ring

def value (δ b c : ℝ) (care : Bool → ℝ) (i init : Bool) (a : ℕ → Bool) :=
  ∑' k, δ^k * flow b c care i (active init a k) (a k)

def credible (δ b c : ℝ) (care : Bool → ℝ) :=
  ∀ (i init : Bool) (a : ℕ → Bool),
    value δ b c care i init a ≤ value δ b c care i init (fun _ => init)

variable (d : 0 ≤ δ) (lt : δ < 1)

include d lt in
private theorem bounded_sum {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ)
    (xs : ℕ → X) : Summable (fun k => δ^k * g (xs k)) := by
  obtain ⟨x,_,best⟩ := Finset.exists_max_image Finset.univ (fun y => |g y|)
    Finset.univ_nonempty
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one d lt).mul_right |g x|) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg d k)]
  exact mul_le_mul_of_nonneg_left (best _ (Finset.mem_univ _)) (pow_nonneg d k)

include d lt in
theorem converges (a : ℕ → Bool) (init : Bool) :
    Summable fun k => δ^k * flow b c care i (active init a k) (a k) :=
  bounded_sum d lt (fun p : Bool × Bool => flow b c care i p.1 p.2)
    (fun k => (active init a k,a k))

include d lt in
/-- A local upper bound on the continuation value is sound for
*all* deviations, by telescoping the discounted differences. -/
theorem upper (V : Bool → ℝ)
    (step : ∀ s a, flow b c care i s a + δ * V (s && a) ≤ V s)
    (init : Bool) (a : ℕ → Bool) : value δ b c care i init a ≤ V init := by
  let v (k : ℕ) := δ^k * V (active init a k)
  have summ : Summable v := bounded_sum d lt V (active init a)
  have shift : Summable fun n => v (n+1) :=
    summ.comp_injective (show Function.Injective Nat.succ from fun _ _ h => Nat.succ.inj h)
  have cut : ∑' k, (v k - v (k+1)) = V init := by
    rw [summ.tsum_sub shift,summ.tsum_eq_zero_add]
    simp [v,active]
  unfold value
  rw [← cut]
  refine (converges d lt a init).tsum_le_tsum ?_ (summ.sub shift)
  intro k
  dsimp only [v,Pi.sub_apply]
  rw [active,pow_succ]
  have estimate := mul_le_mul_of_nonneg_left (step (active init a k) (a k)) (pow_nonneg d k)
  linarith

theorem steady (init : Bool) (k : ℕ) :
    active init (fun _ => init) k = init := by
  induction k with
  | zero => rfl
  | succ k ih => rw [active,ih]; cases init <;> rfl

include d lt in
theorem baseline (init : Bool) :
    value δ b c care i init (fun _ => init) = flow b c care i init init / (1-δ) := by
  simp only [value,steady,tsum_mul_right,tsum_geometric_of_lt_one d lt,div_eq_mul_inv,mul_comm]

/-- Make one decision and follow the proposed rule thereafter. -/
def once (s a : Bool) : ℕ → Bool
  | 0 => a
  | _+1 => s && a

theorem after_once (s a : Bool) (k : ℕ) :
    active s (once s a) (k+1) = (s && a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [active,ih,once]; cases s <;> cases a <;> rfl

include d lt in
theorem one_step (s a : Bool) :
    value δ b c care i s (once s a) =
      flow b c care i s a + δ * (flow b c care i (s && a) (s && a) / (1-δ)) := by
  unfold value
  rw [(converges d lt _ _).tsum_eq_zero_add]
  simp only [pow_zero,one_mul,active.eq_1,after_once,once,pow_succ,mul_assoc]
  rw [tsum_mul_right,tsum_geometric_of_lt_one d lt]
  ring

include d lt in
theorem local_iff :
    credible δ b c care ↔ ∀ i s a,
      flow b c care i s a + δ * (flow b c care i (s && a) (s && a) / (1-δ)) ≤
        flow b c care i s s / (1-δ) := by
  constructor
  · intro test i s a
    have h := test i s (once s a)
    rwa [one_step d lt,baseline d lt] at h
  intro localRule i s a
  rw [baseline d lt]
  exact upper d lt (fun x => flow b c care i x x / (1-δ)) (localRule i) s a

/-- The first inequality is credibility of withholding once the
relation has broken; the second is no defection while it is active.
No credit for future exchange is booked in the first state. -/
theorem credible_iff (d : 0 ≤ δ) (lt : δ < 1) :
    credible δ b c care ↔ ∀ i, margin b c care i ≤ 0 ∧
      0 ≤ margin b c care i + δ * income b c care i := by
  rw [local_iff d lt]
  have pos : 0 < 1-δ := sub_pos.mpr lt
  have stay (x : ℝ) : x + δ * (x / (1-δ)) = x / (1-δ) := by
    field_simp
    ring
  constructor
  · intro test i
    have off := test i false true
    have onPath := test i true false
    simp [decompose] at off onPath
    rw [le_div_iff₀ pos] at onPath
    exact ⟨off,by linarith⟩
  intro valid i s a
  obtain ⟨off,onPath⟩ := valid i
  cases s <;> cases a
  · exact (stay _).le
  · simpa [decompose] using off
  · simp [decompose]
    rw [le_div_iff₀ pos]
    linarith
  exact (stay _).le

theorem exchange (d : 0 ≤ δ) (lt : δ < 1) (cost : 0 < c) :
    credible δ b c (fun _ => 0) ↔ c ≤ δ * b := by
  simp only [credible_iff d lt,margin,income,zero_mul,sub_zero,zero_sub,forall_const]
  constructor
  · intro h; linarith [h.2]
  intro h; constructor <;> linarith

/-- A comparison rule without a retaliatory state. If the partner
continues to help regardless, the repeated incentive is exactly the
one-shot incentive, even against arbitrary action streams. -/
def unconditional (δ b c : ℝ) (care : Bool → ℝ) :=
  ∀ (i : Bool) (a : ℕ → Bool),
    (∑' k, δ^k * flow b c care i true (a k)) ≤
      ∑' k, δ^k * flow b c care i true true

theorem always_iff (d : 0 ≤ δ) (lt : δ < 1) :
    unconditional δ b c care ↔ (game b c care).IsNash (fun _ => 1) := by
  rw [full_help]
  constructor
  · intro test i
    have h := test i (fun _ => false)
    rw [tsum_mul_right,tsum_mul_right,tsum_geometric_of_lt_one d lt] at h
    have le := le_of_mul_le_mul_left h (inv_pos.mpr (sub_pos.mpr lt))
    simp [decompose,margin] at le
    exact le
  intro valid i a
  refine Summable.tsum_le_tsum ?_
    (bounded_sum d lt (fun x => flow b c care i true x) a)
    (bounded_sum d lt (fun x => flow b c care i true x) (fun _ => true))
  intro k
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg d k)
  cases a k
  · simpa [decompose,margin] using valid i
  exact le_rfl

theorem no_punishment (d : 0 ≤ δ) (lt : δ < 1)
    (strong : ∃ i, c < care i*b) : ¬ credible δ b c care := by
  obtain ⟨i,strict⟩ := strong
  intro agree
  exact (not_lt.mpr (((credible_iff d lt).mp agree i).1)) (sub_pos.mpr strict)

theorem tie_boundary (d : 0 ≤ δ) (lt : δ < 1) (gain : c < b)
    (cost : 0 < c) (equal : ∀ i, care i*b = c) :
    credible δ b c care ∧ unconditional δ b c care := by
  rw [credible_iff d lt,always_iff d lt,full_help]
  refine ⟨fun i => ?_,fun i => (equal i).ge⟩
  have bound : care i < 1 := by
    apply lt_of_mul_lt_mul_right _ (le_trans cost.le gain.le)
    rw [equal,one_mul]
    exact gain
  have pos : 0 ≤ b - care i*c := by nlinarith
  simp only [margin,income,equal,sub_self,zero_add]
  exact ⟨le_rfl,mul_nonneg d pos⟩

/-- No observation of an action transcript can distinguish these
two sets of preferences through this very same contingent strategy.
The second weights the other positively, but not enough to pay
for help in a non-repeated game. -/
theorem overlapping_incentives :
    credible (1/2) 3 1 (fun _ => 0) ∧ credible (1/2) 3 1 (fun _ => 1/4) ∧
    ¬unconditional (1/2) 3 1 (fun _ => 1/4) := by
  norm_num [credible_iff (δ := 1/2) (by norm_num) (by norm_num),
    always_iff (δ := 1/2) (by norm_num) (by norm_num),margin,income,full_help]

theorem strong_preference :
    unconditional (1/2) 3 1 (fun _ => 1/2) ∧ ¬ credible (1/2) 3 1 (fun _ => 1/2) :=
  ⟨(always_iff (by norm_num) (by norm_num)).mpr help_when_concerned,
    no_punishment (by norm_num) (by norm_num) ⟨true,by norm_num⟩⟩

theorem final_encounter :
    ¬ credible 0 3 1 (fun _ => 0) ∧ unconditional 0 3 1 (fun _ => 1/2) :=
  ⟨fun h => by have := (exchange (by norm_num) (by norm_num) (by norm_num)).mp h; norm_num at this,
    (always_iff (by norm_num) (by norm_num)).mpr help_when_concerned⟩

end

end Mettapedia.UniversalAI.MultiAgent.RepeatedDonations
