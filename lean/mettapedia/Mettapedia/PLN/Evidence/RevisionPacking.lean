module

public import Mettapedia.Algorithms.RevisionPacking
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNRevision

/-!
# Confidence-weight revision with shared supports

One chart, finite positive confidence weights, explicit support tokens.
Combine only disjoint supports. Maximizing available weight is a declared
policy, not a notion of truth. In particular it need not maximize strength.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.Evidence.RevisionPacking

open Mettapedia.Algorithms.RevisionPacking
open Mettapedia.PLN.RuleFamilies.FirstOrder.PLNRevision
open BinaryEvidence

structure Report (ι Name : Type*) where
  name : Name
  basis : Finset ι
  strength : ℚ
  confidence : ℚ
  used : basis.Nonempty
  bounded : 0 ≤ strength ∧ strength ≤ 1
  finite : 0 < confidence ∧ confidence < 1

abbrev Scale := {k : ℚ // 0 < k}

variable {ι Name : Type*} (k : Scale)

def weight (r : Report ι Name) := k.val * r.confidence / (1 - r.confidence)

/-- Likelihood mass for the selected hypothesis and for all hypotheses.
The denominator can change with the representation of the experiment. -/
structure Ratio where
  part : ℚ
  total : ℚ
  nonneg : 0 ≤ part
  bounded : part ≤ total
  possible : 0 < total

namespace Ratio

variable (name : Name) (basis : Finset ι) (used : basis.Nonempty)

/-- The observer calibrates the evidence weight of a trial separately. -/
def report (w : Scale) (r : Ratio) : Report ι Name where
  name := name
  basis := basis
  used := used
  strength := r.part / r.total
  confidence := w.val / (w.val + k.val)
  bounded := ⟨div_nonneg r.nonneg r.possible.le, (div_le_one r.possible).mpr r.bounded⟩
  finite := ⟨div_pos w.property (add_pos w.property k.property),
    (div_lt_one (add_pos w.property k.property)).mpr (lt_add_of_pos_right _ k.property)⟩

theorem recover (w : Scale) (r : Ratio) : weight k (report k name basis used w r) = w.val := by
  have pos := add_pos w.property k.property
  have denom := sub_pos.mpr (report k name basis used w r).finite.2
  rw [weight, div_eq_iff denom.ne']
  simp only [report]
  field_simp
  ring

/-- At fixed origin and support, the report remembers exactly the
likelihood ratio and the calibration, including at the endpoints. -/
theorem report_eq_iff (u v : Scale) (r s : Ratio) :
    report k name basis used u r = report k name basis used v s ↔
      r.part * s.total = s.part * r.total ∧ u = v := by
  rw [← div_eq_div_iff r.possible.ne' s.possible.ne']
  constructor
  · intro h
    have same := congrArg (weight k) h
    rw [recover, recover] at same
    exact ⟨congrArg Report.strength h, Subtype.ext same⟩
  · rintro ⟨equal,rfl⟩
    simp only [report, equal]

def replicate (d : Scale) (r : Ratio) : Ratio where
  part := d.val * r.part
  total := d.val * r.total
  nonneg := mul_nonneg d.property.le r.nonneg
  bounded := mul_le_mul_of_nonneg_left r.bounded d.property.le
  possible := mul_pos d.property r.possible

theorem replication (u v d : Scale) (r : Ratio) :
    report k name basis used u (replicate d r) = report k name basis used v r ↔ u = v := by
  rw [report_eq_iff, and_iff_right]
  simp only [replicate]
  ring

theorem denominator_changes_weight {d : Scale} (different : d.val ≠ 1) (r : Ratio) :
    report k name basis used ⟨(replicate d r).total, (replicate d r).possible⟩ (replicate d r) ≠
      report k name basis used ⟨r.total, r.possible⟩ r := by
  intro same
  have eq := congrArg Subtype.val ((replication k name basis used _ _ d r).mp same)
  exact different (mul_right_cancel₀ r.possible.ne' (eq.trans (one_mul r.total).symm))

end Ratio

def policy : Policy (Report ι Name) ι := ⟨Report.basis, weight k⟩

def positive (xs : List (Report ι Name)) :=
  (xs.map fun r => r.strength * weight k r).sum

def display (xs : List (Report ι Name)) : ℚ × ℚ :=
  let n := (policy k).mass xs
  (positive k xs / n, n / (n + k.val))

noncomputable def packet (r : Report ι Name) : BinaryEvidence :=
  ofSTV (ENNReal.ofReal k.val) r.strength r.confidence (by exact_mod_cast r.finite.2)

theorem weight_pos (r : Report ι Name) : 0 < weight k r :=
  div_pos (mul_pos k.property r.finite.1) (sub_pos.mpr r.finite.2)

theorem positive_nonneg (xs : List (Report ι Name)) : 0 ≤ positive k xs :=
  List.sum_nonneg fun _ mem => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    exact mul_nonneg r.bounded.1 (weight_pos k r).le

theorem mass_nonneg (xs : List (Report ι Name)) : 0 ≤ (policy k).mass xs :=
  List.sum_nonneg fun _ mem => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    exact (weight_pos k r).le

theorem mass_pos {xs : List (Report ι Name)} (ne : xs ≠ []) : 0 < (policy k).mass xs := by
  cases xs with
  | nil => contradiction
  | cons r rs =>
    rw [Policy.mass_cons]
    exact add_pos_of_pos_of_nonneg (weight_pos k r) (mass_nonneg k rs)

theorem packet_counts (r : Report ι Name) :
    (packet k r).pos = ENNReal.ofReal (r.strength * (weight k r : ℝ)) ∧
    (packet k r).total = ENNReal.ofReal (weight k r) := by
  have hp : 0 ≤ (r.strength : ℝ) := by exact_mod_cast r.bounded.1
  have hn : 0 ≤ 1 - (r.strength : ℝ) := sub_nonneg.mpr (by exact_mod_cast r.bounded.2)
  have hc : 0 < 1 - (r.confidence : ℝ) := sub_pos.mpr (by exact_mod_cast r.finite.2)
  have hk : 0 ≤ (k.val : ℝ) := by exact_mod_cast k.property.le
  let e := ENNReal.ofReal (weight k r)
  have eRaw : e = ENNReal.ofReal k.val * ENNReal.ofReal r.confidence /
      ENNReal.ofReal (1 - (r.confidence : ℝ)) := by
    unfold e weight
    push_cast
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_mul hk]
  change ENNReal.ofReal (r.strength : ℝ) * _ = _ ∧
    ENNReal.ofReal (r.strength : ℝ) * _ + ENNReal.ofReal (1 - (r.strength : ℝ)) * _ = e
  rw [← eRaw, ENNReal.ofReal_mul hp, ← add_mul, ← ENNReal.ofReal_add hp hn]
  simp [e]

theorem total_sum (xs : List (Report ι Name)) :
    (revisionMany (xs.map (packet k))).total = ENNReal.ofReal ((policy k).mass xs) := by
  induction xs with
  | nil => simp [Policy.mass]
  | cons r rs ih =>
    rw [List.map_cons, revisionMany_cons, revision_total, ih, (packet_counts k r).2,
      Policy.mass_cons,Rat.cast_add, ENNReal.ofReal_add]
    · rfl
    · exact_mod_cast (weight_pos k r).le
    · exact_mod_cast mass_nonneg k rs

theorem positive_sum (xs : List (Report ι Name)) :
    (revisionMany (xs.map (packet k))).pos = ENNReal.ofReal (positive k xs) := by
  induction xs with
  | nil => simp [positive]
  | cons r rs ih =>
    rw [List.map_cons, revisionMany_cons]
    change (packet k r).pos + (revisionMany (rs.map (packet k))).pos =
        ENNReal.ofReal ((↑(r.strength * weight k r + positive k rs) : ℝ))
    rw [ih, (packet_counts k r).1, Rat.cast_add,Rat.cast_mul, ENNReal.ofReal_add]
    · exact mul_nonneg (by exact_mod_cast r.bounded.1) (by exact_mod_cast (weight_pos k r).le)
    · exact_mod_cast positive_nonneg k rs

theorem display_agrees {xs : List (Report ι Name)} (ne : xs ≠ []) :
    toSTV (ENNReal.ofReal k.val) (revisionMany (xs.map (packet k))) =
      (((display k xs).1 : ℝ), ((display k xs).2 : ℝ)) := by
  have hn : 0 < ((policy k).mass xs : ℝ) := by exact_mod_cast mass_pos k ne
  have hp : 0 ≤ (positive k xs : ℝ) := by exact_mod_cast positive_nonneg k xs
  have hk : 0 < (k.val : ℝ) := by exact_mod_cast k.property
  unfold toSTV toStrength toConfidence display
  rw [total_sum, positive_sum, ite_eq_right (ne_of_gt (ENNReal.ofReal_pos.mpr hn))]
  simp only [Rat.cast_div,Rat.cast_add,← ENNReal.ofReal_add hn.le hk.le,
    ← ENNReal.ofReal_div_of_pos hn,← ENNReal.ofReal_div_of_pos (add_pos hn hk),
    ENNReal.toReal_ofReal (div_nonneg hp hn.le),
    ENNReal.toReal_ofReal (div_nonneg hn.le (add_pos hn hk).le)]

theorem confidence_order (xs ys : List (Report ι Name)) :
    (display k xs).2 ≤ (display k ys).2 ↔ (policy k).mass xs ≤ (policy k).mass ys := by
  have x := add_pos_of_nonneg_of_pos (mass_nonneg k xs) k.property
  have y := add_pos_of_nonneg_of_pos (mass_nonneg k ys) k.property
  unfold display
  rw [div_le_div_iff₀ x y, mul_add, mul_add, mul_comm ((policy k).mass ys) ((policy k).mass xs),
      add_le_add_iff_left, mul_le_mul_iff_left₀ k.property]

/-- The selected explanations are exactly the disjoint sublists of
live reports with highest confidence. For no live nonempty sublist
the mathematical winner is the empty explanation; the readout must
handle this case separately, not interpret it as a negative statement. -/
theorem selected [DecidableEq ι] (offers : List (Report ι Name)) (live : Finset ι)
    (xs : List (Report ι Name)) :
    xs ∈ (policy k).winners ((policy k).build offers) live ↔
      xs.Sublist offers ∧ xs.Pairwise (policy k).separate ∧
        (policy k).support xs ⊆ live ∧
        ∀ ys, ys.Sublist offers → ys.Pairwise (policy k).separate →
          (policy k).support ys ⊆ live → (display k ys).2 ≤ (display k xs).2 := by
  rw [Policy.exact_winners,Policy.winners,List.mem_filter,Policy.wins_iff]
  simp only [Policy.admissible, confidence_order,and_imp,and_assoc]

namespace Example

def scale : Scale := ⟨800,by decide⟩
def west : Report Bool String :=
  ⟨"west",{false},3/4,1/2,by simp,by norm_num,by norm_num⟩
def east : Report Bool String :=
  ⟨"east",{true},1,1/2,by simp,by norm_num,by norm_num⟩
def bridge : Report Bool String :=
  ⟨"bridge",{false,true},1/10,3/5,by simp,by norm_num,by norm_num⟩

theorem separate_votes : display scale [west,east] = (7/8,2/3) := by
  norm_num [display,positive,Policy.mass,policy,weight,scale,west,east]
theorem conflict :
    (display scale [west]).2 < (display scale [bridge]).2 ∧
    (display scale [east]).2 < (display scale [bridge]).2 ∧
    (display scale [bridge]).2 < (display scale [west,east]).2 ∧
    ¬ [bridge,east].Pairwise (policy scale).separate := by
  norm_num [display,positive,Policy.mass,Policy.separate,policy,weight,scale,west,east,bridge]

end Example

end Mettapedia.PLN.Evidence.RevisionPacking
