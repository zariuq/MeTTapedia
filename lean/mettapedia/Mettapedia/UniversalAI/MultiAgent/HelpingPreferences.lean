module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# When do choices separate recipient benefit from private returns?

An opportunity advertises an expected benefit to the recipient and
an expected private return to the donor, before the price of giving.
A price comparison also allows an action-dependent reward (warm glow).
The identification results assume that these channels are exhaustive,
weights are stable, and the reported effects are the ones being valued.
They do not infer experience, sincerity, eligibility, or permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.HelpingPreferences

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Offer (R : Type*) [Zero R] [LE R] where
  benefit : R
  repayment : R
  benefit_nonneg : 0 ≤ benefit
  repayment_nonneg : 0 ≤ repayment

structure Preference (R : Type*) [Zero R] [LE R] where
  giving : R
  recipient : R
  personal : R
  giving_nonneg : 0 ≤ giving
  recipient_nonneg : 0 ≤ recipient
  personal_nonneg : 0 ≤ personal

def value (p : Preference R) (x : Offer R) :=
  p.giving + p.recipient * x.benefit + p.personal * x.repayment

def willing (p : Preference R) (x : Offer R) (price : R) :=
  price ≤ value p x

def concern (p : Preference R) :=
  ∀ x y : Offer R, x.repayment = y.repayment → x.benefit < y.benefit → value p x < value p y

def offers (b r : R) (nb : 0 ≤ b) (nr : 0 ≤ r) : Offer R :=
  ⟨b,r,nb,nr⟩

theorem value_nonneg (p : Preference R) (x : Offer R) : 0 ≤ value p x :=
  add_nonneg (add_nonneg p.giving_nonneg (mul_nonneg p.recipient_nonneg x.benefit_nonneg))
    (mul_nonneg p.personal_nonneg x.repayment_nonneg)

theorem concern_iff (p : Preference R) : concern p ↔ 0 < p.recipient := by
  constructor
  · intro test
    have e := test (offers 0 0 le_rfl le_rfl) (offers 1 0 zero_le_one le_rfl) rfl zero_lt_one
    simpa [value,offers] using e
  intro positive x y eq lt
  unfold value
  rw [eq]
  exact add_lt_add_left (add_lt_add_right (mul_lt_mul_of_pos_left lt positive) _) _

/-- Two decisions can be informative without access to cardinal utility. -/
theorem matched (p : Preference R) (x y : Offer R) (price : R)
    (fixed : x.repayment = y.repayment) (lower : ¬ willing p x price)
    (higher : willing p y price) : concern p ∧ x.benefit < y.benefit := by
  have rise : value p x < value p y := lt_of_lt_of_le (lt_of_not_ge lower) higher
  unfold value at rise
  rw [fixed] at rise
  have strict : p.recipient * x.benefit < p.recipient * y.benefit := by linarith
  constructor
  · rw [concern_iff]
    by_contra! h
    rw [le_antisymm h p.recipient_nonneg,zero_mul,zero_mul] at strict
    exact (lt_irrefl _ strict)
  exact lt_of_mul_lt_mul_left strict p.recipient_nonneg

variable (panel : Set (Offer R))

def indistinguishable (p q : Preference R) :=
  ∀ x ∈ panel, ∀ price : R, 0 ≤ price → (willing p x price ↔ willing q x price)

theorem same_iff (p q : Preference R) :
    indistinguishable panel p q ↔ ∀ x ∈ panel, value p x = value q x := by
  constructor
  · intro h x mem
    exact le_antisymm ((h x mem _ (value_nonneg p x)).mp le_rfl)
      ((h x mem _ (value_nonneg q x)).mpr le_rfl)
  intro h x mem price _
  rw [willing,willing,h x mem]

def confounded :=
  ∃ a b : R, ∀ x ∈ panel, x.benefit = a + b*x.repayment

def identifies :=
  ∀ p q : Preference R, indistinguishable panel p q → p.recipient = q.recipient

theorem sufficient (independent : ¬ confounded panel) : identifies panel := by
  intro p q eq
  by_contra diff
  apply independent
  refine ⟨(q.giving - p.giving)/(p.recipient - q.recipient),
    (q.personal - p.personal)/(p.recipient - q.recipient),fun x mem => ?_⟩
  have h := (same_iff panel p q).mp eq x mem
  unfold value at h
  have pos := sub_ne_zero.mpr diff
  field_simp
  linarith

/-- Even nonnegative motives need not be distinguishable. Construct
one profile with unit concern and one with no direct concern at all. -/
theorem imitation (tied : confounded panel) :
    ∃ p q : Preference R, concern p ∧ q.recipient = 0 ∧ indistinguishable panel p q := by
  obtain ⟨a,b,tie⟩ := tied
  let p : Preference R := ⟨max (-a) 0,1,max (-b) 0,le_max_right ..,zero_le_one,le_max_right ..⟩
  let q : Preference R := ⟨max (-a) 0 + a,0,max (-b) 0 + b,
    by linarith [le_max_left (-a) (0:R)],le_rfl,by linarith [le_max_left (-b) (0:R)]⟩
  refine ⟨p,q,(concern_iff p).mpr zero_lt_one,rfl,(same_iff ..).mpr ?_⟩
  intro x mem
  simp only [value,p,q,tie x mem]
  ring

theorem identifies_iff : identifies panel ↔ ¬ confounded panel := by
  refine ⟨?_,sufficient panel⟩
  intro identify tied
  obtain ⟨p,q,direct,no,eq⟩ := imitation panel tied
  have pos := (concern_iff p).mp direct
  rw [identify p q eq,no] at pos
  exact lt_irrefl _ pos

theorem sign_iff :
    (∀ p q, indistinguishable panel p q → (concern p ↔ concern q)) ↔ ¬ confounded panel := by
  constructor
  · intro test tied
    obtain ⟨p,q,direct,no,eq⟩ := imitation panel tied
    have pos := (concern_iff q).mp ((test _ _ eq).mp direct)
    rw [no] at pos
    exact lt_irrefl _ pos
  intro free p q eq
  rw [concern_iff,concern_iff,sufficient panel free p q eq]

def contrast (x y : Offer R) :=
  x.repayment = y.repayment ∧ x.benefit ≠ y.benefit

def area (x y z : Offer R) :=
  (z.benefit-x.benefit)*(y.repayment-x.repayment) -
  (z.repayment-x.repayment)*(y.benefit-x.benefit)

theorem matched_pair {x y : Offer R} (hx : x ∈ panel) (hy : y ∈ panel)
    (diff : contrast x y) : identifies panel := by
  apply sufficient
  rintro ⟨a,b,tie⟩
  apply diff.2
  rw [tie x hx,tie y hy,diff.1]

theorem triangle {x y z : Offer R} (hx : x ∈ panel) (hy : y ∈ panel) (hz : z ∈ panel)
    (diff : area x y z ≠ 0) : identifies panel := by
  apply sufficient
  rintro ⟨a,b,tie⟩
  apply diff
  rw [area,tie x hx,tie y hy,tie z hz]
  ring

/-- Without a matched pair it takes at most three kinds of offers.
Each offer is tested over prices, not just at one binary choice. -/
theorem witness :
    identifies panel ↔
      (∃ x ∈ panel, ∃ y ∈ panel, contrast x y) ∨
      (∃ x ∈ panel, ∃ y ∈ panel, ∃ z ∈ panel, area x y z ≠ 0) := by
  constructor
  · intro detect
    by_contra! h
    apply (identifies_iff panel).mp detect
    by_cases two : ∃ x ∈ panel, ∃ y ∈ panel, x.repayment ≠ y.repayment
    · obtain ⟨x,hx,y,hy,ne⟩ := two
      let m := (y.benefit-x.benefit)/(y.repayment-x.repayment)
      refine ⟨x.benefit-m*x.repayment,m,fun z hz => ?_⟩
      have aligned := h.2 x hx y hy z hz
      have den := sub_ne_zero.mpr (Ne.symm ne)
      unfold area at aligned
      unfold m
      field_simp
      linarith
    push Not at two
    by_cases nonempty : panel.Nonempty
    · obtain ⟨x,hx⟩ := nonempty
      refine ⟨x.benefit,0,fun y hy => ?_⟩
      have same : y.benefit = x.benefit :=
        by_contra fun neq => (h.1 y hy x hx) ⟨two y hy x hx,neq⟩
      simp [same]
    exact ⟨0,0,fun x hx => (nonempty ⟨x,hx⟩).elim⟩
  rintro (⟨_,x,_,y,ne⟩|⟨_,x,_,y,_,z,ne⟩)
  · exact matched_pair panel x y ne
  exact triangle panel x y z ne

def determinant (x y z : Offer R) (u v w : R) :=
  (w-u)*(y.repayment-x.repayment) - (z.repayment-x.repayment)*(v-u)

omit [IsStrictOrderedRing R] in
/-- Recover the direct weight from three exact reservation prices. -/
theorem recover (p : Preference R) (x y z : Offer R) (ne : area x y z ≠ 0) :
    determinant x y z (value p x) (value p y) (value p z) / area x y z = p.recipient := by
  apply (div_eq_iff ne).mpr
  unfold determinant value area
  ring

omit [IsStrictOrderedRing R] in
/-- An unrecorded *private* reward from a visible cue can substitute
for direct concern on a panel, even if repayment alone cannot. -/
theorem hidden_cue (p : Preference R) {K : Type*} (cue : Offer R → K)
    (read : K → R) (linked : ∀ x ∈ panel, read (cue x) = x.benefit) :
    ∃ privateGain : K → R, ∀ x ∈ panel, ∀ price : R,
      willing p x price ↔ price ≤ privateGain (cue x) + p.personal*x.repayment := by
  refine ⟨fun k => p.giving + p.recipient * read k,fun x hx price => ?_⟩
  simp only [willing,value,linked x hx]

def direct : Preference R := ⟨0,1,0,le_rfl,zero_le_one,le_rfl⟩
def exchange : Preference R := ⟨0,0,1,le_rfl,le_rfl,zero_le_one⟩
def glow : Preference R := ⟨1,0,0,zero_le_one,le_rfl,le_rfl⟩

theorem barter_only :
    indistinguishable {x : Offer R | x.benefit = x.repayment} direct exchange := by
  apply (same_iff ..).mpr
  intro x eq
  change x.benefit = x.repayment at eq
  simp [value,direct,exchange,eq]

theorem same_gift :
    indistinguishable {x : Offer R | x.benefit = 1 ∧ x.repayment = 0} direct glow := by
  apply (same_iff ..).mpr
  intro x h
  simp [value,direct,glow,h.1]

theorem full_panel : identifies (Set.univ : Set (Offer R)) :=
  matched_pair _ (Set.mem_univ (offers 0 0 le_rfl le_rfl))
    (Set.mem_univ (offers 1 0 zero_le_one le_rfl)) ⟨rfl,zero_ne_one⟩

end Mettapedia.UniversalAI.MultiAgent.HelpingPreferences
