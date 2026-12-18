module

public import Mettapedia.UniversalAI.MultiAgent.HelpingPreferences
public import Mettapedia.Logic.Metaphysics.ObservableReports
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Finite choice experiments do not decide recipient concern

In the stable three-channel preference model, a positive matched
contrast can certify sensitivity to recipient benefit. Even an
adaptive interrogation terminating after finitely many probes on the
zero profile cannot in general certify *absence* of such sensitivity.
The probes are hypothetical price comparisons, not permission to
intervene in another person's circumstances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.FiniteMotiveTests

open HelpingPreferences
open Mettapedia.Logic.Metaphysics.Ultrainfinite

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Comparison (R : Type*) [Zero R] [LE R] where
  offer : Offer R
  price : R
  price_nonneg : 0 ≤ price

def increase (p : Preference R) (a : R) (nonneg : 0 ≤ a) : Preference R :=
  { p with
    recipient := p.recipient + a
    recipient_nonneg := add_nonneg p.recipient_nonneg nonneg}

theorem shift (p : Preference R) (x : Offer R) {a : R} (ha : 0 ≤ a) :
    value (increase p a ha) x = value p x + a * x.benefit := by
  simp only [value,increase,add_mul]
  ring

theorem finite_stability (p : Preference R) (menu : List (Comparison R)) :
    ∃ ε : R, 0 < ε ∧ ∀ δ : R, ∀ h : 0 ≤ δ, δ < ε → ∀ t ∈ menu,
      (willing (increase p δ h) t.offer t.price ↔ willing p t.offer t.price) := by
  induction menu with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons t menu ih =>
    obtain ⟨e,pos,stable⟩ := ih
    by_cases yes : willing p t.offer t.price
    · refine ⟨e,pos,?_⟩
      intro δ h le x m
      rcases List.mem_cons.mp m with rfl|u
      · unfold willing
        rw [shift]
        exact iff_of_true (le_add_of_le_of_nonneg yes (mul_nonneg h x.offer.benefit_nonneg)) yes
      exact stable _ _ le x u
    have slack := sub_pos.mpr (lt_of_not_ge yes)
    have above : 0 < t.offer.benefit + 1 := add_pos_of_nonneg_of_pos t.offer.benefit_nonneg zero_lt_one
    refine ⟨min e ((t.price - value p t.offer)/(t.offer.benefit + 1)),
      lt_min pos (div_pos slack above),?_⟩
    intro δ h lt x m
    rcases List.mem_cons.mp m with rfl|u
    · refine iff_of_false ?_ yes
      unfold willing
      rw [shift]
      have short := (lt_div_iff₀ above).mp (lt_min_iff.mp lt).2
      rw [mul_add,mul_one] at short
      linarith
    exact stable _ _ (lt_min_iff.mp lt).1 x u

/-- No offer with a negative payoff or a negative price is needed. -/
def low (R : Type*) [Zero R] [Preorder R] : Offer R :=
  ⟨0,0,le_rfl,le_rfl⟩

def high (R : Type*) [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] : Offer R :=
  ⟨1,0,zero_le_one,le_rfl⟩

def paired (price : R) (nonneg : 0 ≤ price) (i : ℕ) : Comparison R :=
  ⟨if i = 0 then low R else high R, price, nonneg⟩

/-- If the lower-benefit proposal already succeeds, this price
    does not distinguish the channels. -/
def contrastTest : DecisionTree Bool :=
  .query 0 (.query 1 (.answer false) (.answer true)) (.answer false)

variable (ask : ℕ → Comparison R)

def reports (p : Preference R) (i : ℕ) :=
  decide ((ask i).price ≤ value p (ask i).offer)

/-- An unchanged transcript includes the chosen questions, not just
    the final result. Even the choice of later tests cannot help. -/
theorem replay {V : Type*} (d : DecisionTree V) (p : Preference R) :
    ∃ ε : R, 0 < ε ∧ ∀ δ : R, ∀ h : 0 ≤ δ, δ < ε →
      d.trace (reports ask (increase p δ h)) = d.trace (reports ask p) ∧
        d.run (reports ask (increase p δ h)) = d.run (reports ask p) := by
  let tape := d.trace (reports ask p)
  obtain ⟨e,positive,stable⟩ :=
    finite_stability p (tape.map (fun entry => ask entry.1))
  refine ⟨e,positive,fun δ h lt => (d.trace_sound _).1.replay ?_⟩
  intro pair seen
  have eq := stable δ h lt (ask pair.1) (List.mem_map_of_mem seen)
  unfold willing at eq
  have change : reports ask (increase p δ h) pair.1 = reports ask p pair.1 :=
    Bool.eq_iff_iff.mpr (by simp only [reports,decide_eq_true_iff,eq])
  exact change.trans ((d.trace_sound _).2 _ seen)

/-- No uniformly sound finite test of this form can ever
    certify absence of concern. -/
theorem no_negative_certificate (d : DecisionTree Bool)
    (honest : ∀ p : Preference R, d.run (reports ask p) = true → ¬ concern p)
    (p : Preference R) : d.run (reports ask p) = false := by
  obtain ⟨e,positive,stable⟩ := replay ask d p
  have pos := half_pos positive
  have fixed := (stable (e/2) pos.le (half_lt_self positive)).2
  apply Bool.eq_false_iff.mpr
  intro answer
  exact honest _ (fixed.trans answer) ((concern_iff _).mpr
    (add_pos_of_nonneg_of_pos p.recipient_nonneg pos))

theorem contrast_result (p : Preference R) (price : R) (nonneg : 0 ≤ price) :
    contrastTest.run (reports (paired price nonneg) p) = true ↔
      p.giving < price ∧ price ≤ p.giving + p.recipient := by
  simp [contrastTest,DecisionTree.run,reports,paired,value,low,high]

theorem positive_certificate (p : Preference R) (price : R) (nonneg : 0 ≤ price)
    (test : contrastTest.run (reports (paired price nonneg) p) = true) : concern p := by
  obtain ⟨lower,higher⟩ := (contrast_result ..).mp test
  rw [concern_iff]
  linarith

theorem rational_probes [Archimedean R] (p : Preference R) :
    concern p ↔ ∃ price : ℚ, ∃ ok : 0 ≤ (price : R),
      contrastTest.run (reports (paired (price : R) ok) p) = true := by
  constructor
  · intro cares
    have pos := (concern_iff _).mp cares
    obtain ⟨price,left,right⟩ := exists_rat_btwn (show p.giving < p.giving + p.recipient by linarith)
    exact ⟨price,p.giving_nonneg.trans left.le,(contrast_result ..).mpr ⟨left,right.le⟩⟩
  rintro ⟨price,ok,test⟩
  exact positive_certificate _ _ ok test

/-- A finite calibrated menu of prices h,2h,...,nh. The scanner
    short-circuits on a successful contrast. -/
def scan (p : Preference R) (h : R) (pos : 0 < h) : ℕ → Bool
  | 0 => false
  | n+1 => scan p h pos n ||
      contrastTest.run (reports (paired (((n : R)+1)*h)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) pos.le)) p)

theorem scan_sound (p : Preference R) (h : R) (pos : 0 < h) {n : ℕ}
    (found : scan p h pos n = true) : concern p := by
  induction n with
  | zero => cases found
  | succ n ih =>
    rw [scan,Bool.or_eq_true] at found
    exact found.elim ih (fun ok => positive_certificate _ _ _ ok)

theorem scan_complete (p : Preference R) (h : R) (pos : 0 < h) {n : ℕ}
    (ceiling : p.giving < n*h) (gap : h ≤ p.recipient) :
    scan p h pos n = true := by
  induction n with
  | zero =>
    simp at ceiling
    exact (not_lt.mpr p.giving_nonneg ceiling).elim
  | succ n ih =>
    rw [scan,Bool.or_eq_true]
    by_cases earlier : p.giving < n*h
    · exact .inl (ih earlier)
    right
    rw [contrast_result]
    rw [Nat.cast_succ] at ceiling
    exact ⟨ceiling,by rw [add_mul,one_mul]; exact add_le_add (le_of_not_gt earlier) gap⟩

theorem decide_with_gap (p : Preference R) (h : R) (pos : 0 < h) {n : ℕ}
    (ceiling : p.giving < n*h) (gap : p.recipient = 0 ∨ h ≤ p.recipient) :
    scan p h pos n = true ↔ concern p := by
  refine ⟨scan_sound p h pos,fun yes => scan_complete p h pos ceiling ?_⟩
  exact gap.resolve_left (ne_of_gt ((concern_iff p).mp yes))

namespace Controls

def gentle : Preference ℚ := ⟨0,1/4,0,le_rfl,by norm_num,le_rfl⟩

theorem missed_at_unit_spacing (n : ℕ) :
    scan gentle 1 zero_lt_one n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,ih,Bool.false_or,Bool.eq_false_iff]
    intro yes
    have bound := ((contrast_result ..).mp yes).2
    have h : (0 : ℚ) ≤ n := Nat.cast_nonneg _
    simp only [gentle] at bound
    linarith

theorem finer :
    scan gentle (1/4) (by norm_num) 1 = true ∧
    scan (glow : Preference ℚ) (1/4) (by norm_num) 7 = false ∧
    scan (exchange : Preference ℚ) (1/4) (by norm_num) 7 = false := by
  refine ⟨scan_complete _ _ _ (by norm_num [gentle]) le_rfl,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    have := (concern_iff _).mp (scan_sound _ _ _ hit)
    exact lt_irrefl _ this
  apply Bool.eq_false_iff.mpr
  intro hit
  have := (concern_iff _).mp (scan_sound _ _ _ hit)
  exact lt_irrefl _ this

end Controls

end Mettapedia.UniversalAI.MultiAgent.FiniteMotiveTests
