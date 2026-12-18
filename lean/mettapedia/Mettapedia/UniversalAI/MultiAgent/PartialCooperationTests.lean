module

public import Mettapedia.UniversalAI.MultiAgent.ContextualHelping
public import Mettapedia.UniversalAI.MultiAgent.FiniteMotiveTests

/-!
# Finite certificates on contextual response curves

Four accepted or declined offers can certify a positive coefficient in
the crossed panel. A missing comparison is not a decline. Conversely,
no finite adaptive test of the stated price responses can certify that
the coefficient is zero over the unrestricted preference class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.PartialCooperationTests

open ContextualHelping Mettapedia.Logic.Metaphysics.Ultrainfinite

variable {C P X R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Study C P X R) (action : ℕ → X) (cost : ℕ → {a : R // 0 ≤ a})

def replies (p : Preference C P R) (i : ℕ) :=
  decide ((cost i).val ≤ threshold s p (action i))

def increase (p : Preference C P R) (a : R) (ok : 0 ≤ a) : Preference C P R :=
  {p with recipient := p.recipient + a, recipient_nonneg := add_nonneg p.recipient_nonneg ok}

/-- Hold the two background rewards fixed when the recipient coefficient
    varies. This is a proof reduction, not information given to the tester. -/
def encode (p : Preference C P R) (i : ℕ) : FiniteMotiveTests.Comparison R where
  offer := HelpingPreferences.offers (s.benefit (action i))
    (p.giving (s.context (action i)) + p.personal (s.privateReturn (action i)))
    (s.nonnegative _) (add_nonneg (p.giving_nonneg _) (p.personal_nonneg _))
  price := cost i
  price_nonneg := (cost i).property

def linear (p : Preference C P R) : HelpingPreferences.Preference R :=
  ⟨0,p.recipient,1,le_rfl,p.recipient_nonneg,zero_le_one⟩

theorem rerouted (p : Preference C P R) :
    FiniteMotiveTests.reports (encode s action cost p) (linear p) =
      replies s action cost p := by
  funext i
  simp only [FiniteMotiveTests.reports,replies,encode,linear,HelpingPreferences.offers,
    HelpingPreferences.value,threshold,zero_add,one_mul]
  exact decide_eq_decide.mpr (iff_of_eq (congrArg (fun y => (cost i).val ≤ y) (add_comm _ _)))

theorem stable {V : Type*} (d : DecisionTree V) (p : Preference C P R) :
    ∃ ε : R, 0 < ε ∧ ∀ δ : R, ∀ h : 0 ≤ δ, δ < ε →
      d.trace (replies s action cost (increase p δ h)) = d.trace (replies s action cost p) ∧
      d.run (replies s action cost (increase p δ h)) = d.run (replies s action cost p) := by
  obtain ⟨ε,pos,stable⟩ :=
    FiniteMotiveTests.replay (encode s action cost p) d (linear p)
  refine ⟨ε,pos,fun δ h lt => ?_⟩
  rw [← rerouted,← rerouted s action cost p]
  exact stable δ h lt

theorem no_zero_certificate (d : DecisionTree Bool)
    (honest : ∀ p : Preference C P R, d.run (replies s action cost p) = true → p.recipient = 0)
    (p : Preference C P R) : d.run (replies s action cost p) = false := by
  obtain ⟨ε,pos,nearby⟩ := stable s action cost d p
  have gt := half_pos pos
  have eq := (nearby _ gt.le (half_lt_self pos)).2
  apply Bool.eq_false_iff.mpr
  intro yes
  exact (ne_of_gt (add_pos_of_nonneg_of_pos p.recipient_nonneg gt))
    (honest _ (eq.trans yes))

namespace Crossed

open ContextualHelping.Crossed

def signal (t price : Cell → R) (x : Cell) := decide (price x ≤ t x)

/-- Two accepts and two declines with the same total price on each
    diagonal. Nonresponses have no Boolean reading here. -/
def certifies (price : Cell → R) (vote : Cell → Bool) : Bool :=
  decide (gap price = 0) && vote (false,false) && vote (true,true) &&
    !vote (false,true) && !vote (true,false)

theorem evidence {t price : Cell → R} (h : certifies price (signal t price) = true) :
    0 < gap t := by
  simp only [certifies,signal,Bool.and_eq_true,decide_eq_true_iff,
    Bool.not_eq_true',decide_eq_false_iff_not,not_le] at h
  obtain ⟨⟨⟨⟨eq,a⟩,d⟩,b⟩,c⟩ := h
  unfold gap at *
  linarith

theorem certificate_exists (t : Cell → R) (pos : ∀ i, 0 ≤ t i) :
    (∃ price, (∀ i, 0 ≤ price i) ∧ certifies price (signal t price) = true) ↔ 0 < gap t := by
  refine ⟨fun ⟨_,_,test⟩ => evidence test,?_⟩
  intro good
  let price (x : Cell) := if x.1 = x.2 then t x else t x + gap t / 2
  refine ⟨price,?_,?_⟩
  · intro i
    unfold price
    split
    · exact pos _
    exact add_nonneg (pos _) (half_pos good).le
  have bal : gap price = 0 := by
    simp [price,gap]
    ring
  rw [certifies]
  simp [bal,signal,price,good]

open ContextualHelping.Controls (sample amount positive contrast)

theorem measured (p : Preference Bool Bool ℚ) :
    gap (threshold sample p) = p.recipient := by
  have eq := ratio amount positive Set.univ rfl (by rw [contrast]; decide) p
  rwa [contrast,div_one] at eq

theorem four_prices (p : Preference Bool Bool ℚ) :
    (∃ price, (∀ i, 0 ≤ price i) ∧
      certifies price (signal (threshold sample p) price) = true) ↔ 0 < p.recipient := by
  rw [certificate_exists _ (nonnegative sample p),measured]

end Crossed

end Mettapedia.UniversalAI.MultiAgent.PartialCooperationTests
