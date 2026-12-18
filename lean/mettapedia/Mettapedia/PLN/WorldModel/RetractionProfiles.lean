module

public import Mettapedia.GSLT.Dynamics.SupportCounts
public import Mettapedia.PLN.WorldModel.ProvenanceRetraction

/-!
# Observations on causal deletion of how-provenance

A count is evaluation at one *after* withdrawing the selected tokens.
An event is Boolean survival. Arbitrary correlations of cause variables
are admitted by a finite distribution on complete worlds. Equality under
every such law is sharply different from equality under one chosen law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.WorldModel.RetractionProfiles

open MvPolynomial ProvenanceRetraction
open Mettapedia.GSLT.Dynamics.ProvenanceInterpretation
open Mettapedia.GSLT.Dynamics.SupportProfiles

variable {P : Type} [DecidableEq P]

theorem survivors (r : Finset P) (ds : List (Derivation P)) :
    surviving r ds = retain List.toFinset r ds := by
  apply List.filter_congr
  intro d _
  simp [Finset.disjoint_left]

theorem counted (r : Finset P) (ds : List (Derivation P)) :
    eval₂ (Nat.castRingHom ℕ) (fun _ => 1) (deletion r (provenance ds)) =
      (retain List.toFinset r ds).length := by
  rw [interp_deletion_provenance, survivors]
  generalize retain List.toFinset r ds = xs
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    have one : interpDeriv (fun _ => (1 : ℕ)) d = 1 := by
      induction d with
      | nil => rfl
      | cons a d h => simp [interpDeriv] at h ⊢
    change interpDeriv _ d + interpSet _ xs = _
    rw [one, ih, List.length_cons, Nat.add_comm]

/-- The deletion-profile quotient of a symbolic polynomial. -/
theorem counted_iff (ds es : List (Derivation P)) :
    (∀ r, eval₂ (Nat.castRingHom ℕ) (fun _ => 1) (deletion r (provenance ds)) =
      eval₂ (Nat.castRingHom ℕ) (fun _ => 1) (deletion r (provenance es))) ↔
      multiplicity List.toFinset ds = multiplicity List.toFinset es := by
  simp only [counted, counts_exact]

theorem event_iff (ds : List (Derivation P)) (w : World P) :
    eventOf ds w = true ↔ possible List.toFinset ds {p | w p = true} := by
  simp [eventOf, holds, possible, Set.subset_def]

theorem event_exact (ds es : List (Derivation P)) :
    eventOf ds = eventOf es ↔ basis List.toFinset ds = basis List.toFinset es := by
  constructor
  · intro h
    apply (boolean_exact ..).mp
    intro r
    rw [survives_iff, survives_iff]
    have same := congrArg (· = true) (congrFun h (fun p => decide (p ∉ r)))
    rw [event_iff, event_iff] at same
    simp only [decide_eq_true_eq] at same
    exact iff_of_eq same
  · intro h
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [event_iff, event_iff, possible_iff, possible_iff, h]

/-- Mixtures of complete worlds. Two tokens may be perfectly correlated;
normalization and nonnegativity are obligations of the supplied model. -/
structure Law (P : Type) where
  rows : List (World P × ℚ)
  positive : ∀ row ∈ rows, 0 ≤ row.2
  total : (rows.map Prod.snd).sum = 1

def mass (μ : Law P) (ds : List (Derivation P)) : ℚ :=
  (μ.rows.map fun row => if eventOf ds row.1 then row.2 else 0).sum

def dirac (w : World P) : Law P :=
  ⟨[(w,1)], by simp, by simp⟩

/-- Necessity uses only point masses. No independence or uniform prior. -/
theorem mass_exact (ds es : List (Derivation P)) :
    (∀ μ : Law P, mass μ ds = mass μ es) ↔ basis List.toFinset ds = basis List.toFinset es := by
  rw [← event_exact]
  constructor
  · intro test
    funext w
    have e := test (dirac w)
    cases h : eventOf ds w <;> cases k : eventOf es w <;>
      simp [mass, dirac,h,k] at e ⊢
  · intro h μ
    unfold mass
    rw [h]

namespace Controls

/-- The two sources agree in this model, and either report is true
in half the mass. Their conjunction still has mass one half. -/
def linked : Law Bool :=
  ⟨[(fun _ => true,1/2), (fun _ => false,1/2)], by norm_num, by norm_num⟩

theorem correlation :
    mass linked [[true]] = 1/2 ∧ mass linked [[false]] = 1/2 ∧
    mass linked [[true,false]] = 1/2 ∧
    mass linked [[true,false]] ≠ mass linked [[true]] * mass linked [[false]] ∧
    basis List.toFinset [[true]] ≠ basis List.toFinset [[false]] := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩ <;> norm_num [mass, linked, eventOf, holds]

theorem same_names_other_dependencies :
    eval₂ (Nat.castRingHom ℕ) (fun _ => 1)
      (deletion {0,1} (provenance ([[0,1],[2,3]] : List (Derivation ℕ)))) = 1 ∧
    eval₂ (Nat.castRingHom ℕ) (fun _ => 1)
      (deletion {0,1} (provenance ([[0,2],[1,3]] : List (Derivation ℕ)))) = 0 := by
  rw [counted, counted]
  decide

end Controls
end Mettapedia.PLN.WorldModel.RetractionProfiles
