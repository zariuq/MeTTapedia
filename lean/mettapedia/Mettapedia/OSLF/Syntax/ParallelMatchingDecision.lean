module

public import Mettapedia.OSLF.Syntax.ParallelMatchingBounds

/-!
# Exact class-labelled matching for parallel process rules

The rule may test for repeated variables and use arbitrary nested parallel
patterns. Every ordinary variable must appear on the left. The action
includes both its captures and the enclosing parallel frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Matching

open Inventory QuotientMatching

variable {Γ : Ctx psig}

variable {P : UnpositionedRewrite eqSig}

def same (t u : Proc) : Bool :=
  countOut 0 t == countOut 0 u && countOut 1 t == countOut 1 u &&
    countOut 2 t == countOut 2 u

theorem same_iff (t u : Proc) : same t u = true ↔ EqClosure ac1 t u := by
  simp only [same, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩
    apply eq_of_countOut_eq
    intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · intro h
    exact ⟨⟨countOut_invariant 0 h, countOut_invariant 1 h⟩, countOut_invariant 2 h⟩

abbrev Raw (P : UnpositionedRewrite eqSig) := Firing.Raw P [] PSrt.proc
abbrev Label (P : UnpositionedRewrite eqSig) := Firing ac1 P [] PSrt.proc

def labels (P : UnpositionedRewrite eqSig) (x : Proc) : List (Raw P) :=
  (box P x).find same x

theorem labels_iff (hp : Covered P) (x : Proc) (p : Label P) :
    (∃ e ∈ labels P x, Firing.project ac1 e = p) ↔ p.source = Quotient.mk _ x :=
  (box P x).exact_iff same_iff x (covers P hp x) p

/-- All future labels are preserved and reflected across representatives. -/
theorem invariant (hp : Covered P) {x y : Proc} (h : EqClosure ac1 x y) (p : Label P) :
    (∃ e ∈ labels P x, Firing.project ac1 e = p) ↔
      (∃ e ∈ labels P y, Firing.project ac1 e = p) := by
  rw [labels_iff hp, labels_iff hp, Quotient.sound h]

def asks (x y : Proc) (check : Raw P → Bool) : Bool :=
  (labels P x).any fun e => check e && same e.target y

theorem asks_iff (hp : Covered P) (x y : Proc)
    {check : Raw P → Bool} {test : Label P → Prop}
    (correct : ∀ e, check e = true ↔ test (Firing.project ac1 e)) :
    asks x y check = true ↔
      Firing.Reads test (Quotient.mk _ x) (Quotient.mk _ y) := by
  rw [(box P x).reads_iff same_iff x (covers P hp x), asks, List.any_eq_true]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  rw [Bool.and_eq_true, correct, same_iff]
  exact and_congr_right fun _ => ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- Forgetting the payload recovers ordinary reduction modulo AC and unit. -/
def step (R : PositionedRewrite eqSig) (x y : Proc) : Bool :=
  (labels R.unpositioned x).any fun e => same e.target y

theorem step_iff (R : PositionedRewrite eqSig) (hp : Covered R.unpositioned)
    (x y : Proc) : step R x y = true ↔ StepModE ac1 R x y := by
  rw [← stepQ_mk, Firing.stepQ_iff, step, List.any_eq_true]
  constructor
  · rintro ⟨e, he, eq⟩
    exact ⟨_, (labels_iff hp _ _).mp ⟨e, he, rfl⟩,
      (Firing.target_project e).trans (Quotient.sound ((same_iff _ _).mp eq))⟩
  · rintro ⟨p, hs, hu⟩
    obtain ⟨e, he, rfl⟩ := (labels_iff hp _ p).mpr hs
    exact ⟨e, he, (same_iff _ _).mpr (Quotient.exact
      ((Firing.target_project _).symm.trans hu))⟩

end Mettapedia.OSLF.Binding.ParallelFragment.Matching

