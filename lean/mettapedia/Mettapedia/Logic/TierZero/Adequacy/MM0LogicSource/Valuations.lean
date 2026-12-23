module

public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Tauto

/-!
# Propositional steps by valuations

A set of formulas is a `PropositionalTheory` if it contains three axioms about implication and negation, the
axioms `ax_1`, `ax_2` and `ax_3` of `peano.mm0`, and is closed under modus ponens. `PropositionalTheory.complete` is
the completeness theorem for it: a formula belongs to the set if every valuation that respects implication and
negation, and makes all formulas of the set true, makes it true. So a propositional step in a theory needs no
derivation; it is enough to check it for truth values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource

variable {F : Type} {im : F → F → F} {no : F → F}

/-- The set contains the axioms about implication and negation, and is closed under modus ponens. -/
structure PropositionalTheory (im : F → F → F) (no : F → F) (S : Set F) : Prop where
  first : ∀ p q, im p (im q p) ∈ S
  second : ∀ p q r, im (im p (im q r)) (im (im p q) (im p r)) ∈ S
  third : ∀ p q, im (im (no p) (no q)) (im q p) ∈ S
  mp : ∀ {p q}, im p q ∈ S → p ∈ S → q ∈ S

namespace PropositionalTheory
variable {S : Set F} (h : PropositionalTheory im no S) {p q r : F}
include h

theorem self (p : F) : im p p ∈ S := h.mp (h.mp (h.second p (im p p) p) (h.first p (im p p))) (h.first p p)

/-- What follows from a formula is a theory again. -/
theorem below (q : F) : PropositionalTheory im no {r | im q r ∈ S} where
  first p r := h.mp (h.first _ q) (h.first p r)
  second p r s := h.mp (h.first _ q) (h.second p r s)
  third p r := h.mp (h.first _ q) (h.third p r)
  mp {p r} hpr hp := h.mp (h.mp (h.second q p r) hpr) hp

theorem weaker (hp : p ∈ S) (q : F) : im q p ∈ S := h.mp (h.first p q) hp

theorem explode (hn : no p ∈ S) (hp : p ∈ S) (q : F) : q ∈ S := h.mp (h.mp (h.third q p) (h.weaker hn (no q))) hp

theorem clavius (hp : im (no p) p ∈ S) : p ∈ S :=
  h.mp (h.mp (h.third p (im (no p) p)) ((h.below (no p)).explode (h.self (no p)) hp _)) hp

theorem double (hp : no (no p) ∈ S) : p ∈ S :=
  h.clavius ((h.below (no p)).explode (h.weaker hp _) (h.self (no p)) p)

theorem refute (hp : im p (no p) ∈ S) : no p ∈ S :=
  h.clavius ((h.below (no (no p))).mp (h.weaker hp _) ((h.below (no (no p))).double (h.self _)))

theorem cases (hq : im q p ∈ S) (hn : im (no q) p ∈ S) : p ∈ S := by
  refine h.clavius ((h.below (no p)).mp (h.weaker hn _) ((h.below (no p)).refute ?_))
  have both := (h.below (no p)).below q
  exact both.explode ((h.below (no p)).weaker (h.self (no p)) q) (h.weaker hq (no p)) (no q)

/-- **A formula that every valuation of the theory makes true belongs to the theory.** -/
theorem complete (all : ∀ e : F → Prop, (∀ p q, e (im p q) ↔ (e p → e q)) → (∀ p, e (no p) ↔ ¬ e p) → (∀ p ∈ S, e p) →
    e p) : p ∈ S := by
  by_contra absent
  obtain ⟨M, above, ⟨⟨theory, out⟩, greatest⟩⟩ := zorn_subset_nonempty {M | PropositionalTheory im no M ∧ p ∉ M}
    (fun c inside chain ⟨M₀, member⟩ => by
      refine ⟨⋃₀ c, ⟨⟨fun p q => ⟨M₀, member, (inside member).1.first p q⟩, fun p q r => ⟨M₀, member, (inside member).1.second p q r⟩,
        fun p q => ⟨M₀, member, (inside member).1.third p q⟩, ?_⟩, ?_⟩, fun M hM => Set.subset_sUnion_of_mem hM⟩
      · rintro p q ⟨M₁, h₁, hpq⟩ ⟨M₂, h₂, hp⟩
        rcases chain.total h₁ h₂ with le | le
        · exact ⟨M₂, h₂, (inside h₂).1.mp (le hpq) hp⟩
        · exact ⟨M₁, h₁, (inside h₁).1.mp hpq (le hp)⟩
      · rintro ⟨M, hM, hp⟩
        exact (inside hM).2 hp) S ⟨h, absent⟩
  have other : ∀ q, q ∉ M → im q p ∈ M := fun q hq => by
    by_contra outside
    exact hq (greatest (y := {r | im q r ∈ M}) ⟨theory.below q, outside⟩ (fun r hr => theory.weaker hr q) (theory.self q))
  have negation : ∀ q, no q ∈ M ↔ q ∉ M := fun q =>
    ⟨fun hn hq => out (theory.explode hn hq p), fun hq => by
      by_contra hn
      exact out (theory.cases (other q hq) (other _ hn))⟩
  refine out (all (· ∈ M) (fun q r => ⟨theory.mp, fun step => ?_⟩) negation fun q hq => above hq)
  by_cases hr : r ∈ M
  · exact theory.weaker hr q
  · have hn := (negation q).mpr fun hq => hr (step hq)
    exact (theory.below q).explode (theory.weaker hn q) (theory.self q) r

end PropositionalTheory

/-- Every tautology of the pattern belongs to a theory, for instance Peirce's law. -/
example {S : Set F} (h : PropositionalTheory im no S) (p q : F) : im (im (im p q) p) p ∈ S :=
  h.complete fun e him _ _ => by simp only [him]; tauto

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
