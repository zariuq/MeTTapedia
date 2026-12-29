module

public import Mettapedia.Logic.ASP.WellFounded
public import Mettapedia.Logic.ASP.AnswerFamilies
public import Mettapedia.Logic.ASP.CheckerControls

/-!
# Controls for the Kripke–Kleene and well-founded models

The programs of `CheckerControls`, with their computed fixpoints (by `decide`)
read through `coe_kripkeKleeneFin` and `coe_wellFoundedFin`.

* `p :- p.`: the Kripke–Kleene model leaves `p` undetermined (Fitting's operator
  cannot refute self-support), while the well-founded model makes it false; the
  well-founded model is exact, so `{}` is the only stable model.
* `p :- q. q :- p. r :- not p.`: the well-founded model is exactly `{r}`, which
  is therefore the only stable model, obtained here without enumeration.
* `p :- not q. q :- not p.` and `p :- not p.`: nothing is decided; the
  well-founded model is not exact. The first program has two stable models, the
  second none, so an inexact well-founded model says nothing about existence.
* `p :- q. q :- p. p :- not r. r :- not p.`: nothing is decided; both stable
  models lie between the bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ASP.WellFoundedControls

open CheckerControls CheckerControls.Atom Program AFT.Approx OrderDual

/-- Read a computed pair as the model it computes. -/
theorem wellFoundedModel_of {P : Program Atom} {T U : Finset Atom}
    (lower : P.wellFoundedFin.1 = T) (upper : ofDual P.wellFoundedFin.2 = U) :
    P.wellFoundedModel = mk ↑T ↑U := by
  rw [← coe_wellFoundedFin, FinApprox.toApprox, lower, upper]

theorem kripkeKleeneModel_of {P : Program Atom} {T U : Finset Atom}
    (lower : P.kripkeKleeneFin.1 = T) (upper : ofDual P.kripkeKleeneFin.2 = U) :
    P.kripkeKleeneModel = mk ↑T ↑U := by
  rw [← coe_kripkeKleeneFin, FinApprox.toApprox, lower, upper]

/-! ## `p :- p.` -/

theorem selfSupport_kripkeKleene : selfSupport.kripkeKleeneModel = mk ↑(∅ : Finset Atom) ↑({p} : Finset Atom) :=
  kripkeKleeneModel_of (by decide) (by decide)

theorem selfSupport_wellFounded : selfSupport.wellFoundedModel = exact ↑(∅ : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

/-- The Kripke–Kleene model is strictly less precise here. -/
theorem selfSupport_kripkeKleene_ne : selfSupport.kripkeKleeneModel ≠ selfSupport.wellFoundedModel := by
  rw [selfSupport_kripkeKleene, selfSupport_wellFounded]
  intro same
  have := congrArg AFT.Approx.upper same
  simp only [upper_mk, exact, Finset.coe_empty, Finset.coe_singleton] at this
  exact Set.singleton_ne_empty p this

theorem selfSupport_stable_iff (M : Set Atom) : selfSupport.Stable M ↔ M = ∅ := by
  rw [stable_iff_of_wellFoundedModel_eq _ selfSupport_wellFounded, Finset.coe_empty]

/-! ## `p :- q. q :- p. r :- not p.` -/

set_option maxRecDepth 4000 in
theorem unsupportedLoop_wellFounded : unsupportedLoop.wellFoundedModel = exact ↑({r} : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

/-- The unique stable model, read off the well-founded model. -/
theorem unsupportedLoop_stable_iff (M : Set Atom) : unsupportedLoop.Stable M ↔ M = {r} := by
  rw [stable_iff_of_wellFoundedModel_eq _ unsupportedLoop_wellFounded, Finset.coe_singleton]

/-! ## Undecided programs -/

theorem choice_wellFounded : choice.wellFoundedModel = mk ↑(∅ : Finset Atom) ↑({p, q} : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

theorem liar_wellFounded : liar.wellFoundedModel = mk ↑(∅ : Finset Atom) ↑({p} : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem supportedLoop_wellFounded :
    supportedLoop.wellFoundedModel = mk ↑(∅ : Finset Atom) ↑({p, q, r} : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

/-- The two stable models of the choice program lie between the well-founded bounds. -/
theorem choice_models_bracketed :
    (∀ M ∈ choice.stableModels, ↑M ⊆ choice.wellFoundedModel.upper) ∧
      choice.wellFoundedModel.lower = ∅ := by
  rw [choice_wellFounded, choice_stableModels]
  refine ⟨?_, by simp⟩
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl <;> simp

/-- A positive cycle with no source cannot block an outside negative premise. -/
theorem unsupportedLoop_supportedStep :
    unsupportedLoop.supportedStep.lfp = {r} := by
  rw [supportedStep_lfp, unsupportedLoop_wellFounded]
  exact Finset.coe_singleton r

/-- A rule is justified by absence of possible support, not just absence
of a proof so far. Using the latter would wrongly accept the odd loop. -/
theorem liar_needs_support :
    p ∈ liar.step ∅ ∅ ∧ p ∉ liar.supportedStep ∅ ∧ p ∈ liar.wellFoundedModel.upper := by
  have wrong : p ∈ liar.step ∅ ∅ := by
    exact ⟨⟨p, [], [p]⟩, by simp [liar], rfl, by simp [Rule.Holds]⟩
  have safe : liar.supportedStep ∅ ⊆ liar.supportedStep.lfp :=
    OrderHom.map_le_lfp _ (Set.empty_subset _)
  rw [supportedStep_lfp, liar_wellFounded] at safe
  refine ⟨wrong, fun h => ?_, ?_⟩
  · simpa using safe h
  · simp [liar_wellFounded]

/-- A settled fact that enables an open choice is propagated
into the bodies. A rule requiring that fact to be false disappears. -/
def guardedChoice : Program Atom :=
  [⟨r, [], []⟩, ⟨p, [r], [q]⟩, ⟨q, [], [p]⟩, ⟨q, [], [r]⟩]

set_option maxRecDepth 4000 in
theorem guardedChoice_bounds :
    guardedChoice.wellFoundedModel = mk ↑({r} : Finset Atom) ↑({p, q, r} : Finset Atom) :=
  wellFoundedModel_of (by decide) (by decide)

theorem guardedChoice_undecided : guardedChoice.undecided = choice := by
  classical
  rw [undecided, guardedChoice_bounds]
  simp [guardedChoice, choice, Program.residual, Rule.Holds]

theorem guardedChoice_stable_iff (M : Set Atom) :
    guardedChoice.Stable M ↔ M = {r, p} ∨ M = {r, q} := by
  rw [stable_iff_undecided, guardedChoice_undecided, guardedChoice_bounds]
  simp only [choice_stable_iff, lower_mk, Finset.coe_singleton, or_and_right,
    exists_or, exists_eq_left, Set.singleton_union]

/-- The gap is a program. An odd negative loop has no stable completion
even though the atom is still possible. -/
theorem liar_residual_unsatisfiable (M : Set Atom) : ¬ liar.undecided.Stable M := by
  intro stable
  exact liar_no_stable _ ((liar.stable_iff_undecided _).mpr ⟨M, stable, rfl⟩)

open AnswerFamilies

/-- A key with two possible members. A single answer rules out
absence, even though its sibling has no source. -/
theorem one_witness :
    let P : Program Atom := [⟨p, [], []⟩, ⟨r, [], [q]⟩]
    let Q := shared [(q, q), (q, p)] id P
    Sum.inr q ∈ Q.wellFoundedModel.lower ∧ Sum.inl r ∉ Q.wellFoundedModel.upper := by
  intro P Q
  have h : (expanded [(q, q), (q, p)] id P).wellFoundedModel =
      exact ↑({p} : Finset Atom) := wellFoundedModel_of (by decide +revert) (by decide +revert)
  simp [Q, wellFounded_shared, h, exact]

/-- Omitting one possible member turns an open negative loop into a
spurious proof. The two questions then give different answers. -/
theorem missing_member_changes_answer :
    let whole := shared [(p, p), (q, q)] id choice
    let partialView := shared [(p, p)] id choice
    Sum.inl p ∉ whole.wellFoundedModel.lower ∧
    Sum.inl p ∈ whole.wellFoundedModel.upper ∧
    Sum.inl p ∈ partialView.wellFoundedModel.lower := by
  intro whole partialView
  have all : expanded [(p, p), (q, q)] id choice = choice := by decide
  have few : (expanded [(p, p)] id choice).wellFoundedModel =
      exact ↑({p} : Finset Atom) := wellFoundedModel_of (by decide) (by decide)
  simp [whole, partialView, wellFounded_shared, all, few, choice_wellFounded, exact]

/-- Testing only the first candidate cannot certify absence on an
otherwise unknown set. One positive membership fact is sufficient. -/
theorem inspection_controls :
    let seen := ({p} : Set Atom)
    let group := ({p, q} : Set Atom)
    let any := fun S : Set Atom => ∃ a ∈ S, a ∈ group
    (observed {p} seen).Determines any ∧
    ¬(observed ∅ seen).Determines any ∧
    (observed ∅ group).Determines any := by
  intro seen group any
  dsimp only [any]
  rw [observed_determines_presence_iff, observed_determines_presence_iff,
    observed_determines_presence_iff]
  simp [seen, group]

/-- A negative premise matters to closure just as much as a positive
one. Dropping the definition of q makes a failing rule appear true. -/
theorem missing_negative_dependency :
    let P : Program Atom := [⟨p, [], [q]⟩, ⟨q, [], []⟩]
    ¬P.Splitting {p} ∧ p ∉ P.wellFoundedModel.upper ∧
      p ∈ (P.component {p}).wellFoundedModel.lower := by
  intro P
  have full : P.wellFoundedModel = exact ↑({q} : Finset Atom) :=
    wellFoundedModel_of (by decide +revert) (by decide +revert)
  have part : P.component {p} = onlyP := by simp [component, P, onlyP]
  have sub : onlyP.wellFoundedModel = exact ↑({p} : Finset Atom) :=
    wellFoundedModel_of (by decide) (by decide)
  rw [full, part, sub]
  simp [Splitting, P, exact]

/-- The two open keys of a choice have the same well-founded bounds
as two odd loops. Only the choice has a stable model. Replacing open
keys by independent unknowns is justified for bound observations only. -/
theorem equal_bounds_distinct_models :
    let odd : Program Atom := [⟨p, [], [p]⟩, ⟨q, [], [q]⟩]
    choice.wellFoundedModel = odd.wellFoundedModel ∧
      (∃ S, choice.Stable S) ∧ ¬∃ S, odd.Stable S := by
  intro odd
  have h : odd.wellFoundedModel = mk ↑(∅ : Finset Atom) ↑({p, q} : Finset Atom) :=
    wellFoundedModel_of (by decide +revert) (by decide +revert)
  refine ⟨choice_wellFounded.trans h.symm, ⟨{p}, (choice_stable_iff _).mpr (.inl rfl)⟩, ?_⟩
  have empty : odd.stableModels = ∅ := by
    dsimp only [odd]
    decide
  exact fun ⟨M, model⟩ => no_stable_of_stableModels_eq_empty empty M model

/-- The group is present even though either value can win. Reversing
the preference makes the winner known without resolving the group. -/
theorem presence_without_winner :
    let bounds := mk ({4} : Set ℕ) {2,4}
    bounds.Determines (fun X => ∃ a ∈ X, True) ∧
      (∃ X, bounds ≤ exact X ∧ IsLeast X 2) ∧
      (∃ X, bounds ≤ exact X ∧ IsLeast X 4) ∧
      (¬∃ a, ∀ X, bounds ≤ exact X → IsLeast X a) ∧
      (∀ X, bounds ≤ exact X → IsGreatest X 4) := by
  intro bounds
  have valid : bounds.Consistent := by simp [Consistent, bounds]
  rw [determines_presence_iff valid, AnswerFamilies.possible_least_iff valid,
    AnswerFamilies.possible_least_iff valid]
  refine ⟨Or.inl ⟨4, by simp [bounds], trivial⟩, ?_, ?_, ?_, ?_⟩
  · simp [bounds, lowerBounds]
  · simp [bounds, lowerBounds]
  · rintro ⟨a, always⟩
    obtain ⟨ha, least⟩ := (AnswerFamilies.certain_least_iff valid a).mp always
    have h : a = 4 := ha
    have : a ≤ 2 := least (by simp [bounds])
    omega
  · intro X h
    obtain ⟨lo, hi⟩ := le_exact_iff.mp h
    refine ⟨lo (by simp [bounds]), fun y hy => ?_⟩
    have : y = 2 ∨ y = 4 := hi hy
    omega

end Mettapedia.Logic.ASP.WellFoundedControls
