module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateLocality

/-!
# Normal forms in the candidate system

For a decreasing rule set every term has a normal form (`exists_normal`: a least reduct). The candidate
system is left-reduced and decreasing, hence confluent, so normal forms are unique and two terms are
equal in the candidate model iff their normal forms agree (`joins_iff_normal`). A term whose arguments
are in normal form can only be rewritten at its root (`rw_root_of_args`), and the normal form of a term
is that of the term with normalized arguments (`normal_args`). Below a term `s`, the candidate
system and its rules with left sides below `s` have the same normal forms (`normal_below_iff`).

These are the facts that let the candidate model be computed from below, one term at a time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP
open _root_.Relation (ReflTransGen Join)

variable {sig : LPSignature}

/-! ## Normal forms -/

/-- `n` is a normal form of `t`. -/
def IsNormal (R : GroundTerm sig → GroundTerm sig → Prop) (t n : GroundTerm sig) : Prop :=
  ReflTransGen (Rw R) t n ∧ ∀ v, ¬ Rw R n v

variable {R : GroundTerm sig → GroundTerm sig → Prop}

theorem exists_normal [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
    [WellFoundedLT (GroundTerm sig)] (decreasing : ∀ l r, R l r → r < l)
    (t : GroundTerm sig) : ∃ n, IsNormal R t n := by
  obtain ⟨n, hn, minimal⟩ := wellFounded_lt.has_min {n | ReflTransGen (Rw R) t n} ⟨t, .refl⟩
  exact ⟨n, hn, fun v step => minimal v (hn.tail step) (step.lt decreasing)⟩

theorem normal_unique (conf : Mettapedia.Logic.Relation.Confluent (Rw R)) {t n n' : GroundTerm sig}
    (h : IsNormal R t n) (h' : IsNormal R t n') : n = n' := by
  obtain ⟨w, left, right⟩ := conf t n n' h.1 h'.1
  have e1 : n = w := by
    cases left.cases_head with
    | inl e => exact e
    | inr step => obtain ⟨v, s, -⟩ := step; exact absurd s (h.2 v)
  have e2 : n' = w := by
    cases right.cases_head with
    | inl e => exact e
    | inr step => obtain ⟨v, s, -⟩ := step; exact absurd s (h'.2 v)
  rw [e1, e2]

theorem joins_iff_normal (conf : Mettapedia.Logic.Relation.Confluent (Rw R)) {u v nu nv : GroundTerm sig}
    (hu : IsNormal R u nu) (hv : IsNormal R v nv) : Joins R u v ↔ nu = nv := by
  constructor
  · rintro ⟨w, left, right⟩
    obtain ⟨nw1, -⟩ := (⟨nu, hu⟩ : ∃ n, IsNormal R u n)
    -- `w` reduces to the normal forms of both
    have hw1 : IsNormal R w nu := by
      obtain ⟨x, a, b⟩ := conf u nu w hu.1 left
      have : nu = x := by
        cases a.cases_head with
        | inl e => exact e
        | inr step => obtain ⟨y, s, -⟩ := step; exact absurd s (hu.2 y)
      subst this
      exact ⟨b, hu.2⟩
    have hw2 : IsNormal R w nv := by
      obtain ⟨x, a, b⟩ := conf v nv w hv.1 right
      have : nv = x := by
        cases a.cases_head with
        | inl e => exact e
        | inr step => obtain ⟨y, s, -⟩ := step; exact absurd s (hv.2 y)
      subst this
      exact ⟨b, hv.2⟩
    exact normal_unique conf hw1 hw2
  · rintro rfl
    exact ⟨nu, hu.1, hv.1⟩

/-! ## Steps inside arguments -/

theorem rw_arg {f : sig.functionSymbols} {args : Fin (sig.functionArity f) → GroundTerm sig}
    {i : Fin (sig.functionArity f)} {a : GroundTerm sig} (step : Rw R (args i) a) :
    Rw R (.app f args) (.app f (Function.update args i a)) := by
  obtain ⟨c, l, r, rule, e1, e2⟩ := step
  refine ⟨.app f args i c, l, r, rule, ?_, ?_⟩
  · show GroundTerm.app f args = GroundTerm.app f (Function.update args i (c.fill l))
    rw [← e1, Function.update_eq_self]
  · show GroundTerm.app f (Function.update args i a) = GroundTerm.app f (Function.update args i (c.fill r))
    rw [← e2]

theorem steps_arg {f : sig.functionSymbols} {args : Fin (sig.functionArity f) → GroundTerm sig}
    (i : Fin (sig.functionArity f)) {a : GroundTerm sig} (steps : ReflTransGen (Rw R) (args i) a) :
    ReflTransGen (Rw R) (.app f args) (.app f (Function.update args i a)) := by
  induction steps with
  | refl => rw [Function.update_eq_self]
  | tail _ step ih =>
      refine ih.tail ?_
      have := rw_arg (R := R) (args := Function.update args i _) (i := i) (by rw [Function.update_self]; exact step)
      rwa [Function.update_idem] at this

/-- Reducing all arguments. -/
theorem steps_args {f : sig.functionSymbols} {args g : Fin (sig.functionArity f) → GroundTerm sig}
    (steps : ∀ i, ReflTransGen (Rw R) (args i) (g i)) :
    ReflTransGen (Rw R) (.app f args) (.app f g) := by
  -- replace the arguments one index at a time
  have key : ∀ k : ℕ, ReflTransGen (Rw R) (.app f args)
      (.app f fun i => if i.val < k then g i else args i) := by
    intro k
    induction k with
    | zero => simp only [Nat.not_lt_zero, ite_false]; exact .refl
    | succ k ih =>
      by_cases hk : k < sig.functionArity f
      · refine ih.trans ?_
        have e : (fun i : Fin (sig.functionArity f) => if i.val < k + 1 then g i else args i) =
            Function.update (fun i => if i.val < k then g i else args i) ⟨k, hk⟩ (g ⟨k, hk⟩) := by
          funext i
          by_cases hi : i = ⟨k, hk⟩
          · subst hi; simp
          · rw [Function.update_of_ne hi]
            have : i.val ≠ k := fun e => hi (Fin.ext e)
            by_cases lt : i.val < k
            · simp [lt, Nat.lt_succ_of_lt lt]
            · have : ¬ i.val < k + 1 := by omega
              simp [lt, this]
        rw [e]
        have := steps_arg (R := R) (args := fun i => if i.val < k then g i else args i) ⟨k, hk⟩
          (a := g ⟨k, hk⟩) (by simpa using steps ⟨k, hk⟩)
        exact this
      · have e : (fun i : Fin (sig.functionArity f) => if i.val < k + 1 then g i else args i) =
            fun i => if i.val < k then g i else args i := by
          funext i
          have : i.val < k := lt_of_lt_of_le i.isLt (not_lt.mp hk)
          simp [this, Nat.lt_succ_of_lt this]
        rw [e]; exact ih
  have := key (sig.functionArity f)
  simpa [Fin.isLt] using this

/-- **A term with normal arguments is rewritten only at its root.** -/
theorem rw_root_of_args {f : sig.functionSymbols} {args : Fin (sig.functionArity f) → GroundTerm sig}
    (normal : ∀ i v, ¬ Rw R (args i) v) {v : GroundTerm sig} (step : Rw R (.app f args) v) :
    R (.app f args) v := by
  obtain ⟨c, l, r, rule, e1, e2⟩ := step
  cases c with
  | hole => simp only [Ctx.fill_hole] at e1 e2; subst e1; subst e2; exact rule
  | app f' args' i inner =>
      simp only [Ctx.fill] at e1
      obtain ⟨rfl, h⟩ := GroundTerm.app.inj e1
      have h := eq_of_heq h
      have hi : args i = inner.fill l := by rw [h, Function.update_self]
      exact absurd ⟨inner, l, r, rule, hi, rfl⟩ (normal i _)

theorem rw_const_root {c : sig.constants} {v : GroundTerm sig} (step : Rw R (.const c) v) :
    R (.const c) v := by
  obtain ⟨ctx, l, r, rule, e1, e2⟩ := step
  cases ctx with
  | hole => simp only [Ctx.fill_hole] at e1 e2; subst e1; subst e2; exact rule
  | app f' args' i inner => simp [Ctx.fill] at e1

/-- **The normal form of a term is that of the term with normalized arguments.** -/
theorem normal_args {f : sig.functionSymbols} {args g : Fin (sig.functionArity f) → GroundTerm sig}
    (hargs : ∀ i, IsNormal R (args i) (g i)) {n : GroundTerm sig} (h : IsNormal R (.app f g) n) :
    IsNormal R (.app f args) n :=
  ⟨(steps_args fun i => (hargs i).1).trans h.1, h.2⟩

/-! ## The candidate system below a term -/

variable [LinearOrder (GroundTerm sig)] [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)]
  {N : Set (Clause (GroundTerm sig))}

omit [GroundSimplification sig] in
theorem candidateBelow_decreasing (s : GroundTerm sig) :
    ∀ l r, candidateBelow N s l r → r < l := fun _ _ rule => candidate_decreasing rule.1

theorem candidateBelow_leftReduced (s : GroundTerm sig) : LeftReduced (candidateBelow N s) where
  unique l r r' h h' := candidate_leftReduced.unique l r r' h.1 h'.1
  inner l r l' r' c h h' := candidate_leftReduced.inner l r l' r' c h.1 h'.1

theorem candidate_confluent : Mettapedia.Logic.Relation.Confluent (Rw (candidate N)) :=
  confluent candidate_leftReduced fun _ _ rule => candidate_decreasing rule

theorem candidateBelow_confluent (s : GroundTerm sig) :
    Mettapedia.Logic.Relation.Confluent (Rw (candidateBelow N s)) :=
  confluent (candidateBelow_leftReduced s) (candidateBelow_decreasing s)

/-- Below `s`, the candidate system and its rules below `s` have the same normal forms. -/
theorem normal_below_iff {s u n : GroundTerm sig} (hu : u < s) :
    IsNormal (candidateBelow N s) u n ↔ IsNormal (candidate N) u n := by
  have high : ∀ l r, candidate N l r → ¬ candidateBelow N s l r → u < l := by
    intro l r rule out
    by_contra small
    exact out ⟨rule, (not_lt.mp small).trans_lt hu⟩
  constructor
  · rintro ⟨steps, irr⟩
    have up : ReflTransGen (Rw (candidate N)) u n := by
      clear irr
      induction steps with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨c, l, r, rule, rfl, rfl⟩ := step
        exact ih.tail ⟨c, l, r, rule.1, rfl, rfl⟩
    refine ⟨up, fun v step => ?_⟩
    have hn : n ≤ u := steps_le (fun _ _ rule => candidate_decreasing rule) up
    obtain ⟨c, l, r, rule, e1, e2⟩ := step
    have hl : l < s := ((c.le_fill l).trans (e1 ▸ hn)).trans_lt hu
    exact irr v ⟨c, l, r, ⟨rule, hl⟩, e1, e2⟩
  · rintro ⟨steps, irr⟩
    obtain ⟨down, -⟩ := steps_restrict (fun _ _ rule => candidate_decreasing rule) high steps le_rfl
    exact ⟨down, fun v ⟨c, l, r, rule, e1, e2⟩ => irr v ⟨c, l, r, rule.1, e1, e2⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.joins_iff_normal
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.normal_below_iff
