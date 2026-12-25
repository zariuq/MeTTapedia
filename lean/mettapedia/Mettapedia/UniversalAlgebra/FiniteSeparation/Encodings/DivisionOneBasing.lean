module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.SingleLawObstructions

/-!
# One-basing with division excludes absorbing elements

The classical way to replace a finite basis by a single equation (Tarski's Theorem 5 and its
corollaries, Higman–Neumann 1952 for groups, as surveyed by McNulty) requires the theory to
contain Tarski's equation in a right division `÷`:

    (ε)   y ≈ ((z ÷ z) ÷ (x ÷ y)) ÷ ((w ÷ w) ÷ x).

**Theorem** (`eps_absorbing_trivial`). Let `÷` be any term operation of a magma in which the first
argument occurs. If `÷` satisfies (ε) and the magma has an absorbing element (`⊥ ⋆ y = y ⋆ ⊥ = ⊥`),
the magma has one element.

Every finite model built in `Encodings` has an absorbing or overflow element, and
`guard_sink_trivial` shows that sinks are forced for the guarded constant-free encoding. So a
one-law reduction of this kind cannot be obtained by Tarski-style one-basing: its finite separators
would have to be groups (in division), which leads to a question about groups: is
there a finitely based variety of groups whose finite members have an undecidable equational theory?
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.DivisionOneBasing

open Magma

/-- Tarski's equation for a binary operation `d`. -/
def TarskiEps {M : Type} (d : M → M → M) : Prop :=
  ∀ x y z w : M, y = d (d (d z z) (d x y)) (d (d w w) x)

/-- (ε) with a left zero of `d` forces a one-element carrier. -/
theorem eps_leftZero_trivial {M : Type} (d : M → M → M) (h : TarskiEps d) (u : M)
    (hu : ∀ y, d u y = u) : ∀ y y' : M, y = y' := by
  intro y y'
  have h1 := h u y u u
  have h2 := h u y' u u
  rw [hu y] at h1
  rw [hu y'] at h2
  rw [h1, h2]

/-- In a magma with an absorbing element, a term in which variable 0 occurs takes the value `⊥`
whenever variable 0 does. -/
theorem eval_absorbing {M : Type} (op : M → M → M) (bot : M)
    (hl : ∀ y, op bot y = bot) (hr : ∀ y, op y bot = bot) (γ : ℕ → M) (h0 : γ 0 = bot) :
    ∀ t : MagmaTerm, t.occurs 0 = true → t.eval op γ = bot
  | .var n, h => by
      have : n = 0 := by simpa [MagmaTerm.occurs] using h
      subst this
      exact h0
  | .ap a b, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
      simp only [MagmaTerm.eval]
      rcases h with h | h
      · rw [eval_absorbing op bot hl hr γ h0 a h, hl]
      · rw [eval_absorbing op bot hl hr γ h0 b h, hr]

/-- One-basing via (ε) excludes sinks. -/
theorem eps_absorbing_trivial {M : Type} (op : M → M → M) (bot : M)
    (hl : ∀ y, op bot y = bot) (hr : ∀ y, op y bot = bot) (t : MagmaTerm) (ht : t.occurs 0 = true)
    (heps : TarskiEps (fun x y => t.eval op (fun i => if i = 0 then x else y))) :
    ∀ y y' : M, y = y' := by
  apply eps_leftZero_trivial _ heps bot
  intro y
  exact eval_absorbing op bot hl hr _ (by simp) t ht

/-- A term in which variable `i` occurs takes the value `⊥` whenever variable `i` does. -/
theorem eval_absorbing_at {M : Type} (op : M → M → M) (bot : M)
    (hl : ∀ y, op bot y = bot) (hr : ∀ y, op y bot = bot) (i : ℕ) (γ : ℕ → M) (hi : γ i = bot) :
    ∀ t : MagmaTerm, t.occurs i = true → t.eval op γ = bot
  | .var n, h => by
      have : n = i := by simpa [MagmaTerm.occurs] using h
      subst this
      exact hi
  | .ap a b, h => by
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
      simp only [MagmaTerm.eval]
      rcases h with h | h
      · rw [eval_absorbing_at op bot hl hr i γ hi a h, hl]
      · rw [eval_absorbing_at op bot hl hr i γ hi b h, hr]

/-- Mal'cev terms exclude sinks. If a term `m(x, y, z)` (variables 0, 1, 2) satisfies
`m(x, x, z) = z` and `m(x, z, z) = x`, a magma with an absorbing element is trivial. Every known
one-basing theorem (Tarski's division equation gives groups; Padmanabhan–Quackenbush assume
congruence permutability) supplies such a term. -/
theorem malcev_absorbing_trivial {M : Type} (op : M → M → M) (bot : M)
    (hl : ∀ y, op bot y = bot) (hr : ∀ y, op y bot = bot) (m : MagmaTerm)
    (h1 : ∀ a c : M, m.eval op (fun i => if i = 0 then a else if i = 1 then a else c) = c)
    (h2 : ∀ a c : M, m.eval op (fun i => if i = 0 then a else if i = 1 then c else c) = a) :
    ∀ y y' : M, y = y' := by
  suffices key : ∀ y : M, y = bot by
    intro y y'
    rw [key y, key y']
  intro c
  by_cases h0 : m.occurs 0 = true
  · rw [← h1 bot c]
    exact eval_absorbing_at op bot hl hr 0 _ (by simp) m h0
  · by_cases h1' : m.occurs 1 = true
    · rw [← h1 bot c]
      exact eval_absorbing_at op bot hl hr 1 _ (by simp) m h1'
    · have hind : ∀ a b : M, m.eval op (fun i => if i = 0 then a else if i = 1 then b else b) =
          m.eval op (fun i => if i = 0 then b else if i = 1 then b else b) := by
        intro a b
        apply Encodings.SingleLawObstructions.eval_congr op m
        intro i hi
        have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
        have hi1 : i ≠ 1 := fun h => h1' (h ▸ hi)
        simp [hi0, hi1]
      have e1 := h2 c bot
      rw [hind c bot, h1 bot bot] at e1
      exact e1.symm

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.DivisionOneBasing
