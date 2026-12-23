module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorViews

/-!
# Comparing dependent constructor views

A view identifies the declared operation, both dependent telescopes
and the actual permutation used to interpret the earlier fields.
This comparison is used both across stages and between occurrences
in the same open operation body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments

def decEqProfile (p q : DependentSignatures.Profile Tower.Head) : Decidable (p = q) := by
  rcases p with ⟨a1, g1, r1⟩
  rcases q with ⟨a2, g2, r2⟩
  by_cases ha : a1 = a2
  · subst ha
    by_cases hg : g1 = g2
    · subst hg
      by_cases hr : r1 = r2
      · subst hr; exact isTrue rfl
      · exact isFalse (by intro h; cases h; exact hr rfl)
    · exact isFalse (by intro h; cases h; exact hg rfl)
  · exact isFalse (by intro h; cases h; exact ha rfl)

def decEqPerm {p q : DependentSignatures.Profile Tower.Head}
    (f g : DependentSignatures.TelescopePermutation p q) : Decidable (f = g) := by
  rcases f with ⟨s1, _⟩
  rcases g with ⟨s2, _⟩
  by_cases hs : s1 = s2
  · subst hs; exact isTrue rfl
  · exact isFalse (by intro h; cases h; exact hs rfl)

def decEqInterp (x y : DependentJudgments.ConstructorNames.Interpretation) : Decidable (x = y) := by
  rcases x with ⟨s1, n1, b1, a1, c1⟩
  rcases y with ⟨s2, n2, b2, a2, c2⟩
  by_cases hs : s1 = s2
  · subst hs
    by_cases hn : n1 = n2
    · subst hn
      cases decEqProfile b1 b2 with
      | isFalse hb => exact isFalse (by intro h; cases h; exact hb rfl)
      | isTrue hb =>
        subst hb
        cases decEqProfile a1 a2 with
        | isFalse ha => exact isFalse (by intro h; cases h; exact ha rfl)
        | isTrue ha =>
          subst ha
          cases decEqPerm c1 c2 with
          | isFalse hc => exact isFalse (by intro h; cases h; exact hc rfl)
          | isTrue hc => subst hc; exact isTrue rfl
    · exact isFalse (by intro h; cases h; exact hn rfl)
  · exact isFalse (by intro h; cases h; exact hs rfl)

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport
