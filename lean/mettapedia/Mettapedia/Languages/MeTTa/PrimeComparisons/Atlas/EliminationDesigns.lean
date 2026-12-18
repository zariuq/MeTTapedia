module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeEliminatorSpines

/-!
# Comparison: three design requirements on dependent elimination are a feature interaction

A language design for dependent identity elimination fixes a conversion and an interface:

* the conversion is **intensional** (β(ι) only, the native conversion) or **extensional** (with η);
* the eliminator's interface keeps only the applied **family** `P y p`, or **retains** the submitted
  motive `P`.

Three requirements are natural: a family-only interface, an intensional conversion, and exact
elimination. Each two of them hold together on some design (`pairwise_satisfiable`), and the three
never do (`not_jointly_satisfiable`): a feature interaction, like the pairwise-but-not-joint
independence of `GSLT.Core.IndependenceOfAxes`. The four designs are decided by
`NativeEliminatorSpines`:

| conversion | family-only interface | retained motive |
|---|---|---|
| intensional | not exact (`family_not_supportsExact`) | exact (`agree_supportsExact`) |
| extensional | exact (`family_supportsExact_eta`) | exact (`agreeEta_supportsExact`) |

The interaction concerns exactness for every submission. On the η-long fragment, where motives are
submitted as functions `λ y p. b` (as an elaborator that η-expands motives produces), the
intensional family-only design is exact, so all three requirements hold there
(`etaLong_jointly_satisfiable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.EliminationDesigns

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeEliminatorSpines
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeRelatorConversionCompletion (AuthoredConv)

/-- The conversion of a design. -/
inductive Conversion where
  | intensional
  | extensional
  deriving DecidableEq

/-- The interface of the identity eliminator. -/
inductive Interface where
  | family
  | retained
  deriving DecidableEq

/-- A design point. -/
structure Design where
  conversion : Conversion
  interface : Interface

/-- With η, retaining the submission also supports exact elimination. -/
theorem agreeEta_supportsExact (s t : Submission 4) (agree : s.AgreeEta t) : BetaEta s.exact t.exact := by
  obtain ⟨ha, hx, hp, hd⟩ := agree
  exact .app (.app (.app (.app (.app (.app (.refl _) ha) hx) hp) hd) (.refl _)) (.refl _)

/-- **Exact elimination at a design**, in the conversion of that design. -/
def Exact : Design → Prop
  | ⟨.intensional, .family⟩ => SupportsExact (FamilyAgree (n := 4))
  | ⟨.intensional, .retained⟩ => SupportsExact (Submission.Agree (n := 4))
  | ⟨.extensional, .family⟩ => ∀ s t : Submission 4, FamilyAgreeEta s t → BetaEta s.exact t.exact
  | ⟨.extensional, .retained⟩ => ∀ s t : Submission 4, s.AgreeEta t → BetaEta s.exact t.exact

/-- The three requirements. -/
inductive Requirement where
  | familyOnly
  | intensional
  | exact

/-- What each requirement asks of a design. -/
def Holds : Requirement → Design → Prop
  | .familyOnly, d => d.interface = .family
  | .intensional, d => d.conversion = .intensional
  | .exact, d => Exact d

/-- **Every two requirements hold together on some design.** -/
theorem pairwise_satisfiable :
    (∃ d, Holds .familyOnly d ∧ Holds .intensional d) ∧
      (∃ d, Holds .familyOnly d ∧ Holds .exact d) ∧
      (∃ d, Holds .intensional d ∧ Holds .exact d) :=
  ⟨⟨⟨.intensional, .family⟩, rfl, rfl⟩,
    ⟨⟨.extensional, .family⟩, rfl, family_supportsExact_eta⟩,
    ⟨⟨.intensional, .retained⟩, rfl, agree_supportsExact⟩⟩

/-- **The three never hold together.** -/
theorem not_jointly_satisfiable :
    ¬ ∃ d, Holds .familyOnly d ∧ Holds .intensional d ∧ Holds .exact d := by
  rintro ⟨⟨conversion, interface⟩, family, intensional, exact⟩
  simp only [Holds] at family intensional
  subst family intensional
  exact family_not_supportsExact exact

/-- **Every design that keeps exact elimination gives up one of the other two**: it is extensional or
it retains the motive. -/
theorem exact_forces_choice (d : Design) (exact : Holds .exact d) :
    d.conversion = .extensional ∨ d.interface = .retained := by
  rcases d with ⟨conversion, interface⟩
  cases conversion with
  | extensional => exact .inl rfl
  | intensional =>
      cases interface with
      | retained => exact .inr rfl
      | family => exact (family_not_supportsExact exact).elim

/-- **On the η-long fragment the three requirements hold together**: the intensional family-only
design is exact for η-long submissions. -/
theorem etaLong_jointly_satisfiable :
    Holds .familyOnly ⟨.intensional, .family⟩ ∧ Holds .intensional ⟨.intensional, .family⟩ ∧
      ∀ s t : Submission 4, s.EtaLong → t.EtaLong → FamilyAgree s t → AuthoredConv s.exact t.exact :=
  ⟨rfl, rfl, fun _ _ => etaLong_family_supportsExact⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.EliminationDesigns
