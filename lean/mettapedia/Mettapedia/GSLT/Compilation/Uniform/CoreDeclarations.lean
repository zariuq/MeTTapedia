import Mettapedia.OSLF.MeTTaIL.ReferenceStep
import Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution

/-!
# Equations carrying the declarations of their core rows

The core of a presentation reads a binding declaration for every row from its binder names
(`CoreReduction.coreAt`). Its **canonical form** (`canonicalDeclaration`) is none when the declaration is the capture
convention, each occurrence of a metavariable on either side receiving the capture spine of its declared dependencies
at its depth (`isCaptureConvention`), and the declaration itself otherwise: a row without a declaration is read by
the capture convention, so the two say the same. A presentation whose equations
carry the canonical declarations of their core rows (`withCoreDeclarations`) keeps its grammar, its rules and the sides
of its equations; once each equation carries the canonical declaration of its core row, it is that presentation
(`withCoreDeclarations_self`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CoreDeclarations

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (arguments? dependencies?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)

/-- **A declaration that is the capture convention of an equation**: each occurrence of a metavariable on either side
receives the capture spine of its declared dependencies at its depth. -/
def isCaptureConvention (row : Equation) (spec : RuleBindingSpec) : Bool :=
  let capture := fun name => ((dependencies? spec name).getD []).length
  (spineOccurrences capture .left [] 0 row.left ++ spineOccurrences capture .right [] 0 row.right).all fun entry =>
    arguments? (orientedRule row .forward) spec entry.occurrence.name entry.occurrence.site entry.occurrence.path ==
      some entry.occurrence.arguments

/-- **The canonical form of an equation's declaration**: none when it is the capture convention, the declaration
otherwise. -/
def canonicalDeclaration (row : Equation) : Option RuleBindingSpec :=
  match row.bindings with
  | some spec => if isCaptureConvention row spec then none else some spec
  | none => none

/-- An equation carrying the canonical declaration of a core row, its sides kept. -/
def carryDeclaration (equation row : Equation) : Equation :=
  { equation with bindings := canonicalDeclaration row }

/-- **A presentation whose equations carry the declarations of their core rows**, in canonical form: each equation
keeps its sides and takes the canonical declaration of the core row at its place. -/
def withCoreDeclarations (language core : LanguageDef) : LanguageDef :=
  { language with «equations» := List.zipWith carryDeclaration language.equations core.equations }

theorem withCoreDeclarations_terms (language core : LanguageDef) :
    (withCoreDeclarations language core).terms = language.terms := rfl

theorem withCoreDeclarations_rewrites (language core : LanguageDef) :
    (withCoreDeclarations language core).rewrites = language.rewrites := rfl

/-- **Once each equation carries the canonical declaration of its core row, the presentation is its own.** -/
theorem withCoreDeclarations_self {language core : LanguageDef}
    (lengths : language.equations.length = core.equations.length)
    (carried : ∀ (index : ℕ) (here : index < language.equations.length) (there : index < core.equations.length),
      language.equations[index].bindings = canonicalDeclaration core.equations[index]) :
    withCoreDeclarations language core = language := by
  have equations : List.zipWith carryDeclaration language.equations core.equations = language.equations := by
    apply List.ext_getElem
    · simp [lengths]
    · intro index inZip inLanguage
      simp only [List.getElem_zipWith, carryDeclaration]
      rw [← carried index inLanguage (by rw [← lengths]; exact inLanguage)]
  unfold withCoreDeclarations
  rw [equations]

end Mettapedia.GSLT.Compilation.Uniform.CoreDeclarations
