module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.Languages.Megalodon.AuthoredConversion
public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Compilation.EvaluationComparison
public meta import Mettapedia.GSLT.Compilation.EvaluationComparison

/-!
# The theory of `MegalodonConversion.module`

`AuthoredConversion` is about every theory that is read as `Reads` requires. Here is the module's own (`authored`), over
any definitions: the language that computes, its strategies, the language that extends it, and the order of unfolding, as
the reader gives them. The kernel checks that this theory is read as required (`authored_reads`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.Languages.Megalodon.AuthoredConversion

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Control.LocalStrategy (Word)
open EvaluationComparison (Theory First)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

namespace Authored

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/MegalodonConversion.module" as Source
end

/-- What the reader gives, over some definitions. -/
def theory (atoms : List (ℕ × List Pattern)) : Except String Theory :=
  Theory.read Source.library Source.document "Computation" "Conversion" "WeakHead" fun relation =>
    if relation = "defined" then atoms else []

/-- The language that computes. -/
def computation : LanguageDef.Source := module_language_view% ((theory []).toOption.map fun S => S.program.presentation)

/-- Its strategies: the local words, and the values. -/
def strategies : List (String × List (String × Word) × Option EvaluationStructuralValues.Code) :=
  module_data_view% (((theory []).toOption.map fun S => S.program.catalogue.map fun d => (d.1, d.2.rows, d.2.values)).getD [])

/-- The language that extends it. -/
def extension : LanguageDef.Source := module_language_view% ((theory []).toOption.map fun S => S.extension)

/-- The order of unfolding. -/
def order : First := module_data_view% (((theory []).toOption.map fun S => S.first).getD .earlier)

-- the data are what the reader gives
#guard (theory []).toOption.any fun S =>
  S.program.presentation == computation && S.program.catalogue.map (fun d => (d.1, d.2.rows, d.2.values)) == strategies &&
    S.extension == extension && S.first == order

end Authored

/-- **The theory of the module**, over some definitions. -/
def authored (atoms : List (ℕ × List Pattern)) : Theory where
  program :=
    { presentation := Authored.computation
      catalogue := Authored.strategies.map fun d => (d.1, ⟨d.2.1, d.2.2⟩)
      source := ⟨by decide +kernel, by decide +kernel,
        .ordinary (show ∀ r ∈ Authored.computation.rewrites,
          (EvaluationPremiseMachine.requests? r).isSome = true by decide +kernel)⟩ }
  mode := "WeakHead"
  extension := Authored.extension
  atoms relation := if relation = "defined" then atoms else []
  first := Authored.order

/-- **The module is read as the theorems require.** -/
theorem authored_reads (atoms : List (ℕ × List Pattern)) : Reads (authored atoms) := by
  have reads : Reads (authored []) := by decide +kernel
  exact ⟨reads.1, reads.2, reads.3, reads.4, reads.5, reads.6, reads.7, reads.8⟩

theorem authored_atoms (atoms : List (ℕ × List Pattern)) : (authored atoms).atoms "defined" = atoms := rfl

#print axioms authored_reads

end Mettapedia.Languages.Megalodon.AuthoredConversion
