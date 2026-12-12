module

public import Mettapedia.GSLT.Compilation.EvaluationComparisonStrategy
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.Compilation.EvaluationComparison
public meta import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWords

/-!
# Controls: the comparison derived from an authored theory of pairs

`PairsConversion.module` states two projections, surjective pairing, and the unfolding of defined names. The comparison
derived from it reads a term as a pair by the equation, and unfolds a name when the two sides differ.

The comparison evaluates exactly as a strategy does when the strategy visits fields plainly (`Theory.Plain`) and at most
one rewrite fires at a root (`Theory.Single`). Two other authored theories show a strategy and a rewrite table that do
not.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationComparison.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax

section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/PairsConversion.module" as Pairs
#module_tree "../../../../../metta/gslt/examples/evaluation/LocalEvaluationWords.module" as Words
#module_tree "../../../../../metta/gslt/examples/evaluation/RecursiveValues.module" as Values
end

private def named (x : String) : Pattern := .apply "Named" [.fvar x]
private def pair (a b : Pattern) : Pattern := .apply "Pair" [a, b]
private def fst (a : Pattern) : Pattern := .apply "Fst" [a]
private def snd (a : Pattern) : Pattern := .apply "Snd" [a]
private def x := named "x"
private def y := named "y"

/-- `d = (x, x)` and `e = fst d`. -/
private def definitions : List (ℕ × List Pattern) := [(0, [.fvar "d", pair x x]), (1, [.fvar "e", fst (named "d")])]

private def theory : Except String Theory :=
  Theory.read Pairs.library Pairs.document "Computation" "Conversion" "WeakHead" fun relation =>
    if relation = "defined" then definitions else []

private def answer (a b : Pattern) : Option Bool := theory.toOption.bind fun S => S.language.answer 1000 a b

-- only terms can compute: the name of a constant belongs to its constructor
#guard theory.toOption.map (fun S => [S.fields "Pair", S.fields "Fst", S.fields "Named"]) =
  some [[.term, .term], [.term], [.fixed]]

-- the projections
#guard answer (fst (pair x y)) x = some true
#guard answer (fst (pair x y)) y = some false

-- surjective pairing, and what it does not say
#guard answer (pair (fst x) (snd x)) x = some true
#guard answer (pair (snd x) (fst x)) x = some false

-- the definitions
#guard answer (named "d") (pair x x) = some true
#guard answer (named "e") x = some true
#guard answer (named "e") y = some false
#guard answer (fst (named "d")) (snd (named "d")) = some true

-- of two defined names, the module says that the one declared earlier unfolds first
#guard theory.toOption.map (·.first) = some .earlier
#guard theory.toOption.map (fun S => S.language.next (.ends (.stuck (named "d") []) (.stuck (named "e") []))) =
  some (.goto (.back (pair x x) [] (.stuck (named "e") [])))

-- the author has to say it, with one of the two words
#guard (First.read [] "Conversion" ["Unfold"]).toOption = none
#guard (First.read Pairs.document.strategies "Conversion" ["Unfold", "Other"]).toOption = none
#guard (First.word [("Unfold", [.field "twice" none])] "Unfold").toOption = none
#guard answer (fst x) (snd x) = some false

/-! ## Where the evaluation is the strategy's -/

/-- The visits of a strategy at a constructor are plain. -/
private def plainAt (mode theory c : String) : Option Bool :=
  (EvaluationLocalWords.compileLocal Words.library Words.document mode (some theory)).toOption.map fun p =>
    (p.interface.word mode (.apply c [])).all fun
      | .root | .field _ none => true
      | _ => false

-- by value, an application visits its fields plainly; normal order visits its function by another strategy first, and
-- the hybrid applicative order asks what the function is
#guard plainAt "ByValue" "calculus.Lambda" "App" = some true
#guard plainAt "Normal" "calculus.Lambda" "App" = some false
#guard plainAt "HybridApplicative" "calculus.Lambda" "App" = some false

-- one rewrite fires at a projection, and two at `Flip`
#guard theory.toOption.map (fun S => (S.program.interface.roots (fst (pair x y))).length) = some 1
#guard (EvaluationLocalWords.compileLocal Values.library Values.document "RightFirst" (some "Data")).toOption.map (fun p =>
  (p.interface.roots (.apply "Flip" [])).length) = some 2

end Mettapedia.GSLT.Compilation.EvaluationComparison.Controls
