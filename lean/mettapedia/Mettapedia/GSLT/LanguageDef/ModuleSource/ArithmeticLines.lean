module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories

/-!
# Judgments that a machine answers by its own arithmetic

A strategy can name the constructors that write numbers, and the judgments about numbers that a machine may answer by
an operation of its own:

    Digits { (Zero); Even; Odd; (Off); (On); }
    Arithmetic { sum(a, b, _) by sum; gives((Digitwise i j k), a, b, _) by digitwise; }

By the first line the operation `sum` takes the numbers `a` and `b`, and it finds the number in the place of `_`. By the
second one `digitwise` takes the binary digits `i`, `j` and `k` and the numbers `a` and `b`. The operation takes the
variables of a line in the order in which they are written.

`#arithmetic_lines "F.module" T` reads the two blocks of a file. It defines `T.digits`, the names of the constructors,
and `T.lines`, the lines. A theorem about `T.lines` is then a theorem about the lines as they stand in the file. It
fails to compile when a line is added for which it does not hold.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ArithmeticLines

@[expose] public section

/-- **The constructors that write numbers**: zero, the two that put the binary digit 0 or 1 behind a number, and these
two digits. -/
structure DigitForms where
  zero : String
  even : String
  odd : String
  off : String
  on : String
  deriving DecidableEq

/-- An argument of a line. -/
inductive LineArgument
  /-- A variable. The operation takes its value. -/
  | taken
  /-- A constructor with so many variables. The operation takes the value of each. -/
  | form (constructor : String) (count : Nat)
  /-- `_`. The operation finds it. -/
  | found
  deriving DecidableEq

/-- **A line of the block `Arithmetic`**: the operation answers the judgment. -/
structure ArithmeticLine where
  judgment : String
  arguments : List LineArgument
  operation : String
  deriving DecidableEq

end

/-! ## Reading -/

open Lean Elab Command
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories

public meta section

open Control.AuthoredEvaluation.Named

/-- This projection requires the binary numeral convention. Other plans
remain readable as documents. -/
private def digitForms : List DigitForm → CommandElabM Term
  | [.term zero, .head even, .head odd, .term off, .term on] =>
    `(DigitForms.mk $(quote zero) $(quote even) $(quote odd) $(quote off) $(quote on))
  | _ => throwError "expected the constructors of numbers in the form (Zero); Even; Odd; (Off); (On);"

private def line (row : Calculation) : CommandElabM Term := do
  let fields := row.arguments.flatMap fun
    | .known n => [n]
    | .found => []
    | .pattern _ names => names
  unless fields.Nodup do throwError "a variable stands twice in the arithmetic line for {row.judgment}"
  let args ← row.arguments.toArray.mapM fun
    | .known _ => `(LineArgument.taken)
    | .found => `(LineArgument.found)
    | .pattern c names => `(LineArgument.form $(quote c) $(quote names.length))
  `(ArithmeticLine.mk $(quote row.judgment) [$args,*] $(quote row.operation))

/-- `#arithmetic_lines "F.module" T` defines `T.digits` and `T.lines`, the blocks `Digits` and `Arithmetic` of this
file. One of its strategies has them. -/
elab "#arithmetic_lines " file:str target:ident : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let parsed ← ParametricCommands.readSyntax (← IO.FS.readFile path) path.toString
  let `(moduleFile| $_:moduleImport* Module $_:ident {
      $_:moduleTheory* $strategies:moduleStrategy* $_:moduleEntry }) := parsed
    | throwErrorAt file "expected a module that ends with the theory it selects"
  let blocks ← strategies.filterMapM fun
    | `(moduleStrategy| Strategy $_ for $_ { $plan:questionPlan }) => do
      return (← liftMacroM (Commands.readQuestions plan)).numbers
    | _ => pure none
  let #[numbers] := blocks
    | throwErrorAt file "expected one strategy with the blocks Digits and Arithmetic, and found {blocks.size}"
  let forms ← digitForms numbers.digits
  let lines ← numbers.calculations.toArray.mapM line
  elabCommand (← `(def $(mkIdent (target.getId ++ `digits)) : DigitForms := $forms))
  elabCommand (← `(def $(mkIdent (target.getId ++ `lines)) : List ArithmeticLine := [$lines,*]))

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.ArithmeticLines
