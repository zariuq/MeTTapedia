module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public meta import Lean

/-!
# Reading a strategy for judgment search

A plan names the inputs of a question, optional arithmetic operations and
ordered search instructions. A word here names a search instruction or an
allowance. Field visits, guards and submodes belong to evaluation instead.
The same plan supplies the module command and the arithmetic projection.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

open Lean Control.AuthoredEvaluation.Named

public meta section

declare_syntax_cat askedArgument
declare_syntax_cat askedRow
declare_syntax_cat digitForm
declare_syntax_cat computedArgument
declare_syntax_cat computedRow
declare_syntax_cat questionItem
declare_syntax_cat questionRow
declare_syntax_cat questionPlan (behavior := both)

scoped syntax ident : askedArgument
scoped syntax "_" : askedArgument
scoped syntax ident ";" : askedRow
scoped syntax ident "(" sepBy1(askedArgument, ",") ")" ";" : askedRow
scoped syntax "(" ident ")" ";" : digitForm
scoped syntax ident ";" : digitForm
scoped syntax askedArgument : computedArgument
scoped syntax "(" ident ident+ ")" : computedArgument
scoped syntax ident "(" sepBy1(computedArgument, ",") ")" &"by" ident ";" : computedRow
scoped syntax ident : questionItem
scoped syntax num : questionItem
scoped syntax ident ":" questionItem,* ";" : questionRow
scoped syntax "*" ":" ident,* ";" : questionRow
scoped syntax &"Given" "{" askedRow* "}"
  (atomic(&"Digits" "{") digitForm+ "}" &"Arithmetic" "{" computedRow+ "}")? questionRow* : questionPlan

private def nameOf (x : Ident) : String := x.getId.toString (escape := false)

private def givenInput : TSyntax `askedRow → MacroM Given
  | `(askedRow| $j:ident;) => return ⟨nameOf j, []⟩
  | `(askedRow| $j:ident ($fields:askedArgument,*);) => do
    let args ← fields.getElems.toList.mapM fun
      | `(askedArgument| _) => pure none
      | `(askedArgument| $x:ident) => pure (some (nameOf x))
      | other => Macro.throwErrorAt other "expected an input variable or _"
    return ⟨nameOf j, args⟩
  | other => Macro.throwErrorAt other "expected a judgment in Given"

private def numberForm : TSyntax `digitForm → MacroM DigitForm
  | `(digitForm| ($c:ident);) => return .term (nameOf c)
  | `(digitForm| $c:ident;) => return .head (nameOf c)
  | other => Macro.throwErrorAt other "expected a constructor of numbers"

private def operand : TSyntax `computedArgument → MacroM Operand
  | `(computedArgument| _) => return .found
  | `(computedArgument| $x:ident) => return .known (nameOf x)
  | `(computedArgument| ($c:ident $xs:ident*)) => return .pattern (nameOf c) (xs.toList.map nameOf)
  | other => Macro.throwErrorAt other "expected a variable, a constructor with variables, or _"

private def calculation : TSyntax `computedRow → MacroM Calculation
  | `(computedRow| $j:ident ($xs:computedArgument,*) by $op:ident;) => do
    return ⟨nameOf j, ← xs.getElems.toList.mapM operand, nameOf op⟩
  | other => Macro.throwErrorAt other "expected a judgment and the operation that answers it"

private def instruction : TSyntax `questionItem → MacroM Instruction
  | `(questionItem| $x:ident) => return .word (nameOf x)
  | `(questionItem| $n:num) => return .units n.getNat
  | other => Macro.throwErrorAt other "expected a word or a work allowance"

private def questionLine : TSyntax `questionRow → MacroM (Option String × List Instruction)
  | `(questionRow| * : $xs:ident,*;) => return (none, xs.getElems.toList.map (.word ∘ nameOf))
  | `(questionRow| $j:ident : $xs:questionItem,*;) => do
    return (some (nameOf j), ← xs.getElems.toList.mapM instruction)
  | other => Macro.throwErrorAt other "expected a search directive"

/-- Preserve every spelling and occurrence. Selecting a strategy and checking
its named judgments take place after the target theory has been resolved. -/
def readQuestions : TSyntax `questionPlan → MacroM QuestionPlan
  | `(questionPlan| Given { $gs:askedRow* }
      $[Digits { $ds:digitForm* } Arithmetic { $cs:computedRow* }]? $rs:questionRow*) => do
    let numbers ← match ds, cs with
      | some digits, some lines => pure (some (Arithmetic.mk (← digits.toList.mapM numberForm)
          (← lines.toList.mapM calculation)))
      | _, _ => pure none
    return ⟨← gs.toList.mapM givenInput, numbers, ← rs.toList.mapM questionLine⟩
  | other => Macro.throwErrorAt other "expected a Given plan"

private def numberTerm (a : Arithmetic) : MacroM Term := do
  let digits ← a.digits.toArray.mapM fun
    | .head n => `(DigitForm.head $(quote n))
    | .term n => `(DigitForm.term $(quote n))
  let lines ← a.calculations.toArray.mapM fun row => do
    let args ← row.arguments.toArray.mapM fun
      | .known n => `(Operand.known $(quote n))
      | .found => `(Operand.found)
      | .pattern n xs => `(Operand.pattern $(quote n) $(quote xs))
    `(Calculation.mk $(quote row.judgment) [$args,*] $(quote row.operation))
  `(Arithmetic.mk [$digits,*] [$lines,*])

/-- Introduce ordinary data in the caller's file, without a runtime parser. -/
def questionTerm (plan : TSyntax `questionPlan) : MacroM Term := do
  let p ← readQuestions plan
  let inputs ← p.inputs.toArray.mapM fun g => `(Given.mk $(quote g.judgment) $(quote g.fields))
  let numbers ← match p.numbers with
    | none => `(none)
    | some a => `(some $(← numberTerm a))
  let rows ← p.rows.toArray.mapM fun (key,items) => do
    let xs ← items.toArray.mapM fun
      | .word w => `(Instruction.word $(quote w))
      | .units n => `(Instruction.units $(quote n))
    `(($(quote key),[$xs,*]))
  `(QuestionPlan.mk [$inputs,*] $numbers [$rows,*])

end

end Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
