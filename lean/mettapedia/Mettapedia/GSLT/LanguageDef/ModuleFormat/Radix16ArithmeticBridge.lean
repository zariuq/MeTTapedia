module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticAnswers
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticAnswers
public import Mettapedia.OSLF.Framework.CongruenceInstanceSteps
import all Mettapedia.OSLF.Framework.CongruenceInstanceSteps
public import Mettapedia.OSLF.MeTTaIL.ContextualStepFuel
import all Mettapedia.OSLF.MeTTaIL.ContextualStepFuel
public import Mettapedia.OSLF.Framework.TypeSynthesis
import all Mettapedia.OSLF.Framework.TypeSynthesis
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
import all Init.Data.UInt.Basic
/-!
# The loaded radix-16 arithmetic module satisfies its closure structure

`Radix16Arithmetic.module`, loaded as a `LanguageDef.Source`, steps by its own authored rules: its one-step relation
`ContextualStep.Step base language` is closed under every rule of `Radix16Arithmetic.Rules`, for every base
evaluator (`rules`), and so is the default one-step relation `langReduces language` (`rules_langReduces`). The
answers proved from `Rules` alone (`add_answer`, `mul_answer`, `divMod_answer`, ...) therefore hold of the loaded
module.

Each rule of the module has only congruence premises and is admissible, so it fires at every instance whose premise
instances step (`CongruenceInstances.step_of_admissible_instance`).

The rules of the loaded module are listed as `ruleShapes`, checked equal to the loaded rewrites and all admissible by
kernel evaluation. Each field of `Rules` instantiates one of them; the two fields covering a family of sixteen rules
take the member at the digit, and the field for division by a nonzero order takes the rule for `R16Eq` or `R16Gt`.
Every language authoring these rules is closed under them (`rules_of_authors`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat

namespace Radix16ArithmeticAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../../metta/gslt/module/Radix16Arithmetic.module" as Arithmetic
end Radix16ArithmeticAuthoring

namespace Radix16Arithmetic

open Mettapedia.OSLF.MeTTaIL Syntax Match ContextualStep
open Mettapedia.OSLF.Framework.CongruenceInstances
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The loaded module -/

/-- The language the loader produces from `Radix16Arithmetic.module`. -/
def language? : Option LanguageDef.Source := Radix16ArithmeticAuthoring.Arithmetic.language.toOption

/-- The loaded language, as a closed term. -/
def language : LanguageDef.Source := module_language_view% language?

theorem language_exact : language? = some language := by decide +kernel

/-! ## Its rules -/

/-- The successor of a count schema. -/
def successor (count : Pattern) : Pattern := node "R16Succ" [count]

/-- A vector schema, possibly ending in a rest metavariable. -/
def vector (elements : List Pattern) (rest : Option String := none) : Pattern := .collection .vec elements rest

namespace RuleShape

/-- `NibbleCount0` to `NibbleCount15`: the count of a digit. -/
def nibbleCount (d : Nat) : RuleShape := ([], nibbleCountQ d, countIs d)

/-- `Split0` to `Split15`: a count below sixteen is a digit without carry. -/
def split (k : Nat) : RuleShape := ([], splitQ k, digitIs k 0)

/-! Every other shape is the module's rule of the same name. -/

def countAddZero : RuleShape :=
  ([], node "R16CountAdd" [count 0, .fvar "right"], node "R16CountIs" [.fvar "right"])

def countAddSucc : RuleShape :=
  ([.congruence (node "R16CountAdd" [.fvar "left", .fvar "right"]) (node "R16CountIs" [.fvar "sum"])],
    node "R16CountAdd" [successor (.fvar "left"), .fvar "right"],
    node "R16CountIs" [successor (.fvar "sum")])

def countSubZero : RuleShape :=
  ([], node "R16CountSub" [.fvar "left", count 0], node "R16CountIs" [.fvar "left"])

def countSubSucc : RuleShape :=
  ([.congruence (node "R16CountSub" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "R16CountSub" [successor (.fvar "left"), successor (.fvar "right")],
    .fvar "answer")

def countSubBelow : RuleShape :=
  ([], node "R16CountSub" [count 0, successor (.fvar "right")], node "R16CountIs" [count 0])

def splitCarry : RuleShape :=
  ([.congruence (node "R16Split" [.fvar "count"]) (node "R16DigitIs" [.fvar "digit", .fvar "carry"])],
    node "R16Split" [successor^[16] (.fvar "count")],
    node "R16DigitIs" [.fvar "digit", successor (.fvar "carry")])

def digitAdd : RuleShape :=
  ([.congruence (node "R16NibbleCount" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "R16NibbleCount" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountAdd" [.fvar "leftCount", .fvar "rightCount"]) (node "R16CountIs" [.fvar "sum"]),
    .congruence (node "R16CountAdd" [.fvar "sum", .fvar "carry"]) (node "R16CountIs" [.fvar "total"]),
    .congruence (node "R16Split" [.fvar "total"]) (.fvar "answer")],
    node "R16DigitAdd" [.fvar "left", .fvar "right", .fvar "carry"],
    .fvar "answer")

def digitSub : RuleShape :=
  ([.congruence (node "R16NibbleCount" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "R16CountAdd" [.fvar "leftCount", count 15]) (node "R16CountIs" [.fvar "raised"]),
    .congruence (node "R16CountAdd" [.fvar "raised", .fvar "keep"]) (node "R16CountIs" [.fvar "total"]),
    .congruence (node "R16NibbleCount" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountSub" [.fvar "total", .fvar "rightCount"]) (node "R16CountIs" [.fvar "rest"]),
    .congruence (node "R16Split" [.fvar "rest"]) (.fvar "answer")],
    node "R16DigitSub" [.fvar "left", .fvar "right", .fvar "keep"],
    .fvar "answer")

def addEnd : RuleShape :=
  ([], node "R16Add" [vector [], vector [], count 0], node "R16WordIs" [vector []])

def addCarry : RuleShape :=
  ([], node "R16Add" [vector [], vector [], successor (.fvar "carry")], node "R16WordIs" [vector [nibble 1]])

def addLeft : RuleShape :=
  ([.congruence (node "R16DigitAdd" [.fvar "x", nibble 0, .fvar "carry"])
      (node "R16DigitIs" [.fvar "digit", .fvar "next"]),
    .congruence (node "R16Add" [.fvar "xs", vector [], .fvar "next"]) (node "R16WordIs" [.fvar "zs"])],
    node "R16Add" [vector [.fvar "x"] (some "xs"), vector [], .fvar "carry"],
    node "R16WordIs" [vector [.fvar "digit"] (some "zs")])

def addRight : RuleShape :=
  ([.congruence (node "R16DigitAdd" [nibble 0, .fvar "y", .fvar "carry"])
      (node "R16DigitIs" [.fvar "digit", .fvar "next"]),
    .congruence (node "R16Add" [vector [], .fvar "ys", .fvar "next"]) (node "R16WordIs" [.fvar "zs"])],
    node "R16Add" [vector [], vector [.fvar "y"] (some "ys"), .fvar "carry"],
    node "R16WordIs" [vector [.fvar "digit"] (some "zs")])

def addBoth : RuleShape :=
  ([.congruence (node "R16DigitAdd" [.fvar "x", .fvar "y", .fvar "carry"])
      (node "R16DigitIs" [.fvar "digit", .fvar "next"]),
    .congruence (node "R16Add" [.fvar "xs", .fvar "ys", .fvar "next"]) (node "R16WordIs" [.fvar "zs"])],
    node "R16Add" [vector [.fvar "x"] (some "xs"), vector [.fvar "y"] (some "ys"), .fvar "carry"],
    node "R16WordIs" [vector [.fvar "digit"] (some "zs")])

def subEnd : RuleShape :=
  ([], node "R16Sub" [vector [], vector [], .fvar "keep"], node "R16WordIs" [vector []])

def subLeft : RuleShape :=
  ([.congruence (node "R16DigitSub" [.fvar "x", nibble 0, .fvar "keep"])
      (node "R16DigitIs" [.fvar "digit", .fvar "next"]),
    .congruence (node "R16Sub" [.fvar "xs", vector [], .fvar "next"]) (node "R16WordIs" [.fvar "zs"]),
    .congruence (node "R16TrimCons" [.fvar "digit", .fvar "zs"]) (.fvar "answer")],
    node "R16Sub" [vector [.fvar "x"] (some "xs"), vector [], .fvar "keep"],
    .fvar "answer")

def subBoth : RuleShape :=
  ([.congruence (node "R16DigitSub" [.fvar "x", .fvar "y", .fvar "keep"])
      (node "R16DigitIs" [.fvar "digit", .fvar "next"]),
    .congruence (node "R16Sub" [.fvar "xs", .fvar "ys", .fvar "next"]) (node "R16WordIs" [.fvar "zs"]),
    .congruence (node "R16TrimCons" [.fvar "digit", .fvar "zs"]) (.fvar "answer")],
    node "R16Sub" [vector [.fvar "x"] (some "xs"), vector [.fvar "y"] (some "ys"), .fvar "keep"],
    .fvar "answer")

def trimConsEnd : RuleShape :=
  ([.congruence (node "R16NibbleCount" [.fvar "digit"]) (node "R16CountIs" [.fvar "count"]),
    .congruence (node "R16TrimZero" [.fvar "count", .fvar "digit"]) (.fvar "answer")],
    node "R16TrimCons" [.fvar "digit", vector []],
    .fvar "answer")

def trimConsMore : RuleShape :=
  ([], node "R16TrimCons" [.fvar "digit", vector [.fvar "high"] (some "rest")],
    node "R16WordIs" [vector [.fvar "digit", .fvar "high"] (some "rest")])

def trimZeroZero : RuleShape :=
  ([], node "R16TrimZero" [count 0, .fvar "digit"], node "R16WordIs" [vector []])

def trimZeroSucc : RuleShape :=
  ([], node "R16TrimZero" [successor (.fvar "count"), .fvar "digit"], node "R16WordIs" [vector [.fvar "digit"]])

def shiftEmpty : RuleShape :=
  ([], node "R16Shift" [vector []], node "R16WordIs" [vector []])

def shiftMore : RuleShape :=
  ([], node "R16Shift" [vector [.fvar "digit"] (some "rest")],
    node "R16WordIs" [vector [nibble 0, .fvar "digit"] (some "rest")])

def mulEnd : RuleShape :=
  ([], node "R16Mul" [.fvar "xs", vector []], node "R16WordIs" [vector []])

def mulDigit : RuleShape :=
  ([.congruence (node "R16Mul" [.fvar "xs", .fvar "ys"]) (node "R16WordIs" [.fvar "higher"]),
    .congruence (node "R16NibbleCount" [.fvar "y"]) (node "R16CountIs" [.fvar "count"]),
    .congruence (node "R16MulCount" [.fvar "xs", .fvar "count"]) (node "R16WordIs" [.fvar "low"]),
    .congruence (node "R16Shift" [.fvar "higher"]) (node "R16WordIs" [.fvar "shifted"]),
    .congruence (node "R16Add" [.fvar "low", .fvar "shifted", count 0]) (.fvar "answer")],
    node "R16Mul" [.fvar "xs", vector [.fvar "y"] (some "ys")],
    .fvar "answer")

def mulCountZero : RuleShape :=
  ([], node "R16MulCount" [.fvar "xs", count 0], node "R16WordIs" [vector []])

def mulCountSucc : RuleShape :=
  ([.congruence (node "R16MulCount" [.fvar "xs", .fvar "count"]) (node "R16WordIs" [.fvar "partial"]),
    .congruence (node "R16Add" [.fvar "xs", .fvar "partial", count 0]) (.fvar "answer")],
    node "R16MulCount" [.fvar "xs", successor (.fvar "count")],
    .fvar "answer")

def ofCountZero : RuleShape :=
  ([], node "R16OfCount" [count 0], node "R16WordIs" [vector []])

def ofCountSucc : RuleShape :=
  ([.congruence (node "R16OfCount" [.fvar "count"]) (node "R16WordIs" [.fvar "word"]),
    .congruence (node "R16Add" [.fvar "word", vector [], count 1]) (.fvar "answer")],
    node "R16OfCount" [successor (.fvar "count")],
    .fvar "answer")

def countCompareZero : RuleShape :=
  ([], node "R16CountCompare" [count 0, count 0], node "R16OrderIs" [order .eq])

def countCompareBelow : RuleShape :=
  ([], node "R16CountCompare" [count 0, successor (.fvar "right")], node "R16OrderIs" [order .lt])

def countCompareAbove : RuleShape :=
  ([], node "R16CountCompare" [successor (.fvar "left"), count 0], node "R16OrderIs" [order .gt])

def countCompareSucc : RuleShape :=
  ([.congruence (node "R16CountCompare" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "R16CountCompare" [successor (.fvar "left"), successor (.fvar "right")],
    .fvar "answer")

def nibbleCompare : RuleShape :=
  ([.congruence (node "R16NibbleCount" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "R16NibbleCount" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (.fvar "answer")],
    node "R16NibbleCompare" [.fvar "left", .fvar "right"],
    .fvar "answer")

def compareEmpty : RuleShape :=
  ([], node "R16Compare" [vector [], vector []], node "R16OrderIs" [order .eq])

def compareShorter : RuleShape :=
  ([], node "R16Compare" [vector [], vector [.fvar "y"] (some "ys")], node "R16OrderIs" [order .lt])

def compareLonger : RuleShape :=
  ([], node "R16Compare" [vector [.fvar "x"] (some "xs"), vector []], node "R16OrderIs" [order .gt])

def compareDigits : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "xs", .fvar "ys"]) (node "R16OrderIs" [.fvar "high"]),
    .congruence (node "R16CompareThen" [.fvar "high", .fvar "x", .fvar "y"]) (.fvar "answer")],
    node "R16Compare" [vector [.fvar "x"] (some "xs"), vector [.fvar "y"] (some "ys")],
    .fvar "answer")

def compareThenEq : RuleShape :=
  ([.congruence (node "R16NibbleCompare" [.fvar "x", .fvar "y"]) (.fvar "answer")],
    node "R16CompareThen" [order .eq, .fvar "x", .fvar "y"],
    .fvar "answer")

def compareThenLt : RuleShape :=
  ([], node "R16CompareThen" [order .lt, .fvar "x", .fvar "y"], node "R16OrderIs" [order .lt])

def compareThenGt : RuleShape :=
  ([], node "R16CompareThen" [order .gt, .fvar "x", .fvar "y"], node "R16OrderIs" [order .gt])

def lexEmpty : RuleShape :=
  ([], node "R16Lex" [vector [], vector []], node "R16OrderIs" [order .eq])

def lexShorter : RuleShape :=
  ([], node "R16Lex" [vector [], vector [.fvar "y"] (some "ys")], node "R16OrderIs" [order .lt])

def lexLonger : RuleShape :=
  ([], node "R16Lex" [vector [.fvar "x"] (some "xs"), vector []], node "R16OrderIs" [order .gt])

def lexDigits : RuleShape :=
  ([.congruence (node "R16NibbleCompare" [.fvar "x", .fvar "y"]) (node "R16OrderIs" [.fvar "first"]),
    .congruence (node "R16LexThen" [.fvar "first", .fvar "xs", .fvar "ys"]) (.fvar "answer")],
    node "R16Lex" [vector [.fvar "x"] (some "xs"), vector [.fvar "y"] (some "ys")],
    .fvar "answer")

def lexThenEq : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "xs", .fvar "ys"]) (.fvar "answer")],
    node "R16LexThen" [order .eq, .fvar "xs", .fvar "ys"],
    .fvar "answer")

def lexThenLt : RuleShape :=
  ([], node "R16LexThen" [order .lt, .fvar "xs", .fvar "ys"], node "R16OrderIs" [order .lt])

def lexThenGt : RuleShape :=
  ([], node "R16LexThen" [order .gt, .fvar "xs", .fvar "ys"], node "R16OrderIs" [order .gt])

def divModEnd : RuleShape :=
  ([], node "R16DivMod" [vector [], .fvar "divisor"], node "R16DivIs" [vector [], vector []])

def divModDigit : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "xs", .fvar "divisor"])
      (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "R16TrimCons" [.fvar "x", .fvar "remainder"]) (node "R16WordIs" [.fvar "partial"]),
    .congruence (node "R16DigitDiv" [.fvar "partial", .fvar "divisor"])
      (node "R16DigitDivIs" [.fvar "count", .fvar "rest"]),
    .congruence (node "R16Split" [.fvar "count"]) (node "R16DigitIs" [.fvar "digit", .fvar "carry"]),
    .congruence (node "R16TrimCons" [.fvar "digit", .fvar "quotient"]) (node "R16WordIs" [.fvar "higher"])],
    node "R16DivMod" [vector [.fvar "x"] (some "xs"), .fvar "divisor"],
    node "R16DivIs" [.fvar "higher", .fvar "rest"])

def digitDivByZero : RuleShape :=
  ([], node "R16DigitDiv" [.fvar "dividend", vector []], node "R16DigitDivIs" [count 0, .fvar "dividend"])

def digitDivBy : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "dividend", vector [.fvar "y"] (some "ys")])
      (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "R16DigitDivThen" [.fvar "order", .fvar "dividend", vector [.fvar "y"] (some "ys")])
      (.fvar "answer")],
    node "R16DigitDiv" [.fvar "dividend", vector [.fvar "y"] (some "ys")],
    .fvar "answer")

def digitDivThenLt : RuleShape :=
  ([], node "R16DigitDivThen" [order .lt, .fvar "dividend", .fvar "divisor"],
    node "R16DigitDivIs" [count 0, .fvar "dividend"])

def digitDivThenEq : RuleShape :=
  ([.congruence (node "R16Sub" [.fvar "dividend", .fvar "divisor", count 1]) (node "R16WordIs" [.fvar "rest"]),
    .congruence (node "R16DigitDiv" [.fvar "rest", .fvar "divisor"])
      (node "R16DigitDivIs" [.fvar "count", .fvar "left"])],
    node "R16DigitDivThen" [order .eq, .fvar "dividend", .fvar "divisor"],
    node "R16DigitDivIs" [successor (.fvar "count"), .fvar "left"])

def digitDivThenGt : RuleShape :=
  ([.congruence (node "R16Sub" [.fvar "dividend", .fvar "divisor", count 1]) (node "R16WordIs" [.fvar "rest"]),
    .congruence (node "R16DigitDiv" [.fvar "rest", .fvar "divisor"])
      (node "R16DigitDivIs" [.fvar "count", .fvar "left"])],
    node "R16DigitDivThen" [order .gt, .fvar "dividend", .fvar "divisor"],
    node "R16DigitDivIs" [successor (.fvar "count"), .fvar "left"])

end RuleShape

open RuleShape in
/-- The rules of the module, in order. -/
def ruleShapes : List RuleShape :=
  (List.range 16).map nibbleCount ++ [countAddZero, countAddSucc, countSubZero, countSubSucc, countSubBelow] ++
    (List.range 16).map split ++
    [splitCarry, digitAdd, digitSub, addEnd, addCarry, addLeft, addRight, addBoth, subEnd, subLeft, subBoth,
      trimConsEnd, trimConsMore, trimZeroZero, trimZeroSucc, shiftEmpty, shiftMore, mulEnd, mulDigit, mulCountZero,
      mulCountSucc, ofCountZero, ofCountSucc, countCompareZero, countCompareBelow, countCompareAbove,
      countCompareSucc, nibbleCompare, compareEmpty, compareShorter, compareLonger, compareDigits, compareThenEq,
      compareThenLt, compareThenGt, lexEmpty, lexShorter, lexLonger, lexDigits, lexThenEq, lexThenLt, lexThenGt,
      divModEnd, divModDigit, digitDivByZero, digitDivBy, digitDivThenLt, digitDivThenEq, digitDivThenGt]

theorem ruleShapes_exact : language.rewrites.map RuleShape.of = ruleShapes := by decide +kernel

theorem language_admissible : language.rewrites.all Admissible = true := by decide +kernel

theorem language_rewrites_length : language.rewrites.length = 86 := by decide +kernel

/-! ## Instances of the schemas -/

theorem applyBindings_count (bindings : Bindings) : ∀ n, applyBindings bindings (count n) = count n
  | 0 => by simp [count, node, applyBindings]
  | n + 1 => by simp [count, node, applyBindings, applyBindings_count bindings n]

theorem applyBindings_nibble (bindings : Bindings) (d : Nat) : applyBindings bindings (nibble d) = nibble d := by
  simp [nibble, node, applyBindings]

theorem applyBindings_order (bindings : Bindings) (o : Ordering) : applyBindings bindings (order o) = order o := by
  cases o <;> simp [order, node, applyBindings]

theorem applyBindings_successor (bindings : Bindings) (count : Pattern) :
    applyBindings bindings (successor count) = successor (applyBindings bindings count) := by
  simp [successor, node, applyBindings]

theorem applyBindings_iterate_successor (bindings : Bindings) (count : Pattern) :
    ∀ k, applyBindings bindings (successor^[k] count) = successor^[k] (applyBindings bindings count)
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', applyBindings_successor,
        applyBindings_iterate_successor bindings count k]

theorem successor_count (n : Nat) : successor (count n) = count (n + 1) := rfl

theorem iterate_successor_count (n : Nat) : ∀ k, successor^[k] (count n) = count (n + k)
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_successor_count n k, successor_count]; rfl

open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList
  BagSettled)
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (Settled)

theorem vectorRests_count : ∀ n, vectorRests (count n) = []
  | 0 => by simp [count, node, vectorRests, vectorRestsList]
  | n + 1 => by simp [count, node, vectorRests, vectorRestsList, vectorRests_count n]

theorem bagRests_count : ∀ n, bagRests (count n) = []
  | 0 => by simp [count, node, bagRests, bagRestsList]
  | n + 1 => by simp [count, node, bagRests, bagRestsList, bagRests_count n]

theorem vectorRests_nibble (d : Nat) : vectorRests (nibble d) = [] := by
  simp [nibble, node, vectorRests, vectorRestsList]

theorem bagRests_nibble (d : Nat) : bagRests (nibble d) = [] := by
  simp [nibble, node, bagRests, bagRestsList]

theorem vectorRests_order (o : Ordering) : vectorRests (order o) = [] := by
  cases o <;> simp [order, node, vectorRests, vectorRestsList]

theorem bagRests_order (o : Ordering) : bagRests (order o) = [] := by
  cases o <;> simp [order, node, bagRests, bagRestsList]

theorem vectorRests_successor (count : Pattern) : vectorRests (successor count) = vectorRests count := by
  simp [successor, node, vectorRests, vectorRestsList]

theorem bagRests_successor (count : Pattern) : bagRests (successor count) = bagRests count := by
  simp [successor, node, bagRests, bagRestsList]

/-- Compute the instances, metavariables and lookups of a rule shape's schemas. -/
local macro "instantiate " shape:ident loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [$shape:ident, RestsSettled, TargetSettled, InstanceSteps, Settled, BagSettled, vectorRests,
    vectorRestsList, bagRests, bagRestsList, applyBindings, applyBindings_count, applyBindings_nibble,
    applyBindings_order, applyBindings_successor, applyBindings_iterate_successor, successor_count,
    iterate_successor_count, vectorRests_count, bagRests_count, vectorRests_nibble, bagRests_nibble,
    vectorRests_order, bagRests_order, vectorRests_successor, bagRests_successor, node, vector, word, nibbleCountQ,
    countAddQ, countSubQ, splitQ, digitAddQ, digitSubQ, addQ, subQ, trimConsQ, trimZeroQ, shiftQ, mulQ, mulCountQ,
    ofCountQ, countCompareQ, nibbleCompareQ, compareQ, compareThenQ, lexQ, lexThenQ, divModQ, digitDivQ,
    digitDivThenQ, countIs, digitIs, wordIs, orderIs, divIs, digitDivIs] $[$loc]?)

/-- Fire the rule `shape`, authored by `authors`, at `valuation`; its premise instances are hypotheses. -/
local macro "fire " authors:ident shape:ident " at " valuation:term : tactic => `(tactic|
  exact step_of_authors ($authors $shape (by simp [ruleShapes])) (valuation := $valuation)
    (by instantiate $shape) (by instantiate $shape)
    (by instantiate $shape at *; all_goals (and_intros <;> assumption))
    (by instantiate $shape) (by instantiate $shape))

set_option maxHeartbeats 4000000 in
/-- **A language authoring the module's rules is closed under them**, read at the encoded terms, for every base
evaluator. -/
theorem rules_of_authors {lang : LanguageDef.Source} (authors : ∀ shape ∈ ruleShapes, Authors lang shape)
    (base : BasePremiseEvaluator) : Rules (Step base lang) where
  nibbleCount d below := step_of_authors (authors _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨d, List.mem_range.mpr below, rfl⟩)))))
    (valuation := []) (by instantiate RuleShape.nibbleCount) (by instantiate RuleShape.nibbleCount)
    (by instantiate RuleShape.nibbleCount) (by instantiate RuleShape.nibbleCount)
    (by instantiate RuleShape.nibbleCount)
  countAddZero b := by fire authors RuleShape.countAddZero at [("right", count b)]
  countAddSucc a b s premise := by
    fire authors RuleShape.countAddSucc at [("left", count a), ("right", count b), ("sum", count s)]
  countSubZero a := by fire authors RuleShape.countSubZero at [("left", count a)]
  countSubSucc a b answer premise := by
    fire authors RuleShape.countSubSucc at [("left", count a), ("right", count b), ("answer", answer)]
  countSubBelow b := by fire authors RuleShape.countSubBelow at [("right", count b)]
  split k below := step_of_authors (authors _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr below, rfl⟩))))
    (valuation := []) (by instantiate RuleShape.split) (by instantiate RuleShape.split)
    (by instantiate RuleShape.split) (by instantiate RuleShape.split) (by instantiate RuleShape.split)
  splitCarry n d c premise := by
    fire authors RuleShape.splitCarry at [("count", count n), ("digit", nibble d), ("carry", count c)]
  digitAdd x y c a b s t answer first second sum total split := by
    fire authors RuleShape.digitAdd at [("left", nibble x), ("right", nibble y), ("carry", count c),
      ("leftCount", count a), ("rightCount", count b), ("sum", count s), ("total", count t), ("answer", answer)]
  digitSub x y k a raised total b rest answer first raise add second sub split := by
    fire authors RuleShape.digitSub at [("left", nibble x), ("right", nibble y), ("keep", count k),
      ("leftCount", count a), ("raised", count raised), ("total", count total), ("rightCount", count b),
      ("rest", count rest), ("answer", answer)]
  addEnd := by fire authors RuleShape.addEnd at []
  addCarry c := by fire authors RuleShape.addCarry at [("carry", count c)]
  addLeft x xs c d e zs digit rest := by
    fire authors RuleShape.addLeft at [("x", nibble x), ("xs", word xs), ("carry", count c), ("digit", nibble d),
      ("next", count e), ("zs", word zs)]
  addRight y ys c d e zs digit rest := by
    fire authors RuleShape.addRight at [("y", nibble y), ("ys", word ys), ("carry", count c), ("digit", nibble d),
      ("next", count e), ("zs", word zs)]
  addBoth x xs y ys c d e zs digit rest := by
    fire authors RuleShape.addBoth at [("x", nibble x), ("xs", word xs), ("y", nibble y), ("ys", word ys),
      ("carry", count c), ("digit", nibble d), ("next", count e), ("zs", word zs)]
  subEnd k := by fire authors RuleShape.subEnd at [("keep", count k)]
  subLeft x xs k d j zs answer digit rest trim := by
    fire authors RuleShape.subLeft at [("x", nibble x), ("xs", word xs), ("keep", count k), ("digit", nibble d),
      ("next", count j), ("zs", word zs), ("answer", answer)]
  subBoth x xs y ys k d j zs answer digit rest trim := by
    fire authors RuleShape.subBoth at [("x", nibble x), ("xs", word xs), ("y", nibble y), ("ys", word ys),
      ("keep", count k), ("digit", nibble d), ("next", count j), ("zs", word zs), ("answer", answer)]
  trimConsEnd d n answer counted trimmed := by
    fire authors RuleShape.trimConsEnd at [("digit", nibble d), ("count", count n), ("answer", answer)]
  trimConsMore d e es := by
    fire authors RuleShape.trimConsMore at [("digit", nibble d), ("high", nibble e), ("rest", word es)]
  trimZeroZero d := by fire authors RuleShape.trimZeroZero at [("digit", nibble d)]
  trimZeroSucc n d := by fire authors RuleShape.trimZeroSucc at [("count", count n), ("digit", nibble d)]
  shiftEmpty := by fire authors RuleShape.shiftEmpty at []
  shiftMore d ds := by fire authors RuleShape.shiftMore at [("digit", nibble d), ("rest", word ds)]
  mulEnd xs := by fire authors RuleShape.mulEnd at [("xs", word xs)]
  mulDigit xs y ys higher n low shifted answer product counted scaled shift sum := by
    fire authors RuleShape.mulDigit at [("xs", word xs), ("y", nibble y), ("ys", word ys), ("higher", word higher),
      ("count", count n), ("low", word low), ("shifted", word shifted), ("answer", answer)]
  mulCountZero xs := by fire authors RuleShape.mulCountZero at [("xs", word xs)]
  mulCountSucc xs n partial_ answer scaled sum := by
    fire authors RuleShape.mulCountSucc at [("xs", word xs), ("count", count n), ("partial", word partial_),
      ("answer", answer)]
  ofCountZero := by fire authors RuleShape.ofCountZero at []
  ofCountSucc n w answer counted sum := by
    fire authors RuleShape.ofCountSucc at [("count", count n), ("word", word w), ("answer", answer)]
  countCompareZero := by fire authors RuleShape.countCompareZero at []
  countCompareBelow b := by fire authors RuleShape.countCompareBelow at [("right", count b)]
  countCompareAbove a := by fire authors RuleShape.countCompareAbove at [("left", count a)]
  countCompareSucc a b answer compared := by
    fire authors RuleShape.countCompareSucc at [("left", count a), ("right", count b), ("answer", answer)]
  nibbleCompare x y a b answer first second compared := by
    fire authors RuleShape.nibbleCompare at [("left", nibble x), ("right", nibble y),
      ("leftCount", count a), ("rightCount", count b), ("answer", answer)]
  compareEmpty := by fire authors RuleShape.compareEmpty at []
  compareShorter y ys := by fire authors RuleShape.compareShorter at [("y", nibble y), ("ys", word ys)]
  compareLonger x xs := by fire authors RuleShape.compareLonger at [("x", nibble x), ("xs", word xs)]
  compareDigits x xs y ys high answer higher compared := by
    fire authors RuleShape.compareDigits at [("x", nibble x), ("xs", word xs), ("y", nibble y), ("ys", word ys),
      ("high", order high), ("answer", answer)]
  compareThenEq x y answer compared := by
    fire authors RuleShape.compareThenEq at [("x", nibble x), ("y", nibble y), ("answer", answer)]
  compareThenLt x y := by fire authors RuleShape.compareThenLt at [("x", nibble x), ("y", nibble y)]
  compareThenGt x y := by fire authors RuleShape.compareThenGt at [("x", nibble x), ("y", nibble y)]
  lexEmpty := by fire authors RuleShape.lexEmpty at []
  lexShorter y ys := by fire authors RuleShape.lexShorter at [("y", nibble y), ("ys", word ys)]
  lexLonger x xs := by fire authors RuleShape.lexLonger at [("x", nibble x), ("xs", word xs)]
  lexDigits x xs y ys first answer compared rest := by
    fire authors RuleShape.lexDigits at [("x", nibble x), ("xs", word xs), ("y", nibble y), ("ys", word ys),
      ("first", order first), ("answer", answer)]
  lexThenEq xs ys answer rest := by
    fire authors RuleShape.lexThenEq at [("xs", word xs), ("ys", word ys), ("answer", answer)]
  lexThenLt xs ys := by fire authors RuleShape.lexThenLt at [("xs", word xs), ("ys", word ys)]
  lexThenGt xs ys := by fire authors RuleShape.lexThenGt at [("xs", word xs), ("ys", word ys)]
  divModEnd ys := by fire authors RuleShape.divModEnd at [("divisor", word ys)]
  divModDigit x xs ys quotient remainder partial_ n rest digit carry higher divided trimmed digitDivided split
      raised := by
    fire authors RuleShape.divModDigit at [("x", nibble x), ("xs", word xs), ("divisor", word ys),
      ("quotient", word quotient), ("remainder", word remainder), ("partial", word partial_), ("count", count n),
      ("rest", word rest), ("digit", nibble digit), ("carry", count carry), ("higher", word higher)]
  digitDivByZero xs := by fire authors RuleShape.digitDivByZero at [("dividend", word xs)]
  digitDivBy xs y ys o answer compared divided := by
    fire authors RuleShape.digitDivBy at [("dividend", word xs), ("y", nibble y), ("ys", word ys), ("order", order o),
      ("answer", answer)]
  digitDivThenLt xs ys := by fire authors RuleShape.digitDivThenLt at [("dividend", word xs), ("divisor", word ys)]
  digitDivThenGe o xs ys rest n left notBelow subtracted divided := by
    cases o with
    | lt => exact absurd rfl notBelow
    | eq =>
        fire authors RuleShape.digitDivThenEq at [("dividend", word xs), ("divisor", word ys), ("rest", word rest),
          ("count", count n), ("left", word left)]
    | gt =>
        fire authors RuleShape.digitDivThenGt at [("dividend", word xs), ("divisor", word ys), ("rest", word rest),
          ("count", count n), ("left", word left)]

/-- **The loaded module is closed under its rules**, read at the encoded terms, for every base evaluator. -/
theorem rules (base : BasePremiseEvaluator) : Rules (Step base language) :=
  rules_of_authors (fun _ member => authors_of_mem language_admissible (ruleShapes_exact ▸ member)) base

/-- The default one-step relation of the loaded language, `langReduces`, is closed under the rules. -/
theorem rules_langReduces : Rules (Mettapedia.OSLF.Framework.TypeSynthesis.langReduces language) :=
  rules (engineBasePremises Engine.RelationEnv.empty)

namespace Controls

/-- The loaded language multiplies and divides: the answers of `Rules` hold of it. -/
example (base : BasePremiseEvaluator) (a b : Nat) :
    Step base language (mulQ (Nat.digits 16 a) (Nat.digits 16 b)) (wordIs (Nat.digits 16 (a * b))) :=
  mul_answer (rules base) a b

example (a b : Nat) :
    Mettapedia.OSLF.Framework.TypeSynthesis.langReduces language (divModQ (Nat.digits 16 a) (Nat.digits 16 b))
      (divIs (Nat.digits 16 (a / b)) (Nat.digits 16 (a % b))) :=
  divMod_answer rules_langReduces a b

end Controls

end Radix16Arithmetic
end Mettapedia.GSLT.LanguageDef.ModuleFormat
