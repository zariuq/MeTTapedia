module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticBridge
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16ArithmeticBridge
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitivesAnswers
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitivesAnswers
import all Mettapedia.OSLF.MeTTaIL.Syntax
import all MeTTailCore.MeTTaIL.Syntax
import all Init.Data.Repr
import all Init.Data.ByteArray.Basic
import all Init.Data.UInt.Basic
/-!
# The loaded Erlang primitives module satisfies its closure structure

`ErlangPrimitives.module`, loaded as a `LanguageDef.Source`, steps by its own authored rules: its one-step relation
`ContextualStep.Step base language` is closed under every rule of `ErlangPrimitives.Rules`, the rules of
`Radix16Arithmetic.Rules` included, for every base evaluator (`rules`), and so is the default one-step relation
`langReduces language` (`rules_langReduces`). The answers proved from `Rules` alone (`integerAdd_answer`,
`compareData_answer`, `sameData_answer`, `apply_answer`, ...) therefore hold of the loaded module.

Every premise of the module is a congruence premise, so the base evaluator is never consulted, and every rule is
admissible for `CongruenceInstances.step_of_admissible_instance`. The loaded rules are the arithmetic rules, in
order, followed by the module's own (`ruleShapes_exact`), checked by kernel evaluation, as is their admissibility. The
arithmetic fields come from `Radix16Arithmetic.rules_of_authors`; each other field instantiates one of the module's
rules, or one member of a family of rules when it ranges over an order, a sign, an operator or a boolean.
`language` is the loader's output for the module, elaborated as a closed term by `module_language_view%`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat

namespace ErlangPrimitivesAuthoring
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../../metta/gslt/module/ErlangPrimitives.module" as Primitives
end ErlangPrimitivesAuthoring

namespace ErlangPrimitives

open Mettapedia.OSLF.MeTTaIL Syntax Match ContextualStep
open Mettapedia.OSLF.Framework.CongruenceInstances
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.TermEncoding (sign integer value number primitive)
open Radix16Arithmetic (node word nibble successor vector applyBindings_count applyBindings_nibble
  applyBindings_order applyBindings_successor successor_count vectorRests_count bagRests_count vectorRests_nibble
  bagRests_nibble vectorRests_order bagRests_order vectorRests_successor bagRests_successor)
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (Settled)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList
  BagSettled)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## The loaded module -/

/-- The language the loader produces from `ErlangPrimitives.module`. -/
def language? : Option LanguageDef.Source := ErlangPrimitivesAuthoring.Primitives.language.toOption

/-- The loaded language, as a closed term. -/
def language : LanguageDef.Source := module_language_view% language?

/-! ## Its rules -/

namespace RuleShape

/-! Every shape is the module's rule of the same name. -/

def rankInteger : RuleShape :=
  ([], node "ErRank" [node "ErInteger" [.fvar "sign", .fvar "digits"]], node "R16CountIs" [R.count 0])

def rankAtom : RuleShape :=
  ([], node "ErRank" [node "ErAtom" [.fvar "name"]], node "R16CountIs" [R.count 1])

def rankClosure : RuleShape :=
  ([], node "ErRank" [node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"]],
    node "R16CountIs" [R.count 2])

def rankPid : RuleShape :=
  ([], node "ErRank" [node "ErPid" [.fvar "digits"]], node "R16CountIs" [R.count 3])

def rankTuple : RuleShape :=
  ([], node "ErRank" [node "ErTuple" [.fvar "fields"]], node "R16CountIs" [R.count 4])

def rankNil : RuleShape :=
  ([], node "ErRank" [node "ErNil"], node "R16CountIs" [R.count 5])

def rankCons : RuleShape :=
  ([], node "ErRank" [node "ErCons" [.fvar "head", .fvar "tail"]], node "R16CountIs" [R.count 6])

def valuesLengthNil : RuleShape :=
  ([], node "ErValuesLength" [node "ErValuesNil"], node "R16CountIs" [R.count 0])

def valuesLengthCons : RuleShape :=
  ([.congruence (node "ErValuesLength" [.fvar "tail"]) (node "R16CountIs" [.fvar "count"])],
    node "ErValuesLength" [node "ErValuesCons" [.fvar "head", .fvar "tail"]],
    node "R16CountIs" [successor (.fvar "count")])

def countOfZero : RuleShape :=
  ([], node "ErCountOf" [node "ErZero"], node "R16CountIs" [R.count 0])

def countOfSucc : RuleShape :=
  ([.congruence (node "ErCountOf" [.fvar "count"]) (node "R16CountIs" [.fvar "value"])],
    node "ErCountOf" [node "ErSucc" [.fvar "count"]],
    node "R16CountIs" [successor (.fvar "value")])

def isEqEq : RuleShape :=
  ([], node "ErIsEq" [R.order .eq], node "ErDecisionIs" [node "ErYes"])

def isEqLt : RuleShape :=
  ([], node "ErIsEq" [R.order .lt], node "ErDecisionIs" [node "ErNo"])

def isEqGt : RuleShape :=
  ([], node "ErIsEq" [R.order .gt], node "ErDecisionIs" [node "ErNo"])

def booleanOfYes : RuleShape :=
  ([], node "ErBooleanOf" [node "ErYes"], node "ErValueIs" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]])

def booleanOfNo : RuleShape :=
  ([], node "ErBooleanOf" [node "ErNo"], node "ErValueIs" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]])

def makeIntegerZero : RuleShape :=
  ([], node "ErMakeInteger" [.fvar "sign", vector []],
    node "ErValueIs" [node "ErInteger" [node "ErNonnegative", vector []]])

def makeIntegerMore : RuleShape :=
  ([], node "ErMakeInteger" [.fvar "sign", vector [.fvar "digit"] (some "rest")],
    node "ErValueIs" [node "ErInteger" [.fvar "sign", vector [.fvar "digit"] (some "rest")]])

def integerAddNonnegative : RuleShape :=
  ([.congruence (node "R16Add" [.fvar "left", .fvar "right", R.count 0]) (node "R16WordIs" [.fvar "sum"])],
    node "ErIntegerAdd" [node "ErNonnegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    node "ErValueIs" [node "ErInteger" [node "ErNonnegative", .fvar "sum"]])

def integerAddNegative : RuleShape :=
  ([.congruence (node "R16Add" [.fvar "left", .fvar "right", R.count 0]) (node "R16WordIs" [.fvar "sum"])],
    node "ErIntegerAdd" [node "ErNegative", .fvar "left", node "ErNegative", .fvar "right"],
    node "ErValueIs" [node "ErInteger" [node "ErNegative", .fvar "sum"]])

def integerAddNonnegativeNegative : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "left", .fvar "right"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIntegerDifference" [
      .fvar "order",
      node "ErNonnegative",
      .fvar "left",
      node "ErNegative",
      .fvar "right"])
      (.fvar "answer")],
    node "ErIntegerAdd" [node "ErNonnegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerAddNegativeNonnegative : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "left", .fvar "right"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIntegerDifference" [
      .fvar "order",
      node "ErNegative",
      .fvar "left",
      node "ErNonnegative",
      .fvar "right"])
      (.fvar "answer")],
    node "ErIntegerAdd" [node "ErNegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerDifferenceGt : RuleShape :=
  ([.congruence (node "R16Sub" [.fvar "left", .fvar "right", R.count 1]) (node "R16WordIs" [.fvar "rest"])],
    node "ErIntegerDifference" [R.order .gt, .fvar "leftSign", .fvar "left", .fvar "rightSign", .fvar "right"],
    node "ErValueIs" [node "ErInteger" [.fvar "leftSign", .fvar "rest"]])

def integerDifferenceLt : RuleShape :=
  ([.congruence (node "R16Sub" [.fvar "right", .fvar "left", R.count 1]) (node "R16WordIs" [.fvar "rest"])],
    node "ErIntegerDifference" [R.order .lt, .fvar "leftSign", .fvar "left", .fvar "rightSign", .fvar "right"],
    node "ErValueIs" [node "ErInteger" [.fvar "rightSign", .fvar "rest"]])

def integerDifferenceEq : RuleShape :=
  ([], node "ErIntegerDifference" [R.order .eq, .fvar "leftSign", .fvar "left", .fvar "rightSign", .fvar "right"],
    node "ErValueIs" [node "ErInteger" [node "ErNonnegative", vector []]])

def integerNegateZero : RuleShape :=
  ([], node "ErIntegerNegate" [.fvar "sign", vector []],
    node "ErValueIs" [node "ErInteger" [node "ErNonnegative", vector []]])

def integerNegateNonnegative : RuleShape :=
  ([], node "ErIntegerNegate" [node "ErNonnegative", vector [.fvar "digit"] (some "rest")],
    node "ErValueIs" [node "ErInteger" [node "ErNegative", vector [.fvar "digit"] (some "rest")]])

def integerNegateNegative : RuleShape :=
  ([], node "ErIntegerNegate" [node "ErNegative", vector [.fvar "digit"] (some "rest")],
    node "ErValueIs" [node "ErInteger" [node "ErNonnegative", vector [.fvar "digit"] (some "rest")]])

def integerSubtract : RuleShape :=
  ([.congruence (node "ErIntegerNegate" [.fvar "rightSign", .fvar "right"])
    (node "ErValueIs" [node "ErInteger" [.fvar "negatedSign", .fvar "negated"]]),
    .congruence (node "ErIntegerAdd" [.fvar "leftSign", .fvar "left", .fvar "negatedSign", .fvar "negated"])
      (.fvar "answer")],
    node "ErIntegerSubtract" [.fvar "leftSign", .fvar "left", .fvar "rightSign", .fvar "right"],
    .fvar "answer")

def integerMultiplyNonnegativeNonnegative : RuleShape :=
  ([.congruence (node "R16Mul" [.fvar "left", .fvar "right"]) (node "R16WordIs" [.fvar "product"]),
    .congruence (node "ErMakeInteger" [node "ErNonnegative", .fvar "product"]) (.fvar "answer")],
    node "ErIntegerMultiply" [node "ErNonnegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerMultiplyNonnegativeNegative : RuleShape :=
  ([.congruence (node "R16Mul" [.fvar "left", .fvar "right"]) (node "R16WordIs" [.fvar "product"]),
    .congruence (node "ErMakeInteger" [node "ErNegative", .fvar "product"]) (.fvar "answer")],
    node "ErIntegerMultiply" [node "ErNonnegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerMultiplyNegativeNonnegative : RuleShape :=
  ([.congruence (node "R16Mul" [.fvar "left", .fvar "right"]) (node "R16WordIs" [.fvar "product"]),
    .congruence (node "ErMakeInteger" [node "ErNegative", .fvar "product"]) (.fvar "answer")],
    node "ErIntegerMultiply" [node "ErNegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerMultiplyNegativeNegative : RuleShape :=
  ([.congruence (node "R16Mul" [.fvar "left", .fvar "right"]) (node "R16WordIs" [.fvar "product"]),
    .congruence (node "ErMakeInteger" [node "ErNonnegative", .fvar "product"]) (.fvar "answer")],
    node "ErIntegerMultiply" [node "ErNegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerDivideNonnegativeNonnegative : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "left", .fvar "right"])
    (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "ErMakeInteger" [node "ErNonnegative", .fvar "quotient"]) (.fvar "answer")],
    node "ErIntegerDivide" [node "ErNonnegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerDivideNonnegativeNegative : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "left", .fvar "right"])
    (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "ErMakeInteger" [node "ErNegative", .fvar "quotient"]) (.fvar "answer")],
    node "ErIntegerDivide" [node "ErNonnegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerDivideNegativeNonnegative : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "left", .fvar "right"])
    (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "ErMakeInteger" [node "ErNegative", .fvar "quotient"]) (.fvar "answer")],
    node "ErIntegerDivide" [node "ErNegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerDivideNegativeNegative : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "left", .fvar "right"])
    (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "ErMakeInteger" [node "ErNonnegative", .fvar "quotient"]) (.fvar "answer")],
    node "ErIntegerDivide" [node "ErNegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerRemainder : RuleShape :=
  ([.congruence (node "R16DivMod" [.fvar "left", .fvar "right"])
    (node "R16DivIs" [.fvar "quotient", .fvar "remainder"]),
    .congruence (node "ErMakeInteger" [.fvar "leftSign", .fvar "remainder"]) (.fvar "answer")],
    node "ErIntegerRemainder" [.fvar "leftSign", .fvar "left", .fvar "rightSign", .fvar "right"],
    .fvar "answer")

def integerCompareNonnegative : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErIntegerCompare" [node "ErNonnegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    .fvar "answer")

def integerCompareNegative : RuleShape :=
  ([.congruence (node "R16Compare" [.fvar "right", .fvar "left"]) (.fvar "answer")],
    node "ErIntegerCompare" [node "ErNegative", .fvar "left", node "ErNegative", .fvar "right"],
    .fvar "answer")

def integerCompareNonnegativeNegative : RuleShape :=
  ([], node "ErIntegerCompare" [node "ErNonnegative", .fvar "left", node "ErNegative", .fvar "right"],
    node "R16OrderIs" [R.order .gt])

def integerCompareNegativeNonnegative : RuleShape :=
  ([], node "ErIntegerCompare" [node "ErNegative", .fvar "left", node "ErNonnegative", .fvar "right"],
    node "R16OrderIs" [R.order .lt])

def compareData : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErRank" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErCompareRanked" [.fvar "order", .fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErCompareData" [.fvar "left", .fvar "right"],
    .fvar "answer")

def compareRankedLt : RuleShape :=
  ([], node "ErCompareRanked" [R.order .lt, .fvar "left", .fvar "right"],
    node "ErCompareIs" [node "ErCompared" [R.order .lt]])

def compareRankedGt : RuleShape :=
  ([], node "ErCompareRanked" [R.order .gt, .fvar "left", .fvar "right"],
    node "ErCompareIs" [node "ErCompared" [R.order .gt]])

def compareRankedEq : RuleShape :=
  ([.congruence (node "ErCompareKind" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErCompareRanked" [R.order .eq, .fvar "left", .fvar "right"],
    .fvar "answer")

def compareKindInteger : RuleShape :=
  ([.congruence (node "ErIntegerCompare" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "R16OrderIs" [.fvar "order"])],
    node "ErCompareKind" [
      node "ErInteger" [.fvar "sign", .fvar "digits"],
      node "ErInteger" [.fvar "otherSign", .fvar "other"]],
    node "ErCompareIs" [node "ErCompared" [.fvar "order"]])

def compareKindAtom : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "name", .fvar "other"]) (node "R16OrderIs" [.fvar "order"])],
    node "ErCompareKind" [node "ErAtom" [.fvar "name"], node "ErAtom" [.fvar "other"]],
    node "ErCompareIs" [node "ErCompared" [.fvar "order"]])

def compareKindPid : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErComparePids" [.fvar "order", .fvar "digits", .fvar "other"]) (.fvar "answer")],
    node "ErCompareKind" [node "ErPid" [.fvar "digits"], node "ErPid" [.fvar "other"]],
    .fvar "answer")

def comparePidsEq : RuleShape :=
  ([], node "ErComparePids" [R.order .eq, .fvar "digits", .fvar "other"],
    node "ErCompareIs" [node "ErCompared" [R.order .eq]])

def comparePidsLt : RuleShape :=
  ([], node "ErComparePids" [R.order .lt, .fvar "digits", .fvar "other"],
    node "ErCompareIs" [node "ErCompareProfileRequired" [node "ErPid" [.fvar "digits"], node "ErPid" [.fvar "other"]]])

def comparePidsGt : RuleShape :=
  ([], node "ErComparePids" [R.order .gt, .fvar "digits", .fvar "other"],
    node "ErCompareIs" [node "ErCompareProfileRequired" [node "ErPid" [.fvar "digits"], node "ErPid" [.fvar "other"]]])

def compareKindClosure : RuleShape :=
  ([.congruence (node "ErIdentical" [
    node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
    node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]])
    (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErCompareIdentical" [
      .fvar "same",
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]])
      (.fvar "answer")],
    node "ErCompareKind" [
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]],
    .fvar "answer")

def compareIdenticalYes : RuleShape :=
  ([], node "ErCompareIdentical" [node "ErYes", .fvar "left", .fvar "right"],
    node "ErCompareIs" [node "ErCompared" [R.order .eq]])

def compareIdenticalNo : RuleShape :=
  ([], node "ErCompareIdentical" [node "ErNo", .fvar "left", .fvar "right"],
    node "ErCompareIs" [node "ErCompareProfileRequired" [.fvar "left", .fvar "right"]])

def compareKindTuple : RuleShape :=
  ([.congruence (node "ErValuesLength" [.fvar "fields"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErValuesLength" [.fvar "others"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErCompareTuples" [.fvar "order", .fvar "fields", .fvar "others"]) (.fvar "answer")],
    node "ErCompareKind" [node "ErTuple" [.fvar "fields"], node "ErTuple" [.fvar "others"]],
    .fvar "answer")

def compareTuplesEq : RuleShape :=
  ([.congruence (node "ErCompareFields" [.fvar "fields", .fvar "others"]) (.fvar "answer")],
    node "ErCompareTuples" [R.order .eq, .fvar "fields", .fvar "others"],
    .fvar "answer")

def compareTuplesLt : RuleShape :=
  ([], node "ErCompareTuples" [R.order .lt, .fvar "fields", .fvar "others"],
    node "ErCompareIs" [node "ErCompared" [R.order .lt]])

def compareTuplesGt : RuleShape :=
  ([], node "ErCompareTuples" [R.order .gt, .fvar "fields", .fvar "others"],
    node "ErCompareIs" [node "ErCompared" [R.order .gt]])

def compareKindNil : RuleShape :=
  ([], node "ErCompareKind" [node "ErNil", node "ErNil"], node "ErCompareIs" [node "ErCompared" [R.order .eq]])

def compareKindCons : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "head", .fvar "first"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErCompareConsThen" [.fvar "result", .fvar "tail", .fvar "rest"]) (.fvar "answer")],
    node "ErCompareKind" [node "ErCons" [.fvar "head", .fvar "tail"], node "ErCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def compareConsThenEq : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "tail", .fvar "rest"]) (.fvar "answer")],
    node "ErCompareConsThen" [node "ErCompared" [R.order .eq], .fvar "tail", .fvar "rest"],
    .fvar "answer")

def compareConsThenLt : RuleShape :=
  ([], node "ErCompareConsThen" [node "ErCompared" [R.order .lt], .fvar "tail", .fvar "rest"],
    node "ErCompareIs" [node "ErCompared" [R.order .lt]])

def compareConsThenGt : RuleShape :=
  ([], node "ErCompareConsThen" [node "ErCompared" [R.order .gt], .fvar "tail", .fvar "rest"],
    node "ErCompareIs" [node "ErCompared" [R.order .gt]])

def compareConsThenProfile : RuleShape :=
  ([], node "ErCompareConsThen" [
    node "ErCompareProfileRequired" [.fvar "left", .fvar "right"],
    .fvar "tail",
    .fvar "rest"],
    node "ErCompareIs" [node "ErCompareProfileRequired" [.fvar "left", .fvar "right"]])

def compareFieldsEmpty : RuleShape :=
  ([], node "ErCompareFields" [node "ErValuesNil", node "ErValuesNil"],
    node "ErCompareIs" [node "ErCompared" [R.order .eq]])

def compareFieldsShorter : RuleShape :=
  ([], node "ErCompareFields" [node "ErValuesNil", node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    node "ErCompareIs" [node "ErCompared" [R.order .lt]])

def compareFieldsLonger : RuleShape :=
  ([], node "ErCompareFields" [node "ErValuesCons" [.fvar "head", .fvar "tail"], node "ErValuesNil"],
    node "ErCompareIs" [node "ErCompared" [R.order .gt]])

def compareFieldsMore : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "head", .fvar "first"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErCompareFieldsThen" [.fvar "result", .fvar "tail", .fvar "rest"]) (.fvar "answer")],
    node "ErCompareFields" [
      node "ErValuesCons" [.fvar "head", .fvar "tail"],
      node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def compareFieldsThenEq : RuleShape :=
  ([.congruence (node "ErCompareFields" [.fvar "tail", .fvar "rest"]) (.fvar "answer")],
    node "ErCompareFieldsThen" [node "ErCompared" [R.order .eq], .fvar "tail", .fvar "rest"],
    .fvar "answer")

def compareFieldsThenLt : RuleShape :=
  ([], node "ErCompareFieldsThen" [node "ErCompared" [R.order .lt], .fvar "tail", .fvar "rest"],
    node "ErCompareIs" [node "ErCompared" [R.order .lt]])

def compareFieldsThenGt : RuleShape :=
  ([], node "ErCompareFieldsThen" [node "ErCompared" [R.order .gt], .fvar "tail", .fvar "rest"],
    node "ErCompareIs" [node "ErCompared" [R.order .gt]])

def compareFieldsThenProfile : RuleShape :=
  ([], node "ErCompareFieldsThen" [
    node "ErCompareProfileRequired" [.fvar "left", .fvar "right"],
    .fvar "tail",
    .fvar "rest"],
    node "ErCompareIs" [node "ErCompareProfileRequired" [.fvar "left", .fvar "right"]])

def sameData : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErRank" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErSameRanked" [.fvar "order", .fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErSameData" [.fvar "left", .fvar "right"],
    .fvar "answer")

def sameRankedLt : RuleShape :=
  ([], node "ErSameRanked" [R.order .lt, .fvar "left", .fvar "right"], node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameRankedGt : RuleShape :=
  ([], node "ErSameRanked" [R.order .gt, .fvar "left", .fvar "right"], node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameRankedEq : RuleShape :=
  ([.congruence (node "ErSameKind" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErSameRanked" [R.order .eq, .fvar "left", .fvar "right"],
    .fvar "answer")

def sameKindInteger : RuleShape :=
  ([.congruence (node "ErIntegerCompare" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"])],
    node "ErSameKind" [
      node "ErInteger" [.fvar "sign", .fvar "digits"],
      node "ErInteger" [.fvar "otherSign", .fvar "other"]],
    node "ErSameIs" [node "ErSameAs" [.fvar "same"]])

def sameKindAtom : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"])],
    node "ErSameKind" [node "ErAtom" [.fvar "digits"], node "ErAtom" [.fvar "other"]],
    node "ErSameIs" [node "ErSameAs" [.fvar "same"]])

def sameKindPid : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"])],
    node "ErSameKind" [node "ErPid" [.fvar "digits"], node "ErPid" [.fvar "other"]],
    node "ErSameIs" [node "ErSameAs" [.fvar "same"]])

def sameKindClosure : RuleShape :=
  ([.congruence (node "ErIdentical" [
    node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
    node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]])
    (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErSameIdentical" [
      .fvar "same",
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]])
      (.fvar "answer")],
    node "ErSameKind" [
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]],
    .fvar "answer")

def sameIdenticalYes : RuleShape :=
  ([], node "ErSameIdentical" [node "ErYes", .fvar "left", .fvar "right"],
    node "ErSameIs" [node "ErSameAs" [node "ErYes"]])

def sameIdenticalNo : RuleShape :=
  ([], node "ErSameIdentical" [node "ErNo", .fvar "left", .fvar "right"],
    node "ErSameIs" [node "ErSameProfileRequired" [.fvar "left", .fvar "right"]])

def sameKindTuple : RuleShape :=
  ([.congruence (node "ErSameFields" [.fvar "fields", .fvar "others"]) (.fvar "answer")],
    node "ErSameKind" [node "ErTuple" [.fvar "fields"], node "ErTuple" [.fvar "others"]],
    .fvar "answer")

def sameKindNil : RuleShape :=
  ([], node "ErSameKind" [node "ErNil", node "ErNil"], node "ErSameIs" [node "ErSameAs" [node "ErYes"]])

def sameKindCons : RuleShape :=
  ([.congruence (node "ErSameData" [.fvar "head", .fvar "first"]) (node "ErSameIs" [.fvar "result"]),
    .congruence (node "ErSameData" [.fvar "tail", .fvar "rest"]) (node "ErSameIs" [.fvar "other"]),
    .congruence (node "ErSameBoth" [.fvar "result", .fvar "other"]) (.fvar "answer")],
    node "ErSameKind" [node "ErCons" [.fvar "head", .fvar "tail"], node "ErCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def sameBothNoFirst : RuleShape :=
  ([], node "ErSameBoth" [node "ErSameAs" [node "ErNo"], .fvar "second"],
    node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameBothNoSecond : RuleShape :=
  ([], node "ErSameBoth" [.fvar "first", node "ErSameAs" [node "ErNo"]],
    node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameBothYes : RuleShape :=
  ([], node "ErSameBoth" [node "ErSameAs" [node "ErYes"], node "ErSameAs" [node "ErYes"]],
    node "ErSameIs" [node "ErSameAs" [node "ErYes"]])

def sameBothProfileFirst : RuleShape :=
  ([], node "ErSameBoth" [node "ErSameProfileRequired" [.fvar "left", .fvar "right"], node "ErSameAs" [node "ErYes"]],
    node "ErSameIs" [node "ErSameProfileRequired" [.fvar "left", .fvar "right"]])

def sameBothProfileSecond : RuleShape :=
  ([], node "ErSameBoth" [node "ErSameAs" [node "ErYes"], node "ErSameProfileRequired" [.fvar "left", .fvar "right"]],
    node "ErSameIs" [node "ErSameProfileRequired" [.fvar "left", .fvar "right"]])

def sameBothProfileBoth : RuleShape :=
  ([], node "ErSameBoth" [
    node "ErSameProfileRequired" [.fvar "left", .fvar "right"],
    node "ErSameProfileRequired" [.fvar "other", .fvar "another"]],
    node "ErSameIs" [node "ErSameProfileRequired" [.fvar "left", .fvar "right"]])

def sameFieldsEmpty : RuleShape :=
  ([], node "ErSameFields" [node "ErValuesNil", node "ErValuesNil"], node "ErSameIs" [node "ErSameAs" [node "ErYes"]])

def sameFieldsShorter : RuleShape :=
  ([], node "ErSameFields" [node "ErValuesNil", node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameFieldsLonger : RuleShape :=
  ([], node "ErSameFields" [node "ErValuesCons" [.fvar "head", .fvar "tail"], node "ErValuesNil"],
    node "ErSameIs" [node "ErSameAs" [node "ErNo"]])

def sameFieldsMore : RuleShape :=
  ([.congruence (node "ErSameData" [.fvar "head", .fvar "first"]) (node "ErSameIs" [.fvar "result"]),
    .congruence (node "ErSameFields" [.fvar "tail", .fvar "rest"]) (node "ErSameIs" [.fvar "other"]),
    .congruence (node "ErSameBoth" [.fvar "result", .fvar "other"]) (.fvar "answer")],
    node "ErSameFields" [
      node "ErValuesCons" [.fvar "head", .fvar "tail"],
      node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def identical : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "left"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErRank" [.fvar "right"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIdenticalRanked" [.fvar "order", .fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErIdentical" [.fvar "left", .fvar "right"],
    .fvar "answer")

def identicalRankedLt : RuleShape :=
  ([], node "ErIdenticalRanked" [R.order .lt, .fvar "left", .fvar "right"], node "ErDecisionIs" [node "ErNo"])

def identicalRankedGt : RuleShape :=
  ([], node "ErIdenticalRanked" [R.order .gt, .fvar "left", .fvar "right"], node "ErDecisionIs" [node "ErNo"])

def identicalRankedEq : RuleShape :=
  ([.congruence (node "ErIdenticalKind" [.fvar "left", .fvar "right"]) (.fvar "answer")],
    node "ErIdenticalRanked" [R.order .eq, .fvar "left", .fvar "right"],
    .fvar "answer")

def identicalKindInteger : RuleShape :=
  ([.congruence (node "ErIntegerCompare" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (.fvar "answer")],
    node "ErIdenticalKind" [
      node "ErInteger" [.fvar "sign", .fvar "digits"],
      node "ErInteger" [.fvar "otherSign", .fvar "other"]],
    .fvar "answer")

def identicalKindAtom : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (.fvar "answer")],
    node "ErIdenticalKind" [node "ErAtom" [.fvar "digits"], node "ErAtom" [.fvar "other"]],
    .fvar "answer")

def identicalKindPid : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (.fvar "answer")],
    node "ErIdenticalKind" [node "ErPid" [.fvar "digits"], node "ErPid" [.fvar "other"]],
    .fvar "answer")

def identicalKindNil : RuleShape :=
  ([], node "ErIdenticalKind" [node "ErNil", node "ErNil"], node "ErDecisionIs" [node "ErYes"])

def identicalKindCons : RuleShape :=
  ([.congruence (node "ErIdentical" [.fvar "head", .fvar "first"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErIdentical" [.fvar "tail", .fvar "rest"]) (node "ErDecisionIs" [.fvar "other"]),
    .congruence (node "ErDecisionBoth" [.fvar "same", .fvar "other"]) (.fvar "answer")],
    node "ErIdenticalKind" [node "ErCons" [.fvar "head", .fvar "tail"], node "ErCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def identicalKindTuple : RuleShape :=
  ([.congruence (node "ErIdenticalFields" [.fvar "fields", .fvar "others"]) (.fvar "answer")],
    node "ErIdenticalKind" [node "ErTuple" [.fvar "fields"], node "ErTuple" [.fvar "others"]],
    .fvar "answer")

def identicalKindClosure : RuleShape :=
  ([.congruence (node "ErCountOf" [.fvar "arity"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErCountOf" [.fvar "otherArity"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErIdenticalFunction" [.fvar "function", .fvar "other"]) (node "ErDecisionIs" [.fvar "alike"]),
    .congruence (node "ErIdenticalEnvironment" [.fvar "captured", .fvar "environment"])
      (node "ErDecisionIs" [.fvar "kept"]),
    .congruence (node "ErDecisionBoth" [.fvar "same", .fvar "alike"]) (node "ErDecisionIs" [.fvar "both"]),
    .congruence (node "ErDecisionBoth" [.fvar "both", .fvar "kept"]) (.fvar "answer")],
    node "ErIdenticalKind" [
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      node "ErClosure" [.fvar "otherArity", .fvar "other", .fvar "environment"]],
    .fvar "answer")

def identicalFunctionLambda : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (.fvar "answer")],
    node "ErIdenticalFunction" [
      node "ErLambdaFunction" [node "ErCodeNumber" [.fvar "digits"]],
      node "ErLambdaFunction" [node "ErCodeNumber" [.fvar "other"]]],
    .fvar "answer")

def identicalFunctionRecursive : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "digits", .fvar "other"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErCountOf" [.fvar "slot"]) (node "R16CountIs" [.fvar "leftCount"]),
    .congruence (node "ErCountOf" [.fvar "otherSlot"]) (node "R16CountIs" [.fvar "rightCount"]),
    .congruence (node "R16CountCompare" [.fvar "leftCount", .fvar "rightCount"])
      (node "R16OrderIs" [.fvar "slotOrder"]),
    .congruence (node "ErIsEq" [.fvar "slotOrder"]) (node "ErDecisionIs" [.fvar "alike"]),
    .congruence (node "ErDecisionBoth" [.fvar "same", .fvar "alike"]) (.fvar "answer")],
    node "ErIdenticalFunction" [
      node "ErRecursiveFunction" [node "ErCodeNumber" [.fvar "digits"], .fvar "slot"],
      node "ErRecursiveFunction" [node "ErCodeNumber" [.fvar "other"], .fvar "otherSlot"]],
    .fvar "answer")

def identicalFunctionLambdaRecursive : RuleShape :=
  ([], node "ErIdenticalFunction" [
    node "ErLambdaFunction" [.fvar "code"],
    node "ErRecursiveFunction" [.fvar "group", .fvar "slot"]],
    node "ErDecisionIs" [node "ErNo"])

def identicalFunctionRecursiveLambda : RuleShape :=
  ([], node "ErIdenticalFunction" [
    node "ErRecursiveFunction" [.fvar "group", .fvar "slot"],
    node "ErLambdaFunction" [.fvar "code"]],
    node "ErDecisionIs" [node "ErNo"])

def identicalFieldsEmpty : RuleShape :=
  ([], node "ErIdenticalFields" [node "ErValuesNil", node "ErValuesNil"], node "ErDecisionIs" [node "ErYes"])

def identicalFieldsShorter : RuleShape :=
  ([], node "ErIdenticalFields" [node "ErValuesNil", node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    node "ErDecisionIs" [node "ErNo"])

def identicalFieldsLonger : RuleShape :=
  ([], node "ErIdenticalFields" [node "ErValuesCons" [.fvar "head", .fvar "tail"], node "ErValuesNil"],
    node "ErDecisionIs" [node "ErNo"])

def identicalFieldsMore : RuleShape :=
  ([.congruence (node "ErIdentical" [.fvar "head", .fvar "first"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErIdenticalFields" [.fvar "tail", .fvar "rest"]) (node "ErDecisionIs" [.fvar "other"]),
    .congruence (node "ErDecisionBoth" [.fvar "same", .fvar "other"]) (.fvar "answer")],
    node "ErIdenticalFields" [
      node "ErValuesCons" [.fvar "head", .fvar "tail"],
      node "ErValuesCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def identicalEnvironmentEmpty : RuleShape :=
  ([], node "ErIdenticalEnvironment" [node "ErEnvironmentNil", node "ErEnvironmentNil"],
    node "ErDecisionIs" [node "ErYes"])

def identicalEnvironmentShorter : RuleShape :=
  ([], node "ErIdenticalEnvironment" [node "ErEnvironmentNil", node "ErEnvironmentCons" [.fvar "first", .fvar "rest"]],
    node "ErDecisionIs" [node "ErNo"])

def identicalEnvironmentLonger : RuleShape :=
  ([], node "ErIdenticalEnvironment" [node "ErEnvironmentCons" [.fvar "head", .fvar "tail"], node "ErEnvironmentNil"],
    node "ErDecisionIs" [node "ErNo"])

def identicalEnvironmentMore : RuleShape :=
  ([.congruence (node "ErIdentical" [.fvar "head", .fvar "first"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErIdenticalEnvironment" [.fvar "tail", .fvar "rest"]) (node "ErDecisionIs" [.fvar "other"]),
    .congruence (node "ErDecisionBoth" [.fvar "same", .fvar "other"]) (.fvar "answer")],
    node "ErIdenticalEnvironment" [
      node "ErEnvironmentCons" [.fvar "head", .fvar "tail"],
      node "ErEnvironmentCons" [.fvar "first", .fvar "rest"]],
    .fvar "answer")

def decisionBothYes : RuleShape :=
  ([], node "ErDecisionBoth" [node "ErYes", node "ErYes"], node "ErDecisionIs" [node "ErYes"])

def decisionBothNoFirst : RuleShape :=
  ([], node "ErDecisionBoth" [node "ErNo", .fvar "second"], node "ErDecisionIs" [node "ErNo"])

def decisionBothNoSecond : RuleShape :=
  ([], node "ErDecisionBoth" [.fvar "first", node "ErNo"], node "ErDecisionIs" [node "ErNo"])

def asBoolAtom : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "name", word [7, 4, 7, 2, 7, 5, 6, 5]]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErAsBoolThen" [.fvar "order", .fvar "name"]) (.fvar "answer")],
    node "ErAsBool" [node "ErAtom" [.fvar "name"]],
    .fvar "answer")

def asBoolThenEq : RuleShape :=
  ([], node "ErAsBoolThen" [R.order .eq, .fvar "name"], node "ErBoolViewIs" [node "ErBoolTrue"])

def asBoolThenLt : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "name", word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]) (node "R16OrderIs" [R.order .eq])],
    node "ErAsBoolThen" [R.order .lt, .fvar "name"],
    node "ErBoolViewIs" [node "ErBoolFalse"])

def asBoolThenGt : RuleShape :=
  ([.congruence (node "R16Lex" [.fvar "name", word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]) (node "R16OrderIs" [R.order .eq])],
    node "ErAsBoolThen" [R.order .gt, .fvar "name"],
    node "ErBoolViewIs" [node "ErBoolFalse"])

def properList : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 5]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErProperListRanked" [.fvar "order", .fvar "value"]) (.fvar "answer")],
    node "ErProperList" [.fvar "value"],
    .fvar "answer")

def properListRankedLt : RuleShape :=
  ([], node "ErProperListRanked" [R.order .lt, .fvar "value"], node "ErDecisionIs" [node "ErNo"])

def properListRankedEq : RuleShape :=
  ([], node "ErProperListRanked" [R.order .eq, .fvar "value"], node "ErDecisionIs" [node "ErYes"])

def properListRankedGt : RuleShape :=
  ([.congruence (node "ErProperList" [.fvar "tail"]) (.fvar "answer")],
    node "ErProperListRanked" [R.order .gt, node "ErCons" [.fvar "head", .fvar "tail"]],
    .fvar "answer")

def closureArity : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 2]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErClosureArityRanked" [.fvar "order", .fvar "value", .fvar "digits"]) (.fvar "answer")],
    node "ErClosureArity" [.fvar "value", .fvar "digits"],
    .fvar "answer")

def closureArityRankedLt : RuleShape :=
  ([], node "ErClosureArityRanked" [R.order .lt, .fvar "value", .fvar "digits"], node "ErDecisionIs" [node "ErNo"])

def closureArityRankedGt : RuleShape :=
  ([], node "ErClosureArityRanked" [R.order .gt, .fvar "value", .fvar "digits"], node "ErDecisionIs" [node "ErNo"])

def closureArityRankedEq : RuleShape :=
  ([.congruence (node "ErCountOf" [.fvar "arity"]) (node "R16CountIs" [.fvar "count"]),
    .congruence (node "R16OfCount" [.fvar "count"]) (node "R16WordIs" [.fvar "expected"]),
    .congruence (node "R16Lex" [.fvar "expected", .fvar "digits"]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (.fvar "answer")],
    node "ErClosureArityRanked" [
      R.order .eq,
      node "ErClosure" [.fvar "arity", .fvar "function", .fvar "captured"],
      .fvar "digits"],
    .fvar "answer")

def primitiveAdd : RuleShape :=
  ([.congruence (node "ErIntegerAdd" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErAdd",
      node "ErValuesCons" [
        node "ErInteger" [.fvar "sign", .fvar "digits"],
        node "ErValuesCons" [node "ErInteger" [.fvar "otherSign", .fvar "other"], node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveSubtract : RuleShape :=
  ([.congruence (node "ErIntegerSubtract" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErSubtract",
      node "ErValuesCons" [
        node "ErInteger" [.fvar "sign", .fvar "digits"],
        node "ErValuesCons" [node "ErInteger" [.fvar "otherSign", .fvar "other"], node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveMultiply : RuleShape :=
  ([.congruence (node "ErIntegerMultiply" [.fvar "sign", .fvar "digits", .fvar "otherSign", .fvar "other"])
    (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErMultiply",
      node "ErValuesCons" [
        node "ErInteger" [.fvar "sign", .fvar "digits"],
        node "ErValuesCons" [node "ErInteger" [.fvar "otherSign", .fvar "other"], node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveDivide : RuleShape :=
  ([.congruence (node "ErIntegerDivide" [
    .fvar "sign",
    .fvar "digits",
    .fvar "otherSign",
    vector [.fvar "divisor"] (some "rest")])
    (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErDivide",
      node "ErValuesCons" [
        node "ErInteger" [.fvar "sign", .fvar "digits"],
        node "ErValuesCons" [
          node "ErInteger" [.fvar "otherSign", vector [.fvar "divisor"] (some "rest")],
          node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveRemainder : RuleShape :=
  ([.congruence (node "ErIntegerRemainder" [
    .fvar "sign",
    .fvar "digits",
    .fvar "otherSign",
    vector [.fvar "divisor"] (some "rest")])
    (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErRemainder",
      node "ErValuesCons" [
        node "ErInteger" [.fvar "sign", .fvar "digits"],
        node "ErValuesCons" [
          node "ErInteger" [.fvar "otherSign", vector [.fvar "divisor"] (some "rest")],
          node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveNegate : RuleShape :=
  ([.congruence (node "ErIntegerNegate" [.fvar "sign", .fvar "digits"]) (node "ErValueIs" [.fvar "value"])],
    node "ErApplyPrimitive" [
      node "ErNegate",
      node "ErValuesCons" [node "ErInteger" [.fvar "sign", .fvar "digits"], node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "value"]])

def primitiveEqual : RuleShape :=
  ([.congruence (node "ErSameData" [.fvar "left", .fvar "right"]) (node "ErSameIs" [.fvar "result"]),
    .congruence (node "ErEquality" [node "ErYes", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErEqual",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveDifferent : RuleShape :=
  ([.congruence (node "ErSameData" [.fvar "left", .fvar "right"]) (node "ErSameIs" [.fvar "result"]),
    .congruence (node "ErEquality" [node "ErNo", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErDifferent",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def equalityYesYes : RuleShape :=
  ([], node "ErEquality" [node "ErYes", node "ErSameAs" [node "ErYes"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def equalityYesNo : RuleShape :=
  ([], node "ErEquality" [node "ErYes", node "ErSameAs" [node "ErNo"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def equalityNoYes : RuleShape :=
  ([], node "ErEquality" [node "ErNo", node "ErSameAs" [node "ErYes"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def equalityNoNo : RuleShape :=
  ([], node "ErEquality" [node "ErNo", node "ErSameAs" [node "ErNo"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def equalityProfile : RuleShape :=
  ([], node "ErEquality" [.fvar "polarity", node "ErSameProfileRequired" [.fvar "left", .fvar "right"]],
    node "ErPrimitiveIs" [node "ErPrimitiveProfileRequired" [.fvar "left", .fvar "right"]])

def primitiveLess : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "left", .fvar "right"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErOrdering" [node "ErLess", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErLess",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveLessEqual : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "left", .fvar "right"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErOrdering" [node "ErLessEqual", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErLessEqual",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveGreater : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "left", .fvar "right"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErOrdering" [node "ErGreater", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErGreater",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveGreaterEqual : RuleShape :=
  ([.congruence (node "ErCompareData" [.fvar "left", .fvar "right"]) (node "ErCompareIs" [.fvar "result"]),
    .congruence (node "ErOrdering" [node "ErGreaterEqual", .fvar "result"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErGreaterEqual",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def orderingLessLt : RuleShape :=
  ([], node "ErOrdering" [node "ErLess", node "ErCompared" [R.order .lt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingLessEq : RuleShape :=
  ([], node "ErOrdering" [node "ErLess", node "ErCompared" [R.order .eq]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingLessGt : RuleShape :=
  ([], node "ErOrdering" [node "ErLess", node "ErCompared" [R.order .gt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingLessEqualLt : RuleShape :=
  ([], node "ErOrdering" [node "ErLessEqual", node "ErCompared" [R.order .lt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingLessEqualEq : RuleShape :=
  ([], node "ErOrdering" [node "ErLessEqual", node "ErCompared" [R.order .eq]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingLessEqualGt : RuleShape :=
  ([], node "ErOrdering" [node "ErLessEqual", node "ErCompared" [R.order .gt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingGreaterLt : RuleShape :=
  ([], node "ErOrdering" [node "ErGreater", node "ErCompared" [R.order .lt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingGreaterEq : RuleShape :=
  ([], node "ErOrdering" [node "ErGreater", node "ErCompared" [R.order .eq]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingGreaterGt : RuleShape :=
  ([], node "ErOrdering" [node "ErGreater", node "ErCompared" [R.order .gt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingGreaterEqualLt : RuleShape :=
  ([], node "ErOrdering" [node "ErGreaterEqual", node "ErCompared" [R.order .lt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def orderingGreaterEqualEq : RuleShape :=
  ([], node "ErOrdering" [node "ErGreaterEqual", node "ErCompared" [R.order .eq]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingGreaterEqualGt : RuleShape :=
  ([], node "ErOrdering" [node "ErGreaterEqual", node "ErCompared" [R.order .gt]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def orderingProfile : RuleShape :=
  ([], node "ErOrdering" [.fvar "operator", node "ErCompareProfileRequired" [.fvar "left", .fvar "right"]],
    node "ErPrimitiveIs" [node "ErPrimitiveProfileRequired" [.fvar "left", .fvar "right"]])

def primitiveIsInteger : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 0]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsInteger", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsAtom : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 1]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsAtom", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsFunction : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 2]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsFunction", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsPid : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 3]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsPid", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsTuple : RuleShape :=
  ([.congruence (node "ErRank" [.fvar "value"]) (node "R16CountIs" [.fvar "rank"]),
    .congruence (node "R16CountCompare" [.fvar "rank", R.count 4]) (node "R16OrderIs" [.fvar "order"]),
    .congruence (node "ErIsEq" [.fvar "order"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsTuple", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsList : RuleShape :=
  ([.congruence (node "ErProperList" [.fvar "value"]) (node "ErDecisionIs" [.fvar "proper"]),
    .congruence (node "ErBooleanOf" [.fvar "proper"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [node "ErIsList", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveIsFunctionArity : RuleShape :=
  ([.congruence (node "ErClosureArity" [.fvar "value", .fvar "digits"]) (node "ErDecisionIs" [.fvar "same"]),
    .congruence (node "ErBooleanOf" [.fvar "same"]) (node "ErValueIs" [.fvar "answer"])],
    node "ErApplyPrimitive" [
      node "ErIsFunctionArity",
      node "ErValuesCons" [
        .fvar "value",
        node "ErValuesCons" [node "ErInteger" [node "ErNonnegative", .fvar "digits"], node "ErValuesNil"]]],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [.fvar "answer"]])

def primitiveAnd : RuleShape :=
  ([.congruence (node "ErAsBool" [.fvar "left"]) (node "ErBoolViewIs" [.fvar "first"]),
    .congruence (node "ErAsBool" [.fvar "right"]) (node "ErBoolViewIs" [.fvar "second"]),
    .congruence (node "ErBoolOperation" [node "ErAnd", .fvar "first", .fvar "second"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErAnd",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveOr : RuleShape :=
  ([.congruence (node "ErAsBool" [.fvar "left"]) (node "ErBoolViewIs" [.fvar "first"]),
    .congruence (node "ErAsBool" [.fvar "right"]) (node "ErBoolViewIs" [.fvar "second"]),
    .congruence (node "ErBoolOperation" [node "ErOr", .fvar "first", .fvar "second"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErOr",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def primitiveXor : RuleShape :=
  ([.congruence (node "ErAsBool" [.fvar "left"]) (node "ErBoolViewIs" [.fvar "first"]),
    .congruence (node "ErAsBool" [.fvar "right"]) (node "ErBoolViewIs" [.fvar "second"]),
    .congruence (node "ErBoolOperation" [node "ErXor", .fvar "first", .fvar "second"]) (.fvar "answer")],
    node "ErApplyPrimitive" [
      node "ErXor",
      node "ErValuesCons" [.fvar "left", node "ErValuesCons" [.fvar "right", node "ErValuesNil"]]],
    .fvar "answer")

def boolOperationAndTrueTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErAnd", node "ErBoolTrue", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationAndTrueFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErAnd", node "ErBoolTrue", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolOperationAndFalseTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErAnd", node "ErBoolFalse", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolOperationAndFalseFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErAnd", node "ErBoolFalse", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolOperationOrTrueTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErOr", node "ErBoolTrue", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationOrTrueFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErOr", node "ErBoolTrue", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationOrFalseTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErOr", node "ErBoolFalse", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationOrFalseFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErOr", node "ErBoolFalse", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolOperationXorTrueTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErXor", node "ErBoolTrue", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolOperationXorTrueFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErXor", node "ErBoolTrue", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationXorFalseTrue : RuleShape :=
  ([], node "ErBoolOperation" [node "ErXor", node "ErBoolFalse", node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

def boolOperationXorFalseFalse : RuleShape :=
  ([], node "ErBoolOperation" [node "ErXor", node "ErBoolFalse", node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def primitiveNot : RuleShape :=
  ([.congruence (node "ErAsBool" [.fvar "value"]) (node "ErBoolViewIs" [.fvar "view"]),
    .congruence (node "ErBoolNot" [.fvar "view"]) (.fvar "answer")],
    node "ErApplyPrimitive" [node "ErNot", node "ErValuesCons" [.fvar "value", node "ErValuesNil"]],
    .fvar "answer")

def boolNotTrue : RuleShape :=
  ([], node "ErBoolNot" [node "ErBoolTrue"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [6, 6, 6, 1, 6, 12, 7, 3, 6, 5]]]])

def boolNotFalse : RuleShape :=
  ([], node "ErBoolNot" [node "ErBoolFalse"],
    node "ErPrimitiveIs" [node "ErPrimitiveValue" [node "ErAtom" [word [7, 4, 7, 2, 7, 5, 6, 5]]]])

end RuleShape

open RuleShape in
/-- The module's own rules, in order; the loaded language lists them after those of `Radix16Arithmetic.module`. -/
def ruleShapes : List RuleShape :=
  [rankInteger, rankAtom, rankClosure, rankPid, rankTuple, rankNil, rankCons, valuesLengthNil, valuesLengthCons,
    countOfZero, countOfSucc, isEqEq, isEqLt, isEqGt, booleanOfYes, booleanOfNo, makeIntegerZero, makeIntegerMore,
    integerAddNonnegative, integerAddNegative, integerAddNonnegativeNegative, integerAddNegativeNonnegative,
    integerDifferenceGt, integerDifferenceLt, integerDifferenceEq, integerNegateZero, integerNegateNonnegative,
    integerNegateNegative, integerSubtract, integerMultiplyNonnegativeNonnegative, integerMultiplyNonnegativeNegative,
    integerMultiplyNegativeNonnegative, integerMultiplyNegativeNegative, integerDivideNonnegativeNonnegative,
    integerDivideNonnegativeNegative, integerDivideNegativeNonnegative, integerDivideNegativeNegative, integerRemainder,
    integerCompareNonnegative, integerCompareNegative, integerCompareNonnegativeNegative,
    integerCompareNegativeNonnegative, compareData, compareRankedLt, compareRankedGt, compareRankedEq,
    compareKindInteger, compareKindAtom, compareKindPid, comparePidsEq, comparePidsLt, comparePidsGt,
    compareKindClosure, compareIdenticalYes, compareIdenticalNo, compareKindTuple, compareTuplesEq, compareTuplesLt,
    compareTuplesGt, compareKindNil, compareKindCons, compareConsThenEq, compareConsThenLt, compareConsThenGt,
    compareConsThenProfile, compareFieldsEmpty, compareFieldsShorter, compareFieldsLonger, compareFieldsMore,
    compareFieldsThenEq, compareFieldsThenLt, compareFieldsThenGt, compareFieldsThenProfile, sameData, sameRankedLt,
    sameRankedGt, sameRankedEq, sameKindInteger, sameKindAtom, sameKindPid, sameKindClosure, sameIdenticalYes,
    sameIdenticalNo, sameKindTuple, sameKindNil, sameKindCons, sameBothNoFirst, sameBothNoSecond, sameBothYes,
    sameBothProfileFirst, sameBothProfileSecond, sameBothProfileBoth, sameFieldsEmpty, sameFieldsShorter,
    sameFieldsLonger, sameFieldsMore, identical, identicalRankedLt, identicalRankedGt, identicalRankedEq,
    identicalKindInteger, identicalKindAtom, identicalKindPid, identicalKindNil, identicalKindCons, identicalKindTuple,
    identicalKindClosure, identicalFunctionLambda, identicalFunctionRecursive, identicalFunctionLambdaRecursive,
    identicalFunctionRecursiveLambda, identicalFieldsEmpty, identicalFieldsShorter, identicalFieldsLonger,
    identicalFieldsMore, identicalEnvironmentEmpty, identicalEnvironmentShorter, identicalEnvironmentLonger,
    identicalEnvironmentMore, decisionBothYes, decisionBothNoFirst, decisionBothNoSecond, asBoolAtom, asBoolThenEq,
    asBoolThenLt, asBoolThenGt, properList, properListRankedLt, properListRankedEq, properListRankedGt, closureArity,
    closureArityRankedLt, closureArityRankedGt, closureArityRankedEq, primitiveAdd, primitiveSubtract,
    primitiveMultiply, primitiveDivide, primitiveRemainder, primitiveNegate, primitiveEqual, primitiveDifferent,
    equalityYesYes, equalityYesNo, equalityNoYes, equalityNoNo, equalityProfile, primitiveLess, primitiveLessEqual,
    primitiveGreater, primitiveGreaterEqual, orderingLessLt, orderingLessEq, orderingLessGt, orderingLessEqualLt,
    orderingLessEqualEq, orderingLessEqualGt, orderingGreaterLt, orderingGreaterEq, orderingGreaterGt,
    orderingGreaterEqualLt, orderingGreaterEqualEq, orderingGreaterEqualGt, orderingProfile, primitiveIsInteger,
    primitiveIsAtom, primitiveIsFunction, primitiveIsPid, primitiveIsTuple, primitiveIsList, primitiveIsFunctionArity,
    primitiveAnd, primitiveOr, primitiveXor, boolOperationAndTrueTrue, boolOperationAndTrueFalse,
    boolOperationAndFalseTrue, boolOperationAndFalseFalse, boolOperationOrTrueTrue, boolOperationOrTrueFalse,
    boolOperationOrFalseTrue, boolOperationOrFalseFalse, boolOperationXorTrueTrue, boolOperationXorTrueFalse,
    boolOperationXorFalseTrue, boolOperationXorFalseFalse, primitiveNot, boolNotTrue, boolNotFalse]

theorem ruleShapes_exact : language.rewrites.map RuleShape.of = Radix16Arithmetic.ruleShapes ++ ruleShapes := by
  decide +kernel

theorem language_admissible : language.rewrites.all Admissible = true := by decide +kernel

/-! ## Instances of the schemas -/

theorem trueWord_eq : trueWord = [7, 4, 7, 2, 7, 5, 6, 5] := by decide +kernel

theorem falseWord_eq : falseWord = [6, 6, 6, 1, 6, 12, 7, 3, 6, 5] := by decide +kernel

/-- The atoms `true` and `false`, as the module spells them. -/
theorem value_boolean (b : Bool) :
    value (boolean b) = atomTerm (word (if b then [7, 4, 7, 2, 7, 5, 6, 5] else [6, 6, 6, 1, 6, 12, 7, 3, 6, 5])) := by
  cases b <;> decide +kernel

/-- Compute the instances, metavariables and lookups of a rule shape's schemas. -/
local macro "instantiate " shape:ident loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [$shape:ident, RestsSettled, TargetSettled, InstanceSteps, Settled, BagSettled, vectorRests,
    vectorRestsList, bagRests, bagRestsList, applyBindings, applyBindings_count, applyBindings_nibble,
    applyBindings_order, applyBindings_successor, successor_count, vectorRests_count, bagRests_count,
    vectorRests_nibble, bagRests_nibble, vectorRests_order, bagRests_order, vectorRests_successor,
    bagRests_successor, node, vector, word, trueWord_eq, falseWord_eq, value_boolean, Radix16Arithmetic.countIs,
    Radix16Arithmetic.wordIs, Radix16Arithmetic.orderIs, Radix16Arithmetic.divIs, Radix16Arithmetic.addQ,
    Radix16Arithmetic.subQ, Radix16Arithmetic.mulQ, Radix16Arithmetic.divModQ, Radix16Arithmetic.compareQ,
    Radix16Arithmetic.lexQ, Radix16Arithmetic.countCompareQ, Radix16Arithmetic.ofCountQ, decision, boolView,
    compared, compareProfile, sameAs, sameProfile, primitiveValue, primitiveProfile, integerTerm, atomTerm, pidTerm,
    closureTerm, tupleTerm, nilTerm, consTerm, valuesNil, valuesCons, valueList, valueIs, decisionIs, boolViewIs,
    compareIs, sameIs, primitiveIs, rankQ, valuesLengthQ, countOfQ, isEqQ, booleanOfQ, makeIntegerQ, integerAddQ,
    integerDifferenceQ, integerNegateQ, integerSubtractQ, integerMultiplyQ, integerDivideQ, integerRemainderQ,
    integerCompareQ, compareDataQ, compareRankedQ, compareKindQ, comparePidsQ, compareTuplesQ, compareConsThenQ,
    compareFieldsQ, compareFieldsThenQ, sameDataQ, sameRankedQ, sameKindQ, sameBothQ, compareIdenticalQ,
    sameIdenticalQ, identicalQ, identicalRankedQ, identicalKindQ, identicalFunctionQ, identicalFieldsQ,
    identicalEnvironmentQ, decisionBothQ, sameFieldsQ, asBoolQ, asBoolThenQ, properListQ, properListRankedQ,
    closureArityQ, closureArityRankedQ, applyQ, equalityQ, orderingQ, boolOperationQ, boolNotQ, sign, primitive,
    integer, number, holds, boolOperation] $[$loc]?)

/-- Fire the rule `shape`, authored by `authors`, at `valuation`; its premise instances are hypotheses. -/
local macro "fire " authors:ident shape:ident " at " valuation:term : tactic => `(tactic|
  exact step_of_authors ($authors $shape (List.mem_append_right _ (by simp [ruleShapes])))
    (valuation := $valuation) (by instantiate $shape) (by instantiate $shape)
    (by instantiate $shape at *; all_goals (and_intros <;> assumption))
    (by instantiate $shape) (by instantiate $shape))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
/-- **A language authoring the module's rules and those of the arithmetic is closed under them**, read at the
encoded terms, for every base evaluator. -/
theorem rules_of_authors {lang : LanguageDef.Source}
    (authors : ∀ shape ∈ Radix16Arithmetic.ruleShapes ++ ruleShapes, Authors lang shape)
    (base : BasePremiseEvaluator) : Rules (Step base lang) where
  toRules := Radix16Arithmetic.rules_of_authors (fun shape member => authors shape (List.mem_append_left _ member))
    base
  rankInteger s d := by fire authors RuleShape.rankInteger at [("sign", s), ("digits", d)]
  rankAtom w := by fire authors RuleShape.rankAtom at [("name", w)]
  rankClosure a f c := by
    fire authors RuleShape.rankClosure at [("arity", a), ("function", f), ("captured", c)]
  rankPid w := by fire authors RuleShape.rankPid at [("digits", w)]
  rankTuple fields := by fire authors RuleShape.rankTuple at [("fields", fields)]
  rankNil := by fire authors RuleShape.rankNil at []
  rankCons h t := by fire authors RuleShape.rankCons at [("head", h), ("tail", t)]
  valuesLengthNil := by fire authors RuleShape.valuesLengthNil at []
  valuesLengthCons h t n tail := by
    fire authors RuleShape.valuesLengthCons at [("head", h), ("tail", t), ("count", R.count n)]
  countOfZero := by fire authors RuleShape.countOfZero at []
  countOfSucc c n counted := by fire authors RuleShape.countOfSucc at [("count", c), ("value", R.count n)]
  isEq o := by
    cases o with
    | lt => fire authors RuleShape.isEqLt at []
    | eq => fire authors RuleShape.isEqEq at []
    | gt => fire authors RuleShape.isEqGt at []
  booleanOf b := by
    cases b with
    | true => fire authors RuleShape.booleanOfYes at []
    | false => fire authors RuleShape.booleanOfNo at []
  makeIntegerZero s := by fire authors RuleShape.makeIntegerZero at [("sign", s)]
  makeIntegerMore s d ds := by
    fire authors RuleShape.makeIntegerMore at [("sign", s), ("digit", nibble d), ("rest", word ds)]
  integerAddSame b d e f sum := by
    cases b with
    | false =>
        fire authors RuleShape.integerAddNonnegative at [("left", word d), ("right", word e), ("sum", word f)]
    | true =>
        fire authors RuleShape.integerAddNegative at [("left", word d), ("right", word e), ("sum", word f)]
  integerAddMixed b d e o answer compared difference := by
    cases b with
    | false =>
        fire authors RuleShape.integerAddNonnegativeNegative at [("left", word d), ("right", word e),
          ("order", R.order o), ("answer", answer)]
    | true =>
        fire authors RuleShape.integerAddNegativeNonnegative at [("left", word d), ("right", word e),
          ("order", R.order o), ("answer", answer)]
  integerDifferenceGt s d t e f rest := by
    fire authors RuleShape.integerDifferenceGt at [("leftSign", s), ("left", word d), ("rightSign", t),
      ("right", word e), ("rest", word f)]
  integerDifferenceLt s d t e f rest := by
    fire authors RuleShape.integerDifferenceLt at [("leftSign", s), ("left", word d), ("rightSign", t),
      ("right", word e), ("rest", word f)]
  integerDifferenceEq s d t e := by
    fire authors RuleShape.integerDifferenceEq at [("leftSign", s), ("left", d), ("rightSign", t), ("right", e)]
  integerNegateZero s := by fire authors RuleShape.integerNegateZero at [("sign", s)]
  integerNegateMore b d ds := by
    cases b with
    | false => fire authors RuleShape.integerNegateNonnegative at [("digit", nibble d), ("rest", word ds)]
    | true => fire authors RuleShape.integerNegateNegative at [("digit", nibble d), ("rest", word ds)]
  integerSubtract s d t e u f answer negated sum := by
    fire authors RuleShape.integerSubtract at [("leftSign", s), ("left", d), ("rightSign", t), ("right", e),
      ("negatedSign", u), ("negated", f), ("answer", answer)]
  integerMultiply a b d e f answer product made := by
    cases a <;> cases b
    · fire authors RuleShape.integerMultiplyNonnegativeNonnegative at [("left", word d), ("right", word e),
        ("product", word f), ("answer", answer)]
    · fire authors RuleShape.integerMultiplyNonnegativeNegative at [("left", word d), ("right", word e),
        ("product", word f), ("answer", answer)]
    · fire authors RuleShape.integerMultiplyNegativeNonnegative at [("left", word d), ("right", word e),
        ("product", word f), ("answer", answer)]
    · fire authors RuleShape.integerMultiplyNegativeNegative at [("left", word d), ("right", word e),
        ("product", word f), ("answer", answer)]
  integerDivide a b d e q m answer divided made := by
    cases a <;> cases b
    · fire authors RuleShape.integerDivideNonnegativeNonnegative at [("left", word d), ("right", word e),
        ("quotient", word q), ("remainder", word m), ("answer", answer)]
    · fire authors RuleShape.integerDivideNonnegativeNegative at [("left", word d), ("right", word e),
        ("quotient", word q), ("remainder", word m), ("answer", answer)]
    · fire authors RuleShape.integerDivideNegativeNonnegative at [("left", word d), ("right", word e),
        ("quotient", word q), ("remainder", word m), ("answer", answer)]
    · fire authors RuleShape.integerDivideNegativeNegative at [("left", word d), ("right", word e),
        ("quotient", word q), ("remainder", word m), ("answer", answer)]
  integerRemainder s t d e q m answer divided made := by
    fire authors RuleShape.integerRemainder at [("leftSign", s), ("left", word d), ("rightSign", t),
      ("right", word e), ("quotient", word q), ("remainder", word m), ("answer", answer)]
  integerCompareNonnegative d e answer compared := by
    fire authors RuleShape.integerCompareNonnegative at [("left", word d), ("right", word e), ("answer", answer)]
  integerCompareNegative d e answer compared := by
    fire authors RuleShape.integerCompareNegative at [("left", word d), ("right", word e), ("answer", answer)]
  integerCompareMixed b d e := by
    cases b with
    | false => fire authors RuleShape.integerCompareNonnegativeNegative at [("left", d), ("right", e)]
    | true => fire authors RuleShape.integerCompareNegativeNonnegative at [("left", d), ("right", e)]
  compareData v w a b o answer ranked ranked' compared kind := by
    fire authors RuleShape.compareData at [("left", v), ("right", w),
      ("leftCount", R.count a), ("rightCount", R.count b), ("order", R.order o), ("answer", answer)]
  compareRankedApart o v w apart := by
    cases o with
    | lt => fire authors RuleShape.compareRankedLt at [("left", v), ("right", w)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.compareRankedGt at [("left", v), ("right", w)]
  compareRankedEq v w answer kind := by
    fire authors RuleShape.compareRankedEq at [("left", v), ("right", w), ("answer", answer)]
  compareKindInteger s d t e o compared := by
    fire authors RuleShape.compareKindInteger at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
      ("order", R.order o)]
  compareKindAtom d e o compared := by
    fire authors RuleShape.compareKindAtom at [("name", word d), ("other", word e), ("order", R.order o)]
  compareKindPid d e o answer compared pids := by
    fire authors RuleShape.compareKindPid at [("digits", word d), ("other", word e), ("order", R.order o),
      ("answer", answer)]
  comparePidsEq d e := by fire authors RuleShape.comparePidsEq at [("digits", d), ("other", e)]
  comparePidsApart o d e apart := by
    cases o with
    | lt => fire authors RuleShape.comparePidsLt at [("digits", d), ("other", e)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.comparePidsGt at [("digits", d), ("other", e)]
  compareKindClosure a f c b g e d answer same compared := by
    fire authors RuleShape.compareKindClosure at [("arity", a), ("function", f), ("captured", c),
      ("otherArity", b), ("other", g), ("environment", e), ("same", decision d), ("answer", answer)]
  compareIdenticalYes l r := by fire authors RuleShape.compareIdenticalYes at [("left", l), ("right", r)]
  compareIdenticalNo l r := by fire authors RuleShape.compareIdenticalNo at [("left", l), ("right", r)]
  compareKindTuple vs ws a b o answer length length' compared tuples := by
    fire authors RuleShape.compareKindTuple at [("fields", vs), ("others", ws),
      ("leftCount", R.count a), ("rightCount", R.count b), ("order", R.order o), ("answer", answer)]
  compareTuplesEq vs ws answer fields := by
    fire authors RuleShape.compareTuplesEq at [("fields", vs), ("others", ws), ("answer", answer)]
  compareTuplesApart o vs ws apart := by
    cases o with
    | lt => fire authors RuleShape.compareTuplesLt at [("fields", vs), ("others", ws)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.compareTuplesGt at [("fields", vs), ("others", ws)]
  compareKindNil := by fire authors RuleShape.compareKindNil at []
  compareKindCons h t k u x answer heads tails := by
    fire authors RuleShape.compareKindCons at [("head", h), ("tail", t), ("first", k), ("rest", u),
      ("result", x), ("answer", answer)]
  compareConsThenEq t u answer tails := by
    fire authors RuleShape.compareConsThenEq at [("tail", t), ("rest", u), ("answer", answer)]
  compareConsThenApart o t u apart := by
    cases o with
    | lt => fire authors RuleShape.compareConsThenLt at [("tail", t), ("rest", u)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.compareConsThenGt at [("tail", t), ("rest", u)]
  compareConsThenProfile l r t u := by
    fire authors RuleShape.compareConsThenProfile at [("left", l), ("right", r), ("tail", t), ("rest", u)]
  compareFieldsEmpty := by fire authors RuleShape.compareFieldsEmpty at []
  compareFieldsShorter f r := by fire authors RuleShape.compareFieldsShorter at [("first", f), ("rest", r)]
  compareFieldsLonger h t := by fire authors RuleShape.compareFieldsLonger at [("head", h), ("tail", t)]
  compareFieldsMore h t f r x answer heads tails := by
    fire authors RuleShape.compareFieldsMore at [("head", h), ("tail", t), ("first", f), ("rest", r),
      ("result", x), ("answer", answer)]
  compareFieldsThenEq t r answer tails := by
    fire authors RuleShape.compareFieldsThenEq at [("tail", t), ("rest", r), ("answer", answer)]
  compareFieldsThenApart o t r apart := by
    cases o with
    | lt => fire authors RuleShape.compareFieldsThenLt at [("tail", t), ("rest", r)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.compareFieldsThenGt at [("tail", t), ("rest", r)]
  compareFieldsThenProfile l r t u := by
    fire authors RuleShape.compareFieldsThenProfile at [("left", l), ("right", r), ("tail", t), ("rest", u)]
  sameData v w a b o answer ranked ranked' compared kind := by
    fire authors RuleShape.sameData at [("left", v), ("right", w),
      ("leftCount", R.count a), ("rightCount", R.count b), ("order", R.order o), ("answer", answer)]
  sameRankedApart o v w apart := by
    cases o with
    | lt => fire authors RuleShape.sameRankedLt at [("left", v), ("right", w)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.sameRankedGt at [("left", v), ("right", w)]
  sameRankedEq v w answer kind := by
    fire authors RuleShape.sameRankedEq at [("left", v), ("right", w), ("answer", answer)]
  sameKindInteger s d t e o compared decided := by
    fire authors RuleShape.sameKindInteger at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
      ("order", R.order o), ("same", decision (o == .eq))]
  sameKindAtom d e o compared decided := by
    fire authors RuleShape.sameKindAtom at [("digits", word d), ("other", word e), ("order", R.order o),
      ("same", decision (o == .eq))]
  sameKindPid d e o compared decided := by
    fire authors RuleShape.sameKindPid at [("digits", word d), ("other", word e), ("order", R.order o),
      ("same", decision (o == .eq))]
  sameKindClosure a f c b g e d answer same identical := by
    fire authors RuleShape.sameKindClosure at [("arity", a), ("function", f), ("captured", c),
      ("otherArity", b), ("other", g), ("environment", e), ("same", decision d), ("answer", answer)]
  sameIdenticalYes l r := by fire authors RuleShape.sameIdenticalYes at [("left", l), ("right", r)]
  sameIdenticalNo l r := by fire authors RuleShape.sameIdenticalNo at [("left", l), ("right", r)]
  sameKindTuple vs ws answer fields := by
    fire authors RuleShape.sameKindTuple at [("fields", vs), ("others", ws), ("answer", answer)]
  sameKindNil := by fire authors RuleShape.sameKindNil at []
  sameKindCons h t k u x y answer heads tails both := by
    fire authors RuleShape.sameKindCons at [("head", h), ("tail", t), ("first", k), ("rest", u), ("result", x),
      ("other", y), ("answer", answer)]
  sameBothNoFirst y := by fire authors RuleShape.sameBothNoFirst at [("second", y)]
  sameBothNoSecond x := by fire authors RuleShape.sameBothNoSecond at [("first", x)]
  sameBothYes := by fire authors RuleShape.sameBothYes at []
  sameBothProfileFirst l r := by fire authors RuleShape.sameBothProfileFirst at [("left", l), ("right", r)]
  sameBothProfileSecond l r := by fire authors RuleShape.sameBothProfileSecond at [("left", l), ("right", r)]
  sameBothProfileBoth l r l' r' := by
    fire authors RuleShape.sameBothProfileBoth at [("left", l), ("right", r), ("other", l'), ("another", r')]
  sameFieldsEmpty := by fire authors RuleShape.sameFieldsEmpty at []
  sameFieldsShorter f r := by fire authors RuleShape.sameFieldsShorter at [("first", f), ("rest", r)]
  sameFieldsLonger h t := by fire authors RuleShape.sameFieldsLonger at [("head", h), ("tail", t)]
  sameFieldsMore h t f r x y answer heads tails both := by
    fire authors RuleShape.sameFieldsMore at [("head", h), ("tail", t), ("first", f), ("rest", r),
      ("result", x), ("other", y), ("answer", answer)]
  identical v w a b o answer ranked ranked' compared kind := by
    fire authors RuleShape.identical at [("left", v), ("right", w),
      ("leftCount", R.count a), ("rightCount", R.count b), ("order", R.order o), ("answer", answer)]
  identicalRankedApart o v w apart := by
    cases o with
    | lt => fire authors RuleShape.identicalRankedLt at [("left", v), ("right", w)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.identicalRankedGt at [("left", v), ("right", w)]
  identicalRankedEq v w answer kind := by
    fire authors RuleShape.identicalRankedEq at [("left", v), ("right", w), ("answer", answer)]
  identicalKindInteger s d t e o answer compared decided := by
    fire authors RuleShape.identicalKindInteger at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
      ("order", R.order o), ("answer", answer)]
  identicalKindAtom d e o answer compared decided := by
    fire authors RuleShape.identicalKindAtom at [("digits", word d), ("other", word e), ("order", R.order o),
      ("answer", answer)]
  identicalKindPid d e o answer compared decided := by
    fire authors RuleShape.identicalKindPid at [("digits", word d), ("other", word e), ("order", R.order o),
      ("answer", answer)]
  identicalKindNil := by fire authors RuleShape.identicalKindNil at []
  identicalKindCons h t k u x y answer heads tails both := by
    fire authors RuleShape.identicalKindCons at [("head", h), ("tail", t), ("first", k), ("rest", u),
      ("same", decision x), ("other", decision y), ("answer", answer)]
  identicalKindTuple vs ws answer fields := by
    fire authors RuleShape.identicalKindTuple at [("fields", vs), ("others", ws), ("answer", answer)]
  identicalKindClosure a f c b g e n m o x y z xy answer arity arity' compared same functions environments
      both both' := by
    fire authors RuleShape.identicalKindClosure at [("arity", a), ("function", f), ("captured", c),
      ("otherArity", b), ("other", g), ("environment", e),
      ("leftCount", R.count n), ("rightCount", R.count m), ("order", R.order o), ("same", decision x),
      ("alike", decision y), ("kept", decision z), ("both", decision xy), ("answer", answer)]
  identicalFunctionLambda d e o answer compared decided := by
    fire authors RuleShape.identicalFunctionLambda at [("digits", word d), ("other", word e),
      ("order", R.order o), ("answer", answer)]
  identicalFunctionRecursive d e s s' o x n m p y answer compared same slot slot' slots alike both := by
    fire authors RuleShape.identicalFunctionRecursive at [("digits", word d), ("other", word e), ("slot", s),
      ("otherSlot", s'), ("order", R.order o), ("same", decision x),
      ("leftCount", R.count n), ("rightCount", R.count m), ("slotOrder", R.order p),
      ("alike", decision y), ("answer", answer)]
  identicalFunctionLambdaRecursive c g s := by
    fire authors RuleShape.identicalFunctionLambdaRecursive at [("code", c), ("group", g), ("slot", s)]
  identicalFunctionRecursiveLambda g s c := by
    fire authors RuleShape.identicalFunctionRecursiveLambda at [("group", g), ("slot", s), ("code", c)]
  identicalFieldsEmpty := by fire authors RuleShape.identicalFieldsEmpty at []
  identicalFieldsShorter f r := by fire authors RuleShape.identicalFieldsShorter at [("first", f), ("rest", r)]
  identicalFieldsLonger h t := by fire authors RuleShape.identicalFieldsLonger at [("head", h), ("tail", t)]
  identicalFieldsMore h t f r x y answer heads tails both := by
    fire authors RuleShape.identicalFieldsMore at [("head", h), ("tail", t), ("first", f), ("rest", r),
      ("same", decision x), ("other", decision y), ("answer", answer)]
  identicalEnvironmentEmpty := by fire authors RuleShape.identicalEnvironmentEmpty at []
  identicalEnvironmentShorter f r := by
    fire authors RuleShape.identicalEnvironmentShorter at [("first", f), ("rest", r)]
  identicalEnvironmentLonger h t := by
    fire authors RuleShape.identicalEnvironmentLonger at [("head", h), ("tail", t)]
  identicalEnvironmentMore h t f r x y answer heads tails both := by
    fire authors RuleShape.identicalEnvironmentMore at [("head", h), ("tail", t), ("first", f), ("rest", r),
      ("same", decision x), ("other", decision y), ("answer", answer)]
  decisionBothYes := by fire authors RuleShape.decisionBothYes at []
  decisionBothNoFirst y := by fire authors RuleShape.decisionBothNoFirst at [("second", decision y)]
  decisionBothNoSecond x := by fire authors RuleShape.decisionBothNoSecond at [("first", decision x)]
  asBoolAtom d o answer compared view := by
    fire authors RuleShape.asBoolAtom at [("name", word d), ("order", R.order o), ("answer", answer)]
  asBoolThenEq w := by fire authors RuleShape.asBoolThenEq at [("name", w)]
  asBoolThenApart o d apart compared := by
    cases o with
    | lt => fire authors RuleShape.asBoolThenLt at [("name", word d)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.asBoolThenGt at [("name", word d)]
  properList v r o answer ranked compared proper := by
    fire authors RuleShape.properList at [("value", v), ("rank", R.count r), ("order", R.order o),
      ("answer", answer)]
  properListRankedLt v := by fire authors RuleShape.properListRankedLt at [("value", v)]
  properListRankedEq v := by fire authors RuleShape.properListRankedEq at [("value", v)]
  properListRankedGt h t answer proper := by
    fire authors RuleShape.properListRankedGt at [("head", h), ("tail", t), ("answer", answer)]
  closureArity v d r o answer ranked compared arity := by
    fire authors RuleShape.closureArity at [("value", v), ("digits", d), ("rank", R.count r),
      ("order", R.order o), ("answer", answer)]
  closureArityRankedApart o v d apart := by
    cases o with
    | lt => fire authors RuleShape.closureArityRankedLt at [("value", v), ("digits", d)]
    | eq => exact absurd rfl apart
    | gt => fire authors RuleShape.closureArityRankedGt at [("value", v), ("digits", d)]
  closureArityRankedEq c f e ds n w o counted expected compared decided := by
    fire authors RuleShape.closureArityRankedEq at [("arity", c), ("function", f), ("captured", e),
      ("digits", word ds), ("count", R.count n), ("expected", word w), ("order", R.order o),
      ("answer", decisionIs (o == .eq))]
  applyArithmetic op s d t e v operator computed := by
    rcases operator with rfl | rfl | rfl
    · fire authors RuleShape.primitiveAdd at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
        ("value", v)]
    · fire authors RuleShape.primitiveSubtract at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
        ("value", v)]
    · fire authors RuleShape.primitiveMultiply at [("sign", s), ("digits", d), ("otherSign", t), ("other", e),
        ("value", v)]
  applyDivision op s d t y ys v operator computed := by
    rcases operator with rfl | rfl
    · fire authors RuleShape.primitiveDivide at [("sign", s), ("digits", d), ("otherSign", t),
        ("divisor", nibble y), ("rest", word ys), ("value", v)]
    · fire authors RuleShape.primitiveRemainder at [("sign", s), ("digits", d), ("otherSign", t),
        ("divisor", nibble y), ("rest", word ys), ("value", v)]
  applyNegate s d v negated := by
    fire authors RuleShape.primitiveNegate at [("sign", s), ("digits", d), ("value", v)]
  applyEquality op polarity l r x answer operator same equal := by
    rcases operator with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fire authors RuleShape.primitiveEqual at [("left", l), ("right", r), ("result", x), ("answer", answer)]
    · fire authors RuleShape.primitiveDifferent at [("left", l), ("right", r), ("result", x),
        ("answer", answer)]
  equality polarity b := by
    cases polarity <;> cases b
    · fire authors RuleShape.equalityNoNo at []
    · fire authors RuleShape.equalityNoYes at []
    · fire authors RuleShape.equalityYesNo at []
    · fire authors RuleShape.equalityYesYes at []
  equalityProfile polarity l r := by
    fire authors RuleShape.equalityProfile at [("polarity", decision polarity), ("left", l), ("right", r)]
  applyOrder op l r x answer operator compared ordered := by
    rcases operator with rfl | rfl | rfl | rfl
    · fire authors RuleShape.primitiveLess at [("left", l), ("right", r), ("result", x), ("answer", answer)]
    · fire authors RuleShape.primitiveLessEqual at [("left", l), ("right", r), ("result", x),
        ("answer", answer)]
    · fire authors RuleShape.primitiveGreater at [("left", l), ("right", r), ("result", x), ("answer", answer)]
    · fire authors RuleShape.primitiveGreaterEqual at [("left", l), ("right", r), ("result", x),
        ("answer", answer)]
  ordering op o operator := by
    rcases operator with rfl | rfl | rfl | rfl <;> cases o
    · fire authors RuleShape.orderingLessLt at []
    · fire authors RuleShape.orderingLessEq at []
    · fire authors RuleShape.orderingLessGt at []
    · fire authors RuleShape.orderingLessEqualLt at []
    · fire authors RuleShape.orderingLessEqualEq at []
    · fire authors RuleShape.orderingLessEqualGt at []
    · fire authors RuleShape.orderingGreaterLt at []
    · fire authors RuleShape.orderingGreaterEq at []
    · fire authors RuleShape.orderingGreaterGt at []
    · fire authors RuleShape.orderingGreaterEqualLt at []
    · fire authors RuleShape.orderingGreaterEqualEq at []
    · fire authors RuleShape.orderingGreaterEqualGt at []
  orderingProfile op l r _ := by
    fire authors RuleShape.orderingProfile at [("operator", primitive op), ("left", l), ("right", r)]
  applyTest op k v r o test ranked compared decided named := by
    rcases test with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fire authors RuleShape.primitiveIsInteger at [("value", v), ("rank", R.count r), ("order", R.order o),
        ("same", decision (o == .eq)), ("answer", value (boolean (o == .eq)))]
    · fire authors RuleShape.primitiveIsAtom at [("value", v), ("rank", R.count r), ("order", R.order o),
        ("same", decision (o == .eq)), ("answer", value (boolean (o == .eq)))]
    · fire authors RuleShape.primitiveIsFunction at [("value", v), ("rank", R.count r), ("order", R.order o),
        ("same", decision (o == .eq)), ("answer", value (boolean (o == .eq)))]
    · fire authors RuleShape.primitiveIsPid at [("value", v), ("rank", R.count r), ("order", R.order o),
        ("same", decision (o == .eq)), ("answer", value (boolean (o == .eq)))]
    · fire authors RuleShape.primitiveIsTuple at [("value", v), ("rank", R.count r), ("order", R.order o),
        ("same", decision (o == .eq)), ("answer", value (boolean (o == .eq)))]
  applyIsList v b proper named := by
    fire authors RuleShape.primitiveIsList at [("value", v), ("proper", decision b),
      ("answer", value (boolean b))]
  applyIsFunctionArity v ds b arity named := by
    fire authors RuleShape.primitiveIsFunctionArity at [("value", v), ("digits", word ds), ("same", decision b),
      ("answer", value (boolean b))]
  applyBoolean op l r x y answer operator left right operated := by
    rcases operator with rfl | rfl | rfl
    · fire authors RuleShape.primitiveAnd at [("left", l), ("right", r), ("first", boolView x),
        ("second", boolView y), ("answer", answer)]
    · fire authors RuleShape.primitiveOr at [("left", l), ("right", r), ("first", boolView x),
        ("second", boolView y), ("answer", answer)]
    · fire authors RuleShape.primitiveXor at [("left", l), ("right", r), ("first", boolView x),
        ("second", boolView y), ("answer", answer)]
  boolOperationTable op x y operator := by
    rcases operator with rfl | rfl | rfl <;> cases x <;> cases y
    · fire authors RuleShape.boolOperationAndFalseFalse at []
    · fire authors RuleShape.boolOperationAndFalseTrue at []
    · fire authors RuleShape.boolOperationAndTrueFalse at []
    · fire authors RuleShape.boolOperationAndTrueTrue at []
    · fire authors RuleShape.boolOperationOrFalseFalse at []
    · fire authors RuleShape.boolOperationOrFalseTrue at []
    · fire authors RuleShape.boolOperationOrTrueFalse at []
    · fire authors RuleShape.boolOperationOrTrueTrue at []
    · fire authors RuleShape.boolOperationXorFalseFalse at []
    · fire authors RuleShape.boolOperationXorFalseTrue at []
    · fire authors RuleShape.boolOperationXorTrueFalse at []
    · fire authors RuleShape.boolOperationXorTrueTrue at []
  applyNot v x answer view negated := by
    fire authors RuleShape.primitiveNot at [("value", v), ("view", boolView x), ("answer", answer)]
  boolNot x := by
    cases x with
    | true => fire authors RuleShape.boolNotTrue at []
    | false => fire authors RuleShape.boolNotFalse at []

/-- **The loaded module is closed under its rules**, read at the encoded terms, for every base evaluator. -/
theorem rules (base : BasePremiseEvaluator) : Rules (Step base language) :=
  rules_of_authors (fun _ member => authors_of_mem language_admissible (ruleShapes_exact ▸ member)) base

/-- The default one-step relation of the loaded language, `langReduces`, is closed under the rules. -/
theorem rules_langReduces : Rules (Mettapedia.OSLF.Framework.TypeSynthesis.langReduces language) :=
  rules (engineBasePremises Engine.RelationEnv.empty)

namespace Controls

/-- The loaded language adds integers in sign and magnitude: the answers of `Rules` hold of it. -/
example (base : BasePremiseEvaluator) (a b : Int) :
    Step base language (integerAddQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0)))
      (number b.natAbs)) (valueIs (integer (a + b))) :=
  integerAdd_answer (rules base) a b

/-- The language authors the arithmetic's rules too. -/
example : Authors language Radix16Arithmetic.RuleShape.countAddSucc :=
  authors_of_mem language_admissible
    (ruleShapes_exact ▸ List.mem_append_left _ (by simp [Radix16Arithmetic.ruleShapes]))

/-- The language authors no rule giving `nil` the rank of a tuple. -/
example : ¬ Authors language ([], node "ErRank" [node "ErNil"], node "R16CountIs" [R.count 4]) := by
  rintro ⟨rule, member, shaped, -⟩
  have listed : (([], node "ErRank" [node "ErNil"], node "R16CountIs" [R.count 4]) : RuleShape) ∈
      Radix16Arithmetic.ruleShapes ++ ruleShapes := by
    rw [← ruleShapes_exact]
    exact List.mem_map.mpr ⟨rule, member, shaped⟩
  revert listed
  decide +kernel

end Controls

end ErlangPrimitives
end Mettapedia.GSLT.LanguageDef.ModuleFormat
