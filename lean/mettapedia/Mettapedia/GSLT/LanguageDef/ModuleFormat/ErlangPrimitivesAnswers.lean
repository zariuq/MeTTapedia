module

public import Mettapedia.Languages.Erlang.TermEncoding
public import Mettapedia.Languages.Erlang.PatternProperties
import all Mettapedia.Languages.Erlang.Primitives

/-!
# The answers of the Erlang primitive judgments

`ErlangPrimitives.module` presents the sequential primitives of Core Erlang (`Primitive.eval`) as judgments over the
data of Erlang and radix-16 arithmetic. `Rules step` states that a step relation is closed under the module's rules,
each field one rule or one family of rules (the table of an operator over its finite arguments), together with the
rules of `Radix16Arithmetic.module` (`Radix16Arithmetic.Rules`). From it alone:

* integer arithmetic in sign and magnitude computes `+`, `-`, `*`, `Int.tdiv`, `Int.tmod` and negation
  (`integerAdd_answer`, …), and the integer order is `compare` (`integerCompare_answer`);
* the term order is `compareData` (`compareData_answer`), data equality is the primitives' `sameData`
  (`sameData_answer`), both with the answer that an identity profile is required where `Primitives.lean` returns that
  internal diagnostic; data equality reads closures by their structural identity (`identical_answer`) and combines the
  parts of compound data in no order;
* an application of a primitive answers the value `Primitive.eval` returns, or the profile diagnostic
  (`apply_answer`).

The rules each operation takes, of the module's 159: ranks 7, lengths 2, counts 2, order tests 3, booleans 2,
integers 26 (normal form 2, addition 7, negation 3, subtraction 1, multiplication 4, division 4, remainder 1, order 4;
the sign pairs of multiplication and division are tables of 4), term order 29, data equality 21, boolean views 4,
proper lists 4, function arities 4, and the applications 55 (of which the tables of the order operators are 12 and of
the boolean operators 12).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.TermEncoding (sign integer atom value values number primitive)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node word)
open Mettapedia.Languages.Erlang (rank)
open Mettapedia.Languages.Erlang (compareNat)
open Mettapedia.Languages.Erlang (compareInt)

namespace R
export Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (count order countIs wordIs orderIs divIs addQ subQ
  mulQ divModQ compareQ lexQ countCompareQ ofCountQ)
end R

/-! ## The terms -/

def decision (b : Bool) : Pattern := node (if b then "ErYes" else "ErNo")
def boolView (b : Bool) : Pattern := node (if b then "ErBoolTrue" else "ErBoolFalse")
def compared (o : Ordering) : Pattern := node "ErCompared" [R.order o]
def compareProfile (left right : Pattern) : Pattern := node "ErCompareProfileRequired" [left, right]
def sameAs (b : Bool) : Pattern := node "ErSameAs" [decision b]
def sameProfile (left right : Pattern) : Pattern := node "ErSameProfileRequired" [left, right]
def primitiveValue (v : Pattern) : Pattern := node "ErPrimitiveValue" [v]
def primitiveProfile (left right : Pattern) : Pattern := node "ErPrimitiveProfileRequired" [left, right]

def integerTerm (s d : Pattern) : Pattern := node "ErInteger" [s, d]
def atomTerm (w : Pattern) : Pattern := node "ErAtom" [w]
def pidTerm (w : Pattern) : Pattern := node "ErPid" [w]
def closureTerm (arity function captured : Pattern) : Pattern := node "ErClosure" [arity, function, captured]
def tupleTerm (fields : Pattern) : Pattern := node "ErTuple" [fields]
def nilTerm : Pattern := node "ErNil"
def consTerm (head tail : Pattern) : Pattern := node "ErCons" [head, tail]
def valuesNil : Pattern := node "ErValuesNil"
def valuesCons (head tail : Pattern) : Pattern := node "ErValuesCons" [head, tail]
def valueList : List Pattern → Pattern
  | [] => valuesNil
  | head :: tail => valuesCons head (valueList tail)

/-- The words of the atoms `true` and `false`. -/
def trueWord : Hex.Digits := Hex.nibbles "true"
def falseWord : Hex.Digits := Hex.nibbles "false"

/-! ### Answers -/

def valueIs (v : Pattern) : Pattern := node "ErValueIs" [v]
def decisionIs (b : Bool) : Pattern := node "ErDecisionIs" [decision b]
def boolViewIs (b : Bool) : Pattern := node "ErBoolViewIs" [boolView b]
def compareIs (result : Pattern) : Pattern := node "ErCompareIs" [result]
def sameIs (result : Pattern) : Pattern := node "ErSameIs" [result]
def primitiveIs (result : Pattern) : Pattern := node "ErPrimitiveIs" [result]

/-! ### Questions -/

def rankQ (v : Pattern) : Pattern := node "ErRank" [v]
def valuesLengthQ (vs : Pattern) : Pattern := node "ErValuesLength" [vs]
def countOfQ (c : Pattern) : Pattern := node "ErCountOf" [c]
def isEqQ (o : Ordering) : Pattern := node "ErIsEq" [R.order o]
def booleanOfQ (b : Bool) : Pattern := node "ErBooleanOf" [decision b]
def makeIntegerQ (s d : Pattern) : Pattern := node "ErMakeInteger" [s, d]
def integerAddQ (s d t e : Pattern) : Pattern := node "ErIntegerAdd" [s, d, t, e]
def integerDifferenceQ (o : Ordering) (s d t e : Pattern) : Pattern :=
    node "ErIntegerDifference" [R.order o, s, d, t, e]
def integerNegateQ (s d : Pattern) : Pattern := node "ErIntegerNegate" [s, d]
def integerSubtractQ (s d t e : Pattern) : Pattern := node "ErIntegerSubtract" [s, d, t, e]
def integerMultiplyQ (s d t e : Pattern) : Pattern := node "ErIntegerMultiply" [s, d, t, e]
def integerDivideQ (s d t e : Pattern) : Pattern := node "ErIntegerDivide" [s, d, t, e]
def integerRemainderQ (s d t e : Pattern) : Pattern := node "ErIntegerRemainder" [s, d, t, e]
def integerCompareQ (s d t e : Pattern) : Pattern := node "ErIntegerCompare" [s, d, t, e]
def compareDataQ (v w : Pattern) : Pattern := node "ErCompareData" [v, w]
def compareRankedQ (o : Ordering) (v w : Pattern) : Pattern := node "ErCompareRanked" [R.order o, v, w]
def compareKindQ (v w : Pattern) : Pattern := node "ErCompareKind" [v, w]
def comparePidsQ (o : Ordering) (d e : Pattern) : Pattern := node "ErComparePids" [R.order o, d, e]
def compareTuplesQ (o : Ordering) (vs ws : Pattern) : Pattern := node "ErCompareTuples" [R.order o, vs, ws]
def compareConsThenQ (result t u : Pattern) : Pattern := node "ErCompareConsThen" [result, t, u]
def compareFieldsQ (vs ws : Pattern) : Pattern := node "ErCompareFields" [vs, ws]
def compareFieldsThenQ (result vs ws : Pattern) : Pattern := node "ErCompareFieldsThen" [result, vs, ws]
def sameDataQ (v w : Pattern) : Pattern := node "ErSameData" [v, w]
def sameRankedQ (o : Ordering) (v w : Pattern) : Pattern := node "ErSameRanked" [R.order o, v, w]
def sameKindQ (v w : Pattern) : Pattern := node "ErSameKind" [v, w]
def sameBothQ (first second : Pattern) : Pattern := node "ErSameBoth" [first, second]
def compareIdenticalQ (b : Bool) (l r : Pattern) : Pattern := node "ErCompareIdentical" [decision b, l, r]
def sameIdenticalQ (b : Bool) (l r : Pattern) : Pattern := node "ErSameIdentical" [decision b, l, r]
def identicalQ (v w : Pattern) : Pattern := node "ErIdentical" [v, w]
def identicalRankedQ (o : Ordering) (v w : Pattern) : Pattern := node "ErIdenticalRanked" [R.order o, v, w]
def identicalKindQ (v w : Pattern) : Pattern := node "ErIdenticalKind" [v, w]
def identicalFunctionQ (f g : Pattern) : Pattern := node "ErIdenticalFunction" [f, g]
def identicalFieldsQ (vs ws : Pattern) : Pattern := node "ErIdenticalFields" [vs, ws]
def identicalEnvironmentQ (e f : Pattern) : Pattern := node "ErIdenticalEnvironment" [e, f]
def decisionBothQ (x y : Bool) : Pattern := node "ErDecisionBoth" [decision x, decision y]
def sameFieldsQ (vs ws : Pattern) : Pattern := node "ErSameFields" [vs, ws]
def asBoolQ (v : Pattern) : Pattern := node "ErAsBool" [v]
def asBoolThenQ (o : Ordering) (w : Pattern) : Pattern := node "ErAsBoolThen" [R.order o, w]
def properListQ (v : Pattern) : Pattern := node "ErProperList" [v]
def properListRankedQ (o : Ordering) (v : Pattern) : Pattern := node "ErProperListRanked" [R.order o, v]
def closureArityQ (v d : Pattern) : Pattern := node "ErClosureArity" [v, d]
def closureArityRankedQ (o : Ordering) (v d : Pattern) : Pattern := node "ErClosureArityRanked" [R.order o, v, d]
def applyQ (op : Primitive) (arguments : Pattern) : Pattern := node "ErApplyPrimitive" [primitive op, arguments]
def equalityQ (polarity : Bool) (result : Pattern) : Pattern := node "ErEquality" [decision polarity, result]
def orderingQ (op : Primitive) (result : Pattern) : Pattern := node "ErOrdering" [primitive op, result]
def boolOperationQ (op : Primitive) (x y : Bool) : Pattern :=
    node "ErBoolOperation" [primitive op, boolView x, boolView y]
def boolNotQ (x : Bool) : Pattern := node "ErBoolNot" [boolView x]

/-! ## The operators' tables -/

/-- Whether the order operator holds at an order. -/
def holds : Primitive → Ordering → Bool
  | .less, o => o == .lt
  | .lessEqual, o => o != .gt
  | .greater, o => o == .gt
  | .greaterEqual, o => o != .lt
  | _, _ => false

def IsOrderOperator (op : Primitive) : Prop := op = .less ∨ op = .lessEqual ∨ op = .greater ∨ op = .greaterEqual

/-- The boolean operators' tables. -/
def boolOperation : Primitive → Bool → Bool → Bool
  | .andBool, x, y => x && y
  | .orBool, x, y => x || y
  | .xorBool, x, y => x != y
  | _, _, _ => false

def IsBoolOperator (op : Primitive) : Prop := op = .andBool ∨ op = .orBool ∨ op = .xorBool

/-- The type tests by rank, with the rank they test. -/
def IsTypeTest (op : Primitive) (r : Nat) : Prop :=
  (op = .isInteger ∧ r = 0) ∨ (op = .isAtom ∧ r = 1) ∨ (op = .isFunction ∧ r = 2) ∨ (op = .isPid ∧ r = 3) ∨
    (op = .isTuple ∧ r = 4)

/-! ## Closure under the rules -/

/-- **A step relation closed under the rules of `ErlangPrimitives.module`**, with those of
`Radix16Arithmetic.module`. -/
structure Rules (step : Pattern → Pattern → Prop) : Prop extends Radix16Arithmetic.Rules step where
  rankInteger : ∀ s d, step (rankQ (integerTerm s d)) (R.countIs 0)
  rankAtom : ∀ w, step (rankQ (atomTerm w)) (R.countIs 1)
  rankClosure : ∀ a f c, step (rankQ (closureTerm a f c)) (R.countIs 2)
  rankPid : ∀ w, step (rankQ (pidTerm w)) (R.countIs 3)
  rankTuple : ∀ fields, step (rankQ (tupleTerm fields)) (R.countIs 4)
  rankNil : step (rankQ nilTerm) (R.countIs 5)
  rankCons : ∀ h t, step (rankQ (consTerm h t)) (R.countIs 6)
  valuesLengthNil : step (valuesLengthQ valuesNil) (R.countIs 0)
  valuesLengthCons : ∀ h t n, step (valuesLengthQ t) (R.countIs n) → step (valuesLengthQ (valuesCons h t))
      (R.countIs (n + 1))
  countOfZero : step (countOfQ (node "ErZero")) (R.countIs 0)
  countOfSucc : ∀ c n, step (countOfQ c) (R.countIs n) → step (countOfQ (node "ErSucc" [c])) (R.countIs (n + 1))
  isEq : ∀ o, step (isEqQ o) (decisionIs (o == .eq))
  booleanOf : ∀ b, step (booleanOfQ b) (valueIs (value (boolean b)))
  makeIntegerZero : ∀ s, step (makeIntegerQ s (word [])) (valueIs (integer 0))
  makeIntegerMore : ∀ s d ds, step (makeIntegerQ s (word (d :: ds))) (valueIs (integerTerm s (word (d :: ds))))
  integerAddSame : ∀ b d e f, step (R.addQ d e 0) (R.wordIs f) →
    step (integerAddQ (sign b) (word d) (sign b) (word e)) (valueIs (integerTerm (sign b) (word f)))
  integerAddMixed : ∀ b d e o (answer : Pattern), step (R.compareQ d e) (R.orderIs o) →
    step (integerDifferenceQ o (sign b) (word d) (sign (!b)) (word e)) answer →
    step (integerAddQ (sign b) (word d) (sign (!b)) (word e)) answer
  integerDifferenceGt : ∀ s d t e f, step (R.subQ d e 1) (R.wordIs f) →
    step (integerDifferenceQ .gt s (word d) t (word e)) (valueIs (integerTerm s (word f)))
  integerDifferenceLt : ∀ s d t e f, step (R.subQ e d 1) (R.wordIs f) →
    step (integerDifferenceQ .lt s (word d) t (word e)) (valueIs (integerTerm t (word f)))
  integerDifferenceEq : ∀ s d t e, step (integerDifferenceQ .eq s d t e) (valueIs (integer 0))
  integerNegateZero : ∀ s, step (integerNegateQ s (word [])) (valueIs (integer 0))
  integerNegateMore : ∀ b d ds, step (integerNegateQ (sign b) (word (d :: ds)))
    (valueIs (integerTerm (sign (!b)) (word (d :: ds))))
  integerSubtract : ∀ s d t e u f (answer : Pattern), step (integerNegateQ t e) (valueIs (integerTerm u f)) →
    step (integerAddQ s d u f) answer → step (integerSubtractQ s d t e) answer
  integerMultiply : ∀ a b d e f (answer : Pattern), step (R.mulQ d e) (R.wordIs f) →
    step (makeIntegerQ (sign (a != b)) (word f)) answer → step
        (integerMultiplyQ (sign a) (word d) (sign b) (word e)) answer
  integerDivide : ∀ a b d e q m (answer : Pattern), step (R.divModQ d e) (R.divIs q m) →
    step (makeIntegerQ (sign (a != b)) (word q)) answer → step
        (integerDivideQ (sign a) (word d) (sign b) (word e)) answer
  integerRemainder : ∀ s t d e q m (answer : Pattern), step (R.divModQ d e) (R.divIs q m) →
    step (makeIntegerQ s (word m)) answer → step (integerRemainderQ s (word d) t (word e)) answer
  integerCompareNonnegative : ∀ d e (answer : Pattern), step (R.compareQ d e) answer →
    step (integerCompareQ (sign false) (word d) (sign false) (word e)) answer
  integerCompareNegative : ∀ d e (answer : Pattern), step (R.compareQ e d) answer →
    step (integerCompareQ (sign true) (word d) (sign true) (word e)) answer
  integerCompareMixed : ∀ b d e, step (integerCompareQ (sign b) d (sign (!b)) e) (R.orderIs (if b then .lt else .gt))
  compareData : ∀ v w a b o (answer : Pattern), step (rankQ v) (R.countIs a) → step (rankQ w) (R.countIs b) →
    step (R.countCompareQ a b) (R.orderIs o) → step (compareRankedQ o v w) answer → step (compareDataQ v w) answer
  compareRankedApart : ∀ o v w, o ≠ .eq → step (compareRankedQ o v w) (compareIs (compared o))
  compareRankedEq : ∀ v w (answer : Pattern), step (compareKindQ v w) answer → step (compareRankedQ .eq v w) answer
  compareKindInteger : ∀ s d t e o, step (integerCompareQ s d t e) (R.orderIs o) →
    step (compareKindQ (integerTerm s d) (integerTerm t e)) (compareIs (compared o))
  compareKindAtom : ∀ d e o, step (R.lexQ d e) (R.orderIs o) →
    step (compareKindQ (atomTerm (word d)) (atomTerm (word e))) (compareIs (compared o))
  compareKindPid : ∀ d e o (answer : Pattern), step (R.lexQ d e) (R.orderIs o) →
    step (comparePidsQ o (word d) (word e)) answer → step (compareKindQ (pidTerm (word d)) (pidTerm (word e))) answer
  comparePidsEq : ∀ d e, step (comparePidsQ .eq d e) (compareIs (compared .eq))
  comparePidsApart : ∀ o d e, o ≠ .eq → step (comparePidsQ o d e) (compareIs (compareProfile (pidTerm d) (pidTerm e)))
  compareKindClosure : ∀ a f c b g e d (answer : Pattern),
    step (identicalQ (closureTerm a f c) (closureTerm b g e)) (decisionIs d) →
    step (compareIdenticalQ d (closureTerm a f c) (closureTerm b g e)) answer →
    step (compareKindQ (closureTerm a f c) (closureTerm b g e)) answer
  compareIdenticalYes : ∀ l r, step (compareIdenticalQ true l r) (compareIs (compared .eq))
  compareIdenticalNo : ∀ l r, step (compareIdenticalQ false l r) (compareIs (compareProfile l r))
  compareKindTuple : ∀ vs ws a b o (answer : Pattern), step (valuesLengthQ vs) (R.countIs a) →
    step (valuesLengthQ ws) (R.countIs b) → step (R.countCompareQ a b) (R.orderIs o) →
    step (compareTuplesQ o vs ws) answer → step (compareKindQ (tupleTerm vs) (tupleTerm ws)) answer
  compareTuplesEq : ∀ vs ws (answer : Pattern), step (compareFieldsQ vs ws) answer → step
      (compareTuplesQ .eq vs ws) answer
  compareTuplesApart : ∀ o vs ws, o ≠ .eq → step (compareTuplesQ o vs ws) (compareIs (compared o))
  compareKindNil : step (compareKindQ nilTerm nilTerm) (compareIs (compared .eq))
  compareKindCons : ∀ h t k u x (answer : Pattern), step (compareDataQ h k) (compareIs x) →
    step (compareConsThenQ x t u) answer → step (compareKindQ (consTerm h t) (consTerm k u)) answer
  compareConsThenEq : ∀ t u (answer : Pattern), step (compareDataQ t u) answer →
    step (compareConsThenQ (compared .eq) t u) answer
  compareConsThenApart : ∀ o t u, o ≠ .eq → step (compareConsThenQ (compared o) t u) (compareIs (compared o))
  compareConsThenProfile : ∀ l r t u, step (compareConsThenQ (compareProfile l r) t u) (compareIs (compareProfile l r))
  compareFieldsEmpty : step (compareFieldsQ valuesNil valuesNil) (compareIs (compared .eq))
  compareFieldsShorter : ∀ f r, step (compareFieldsQ valuesNil (valuesCons f r)) (compareIs (compared .lt))
  compareFieldsLonger : ∀ h t, step (compareFieldsQ (valuesCons h t) valuesNil) (compareIs (compared .gt))
  compareFieldsMore : ∀ h t f r x (answer : Pattern), step (compareDataQ h f) (compareIs x) →
    step (compareFieldsThenQ x t r) answer → step (compareFieldsQ (valuesCons h t) (valuesCons f r)) answer
  compareFieldsThenEq : ∀ t r (answer : Pattern), step (compareFieldsQ t r) answer →
    step (compareFieldsThenQ (compared .eq) t r) answer
  compareFieldsThenApart : ∀ o t r, o ≠ .eq → step (compareFieldsThenQ (compared o) t r) (compareIs (compared o))
  compareFieldsThenProfile : ∀ l r t u, step (compareFieldsThenQ (compareProfile l r) t u)
      (compareIs (compareProfile l r))
  sameData : ∀ v w a b o (answer : Pattern), step (rankQ v) (R.countIs a) → step (rankQ w) (R.countIs b) →
    step (R.countCompareQ a b) (R.orderIs o) → step (sameRankedQ o v w) answer → step (sameDataQ v w) answer
  sameRankedApart : ∀ o v w, o ≠ .eq → step (sameRankedQ o v w) (sameIs (sameAs false))
  sameRankedEq : ∀ v w (answer : Pattern), step (sameKindQ v w) answer → step (sameRankedQ .eq v w) answer
  sameKindInteger : ∀ s d t e o, step (integerCompareQ s d t e) (R.orderIs o) →
    step (isEqQ o) (decisionIs (o == .eq)) →
    step (sameKindQ (integerTerm s d) (integerTerm t e)) (sameIs (sameAs (o == .eq)))
  sameKindAtom : ∀ d e o, step (R.lexQ d e) (R.orderIs o) → step (isEqQ o) (decisionIs (o == .eq)) →
    step (sameKindQ (atomTerm (word d)) (atomTerm (word e))) (sameIs (sameAs (o == .eq)))
  sameKindPid : ∀ d e o, step (R.lexQ d e) (R.orderIs o) → step (isEqQ o) (decisionIs (o == .eq)) →
    step (sameKindQ (pidTerm (word d)) (pidTerm (word e))) (sameIs (sameAs (o == .eq)))
  sameKindClosure : ∀ a f c b g e d (answer : Pattern),
    step (identicalQ (closureTerm a f c) (closureTerm b g e)) (decisionIs d) →
    step (sameIdenticalQ d (closureTerm a f c) (closureTerm b g e)) answer →
    step (sameKindQ (closureTerm a f c) (closureTerm b g e)) answer
  sameIdenticalYes : ∀ l r, step (sameIdenticalQ true l r) (sameIs (sameAs true))
  sameIdenticalNo : ∀ l r, step (sameIdenticalQ false l r) (sameIs (sameProfile l r))
  sameKindTuple : ∀ vs ws (answer : Pattern), step (sameFieldsQ vs ws) answer →
    step (sameKindQ (tupleTerm vs) (tupleTerm ws)) answer
  sameKindNil : step (sameKindQ nilTerm nilTerm) (sameIs (sameAs true))
  sameKindCons : ∀ h t k u x y (answer : Pattern), step (sameDataQ h k) (sameIs x) → step (sameDataQ t u) (sameIs y) →
    step (sameBothQ x y) answer → step (sameKindQ (consTerm h t) (consTerm k u)) answer
  sameBothNoFirst : ∀ y, step (sameBothQ (sameAs false) y) (sameIs (sameAs false))
  sameBothNoSecond : ∀ x, step (sameBothQ x (sameAs false)) (sameIs (sameAs false))
  sameBothYes : step (sameBothQ (sameAs true) (sameAs true)) (sameIs (sameAs true))
  sameBothProfileFirst : ∀ l r, step (sameBothQ (sameProfile l r) (sameAs true)) (sameIs (sameProfile l r))
  sameBothProfileSecond : ∀ l r, step (sameBothQ (sameAs true) (sameProfile l r)) (sameIs (sameProfile l r))
  sameBothProfileBoth : ∀ l r l' r', step (sameBothQ (sameProfile l r) (sameProfile l' r')) (sameIs (sameProfile l r))
  sameFieldsEmpty : step (sameFieldsQ valuesNil valuesNil) (sameIs (sameAs true))
  sameFieldsShorter : ∀ f r, step (sameFieldsQ valuesNil (valuesCons f r)) (sameIs (sameAs false))
  sameFieldsLonger : ∀ h t, step (sameFieldsQ (valuesCons h t) valuesNil) (sameIs (sameAs false))
  sameFieldsMore : ∀ h t f r x y (answer : Pattern), step (sameDataQ h f) (sameIs x) → step
      (sameFieldsQ t r) (sameIs y) →
    step (sameBothQ x y) answer → step (sameFieldsQ (valuesCons h t) (valuesCons f r)) answer
  identical : ∀ v w a b o (answer : Pattern), step (rankQ v) (R.countIs a) → step (rankQ w) (R.countIs b) →
    step (R.countCompareQ a b) (R.orderIs o) → step (identicalRankedQ o v w) answer → step (identicalQ v w) answer
  identicalRankedApart : ∀ o v w, o ≠ .eq → step (identicalRankedQ o v w) (decisionIs false)
  identicalRankedEq : ∀ v w (answer : Pattern), step (identicalKindQ v w) answer → step
      (identicalRankedQ .eq v w) answer
  identicalKindInteger : ∀ s d t e o (answer : Pattern), step (integerCompareQ s d t e) (R.orderIs o) →
    step (isEqQ o) answer → step (identicalKindQ (integerTerm s d) (integerTerm t e)) answer
  identicalKindAtom : ∀ d e o (answer : Pattern), step (R.lexQ d e) (R.orderIs o) → step (isEqQ o) answer →
    step (identicalKindQ (atomTerm (word d)) (atomTerm (word e))) answer
  identicalKindPid : ∀ d e o (answer : Pattern), step (R.lexQ d e) (R.orderIs o) → step (isEqQ o) answer →
    step (identicalKindQ (pidTerm (word d)) (pidTerm (word e))) answer
  identicalKindNil : step (identicalKindQ nilTerm nilTerm) (decisionIs true)
  identicalKindCons : ∀ h t k u x y (answer : Pattern), step (identicalQ h k) (decisionIs x) →
    step (identicalQ t u) (decisionIs y) → step (decisionBothQ x y) answer →
    step (identicalKindQ (consTerm h t) (consTerm k u)) answer
  identicalKindTuple : ∀ vs ws (answer : Pattern), step (identicalFieldsQ vs ws) answer →
    step (identicalKindQ (tupleTerm vs) (tupleTerm ws)) answer
  identicalKindClosure : ∀ a f c b g e n m o x y z xy (answer : Pattern), step (countOfQ a) (R.countIs n) →
    step (countOfQ b) (R.countIs m) → step (R.countCompareQ n m) (R.orderIs o) → step (isEqQ o) (decisionIs x) →
    step (identicalFunctionQ f g) (decisionIs y) → step (identicalEnvironmentQ c e) (decisionIs z) →
    step (decisionBothQ x y) (decisionIs xy) → step (decisionBothQ xy z) answer →
    step (identicalKindQ (closureTerm a f c) (closureTerm b g e)) answer
  identicalFunctionLambda : ∀ d e o (answer : Pattern), step (R.lexQ d e) (R.orderIs o) → step (isEqQ o) answer →
    step (identicalFunctionQ (node "ErLambdaFunction" [node "ErCodeNumber" [word d]])
      (node "ErLambdaFunction" [node "ErCodeNumber" [word e]])) answer
  identicalFunctionRecursive : ∀ d e s s' o x n m p y (answer : Pattern), step (R.lexQ d e) (R.orderIs o) →
    step (isEqQ o) (decisionIs x) → step (countOfQ s) (R.countIs n) → step (countOfQ s') (R.countIs m) →
    step (R.countCompareQ n m) (R.orderIs p) → step (isEqQ p) (decisionIs y) → step (decisionBothQ x y) answer →
    step (identicalFunctionQ (node "ErRecursiveFunction" [node "ErCodeNumber" [word d], s])
      (node "ErRecursiveFunction" [node "ErCodeNumber" [word e], s'])) answer
  identicalFunctionLambdaRecursive : ∀ c g s, step (identicalFunctionQ (node "ErLambdaFunction" [c])
    (node "ErRecursiveFunction" [g, s])) (decisionIs false)
  identicalFunctionRecursiveLambda : ∀ g s c, step (identicalFunctionQ (node "ErRecursiveFunction" [g, s])
    (node "ErLambdaFunction" [c])) (decisionIs false)
  identicalFieldsEmpty : step (identicalFieldsQ valuesNil valuesNil) (decisionIs true)
  identicalFieldsShorter : ∀ f r, step (identicalFieldsQ valuesNil (valuesCons f r)) (decisionIs false)
  identicalFieldsLonger : ∀ h t, step (identicalFieldsQ (valuesCons h t) valuesNil) (decisionIs false)
  identicalFieldsMore : ∀ h t f r x y (answer : Pattern), step (identicalQ h f) (decisionIs x) →
    step (identicalFieldsQ t r) (decisionIs y) → step (decisionBothQ x y) answer →
    step (identicalFieldsQ (valuesCons h t) (valuesCons f r)) answer
  identicalEnvironmentEmpty : step (identicalEnvironmentQ (node "ErEnvironmentNil") (node "ErEnvironmentNil"))
    (decisionIs true)
  identicalEnvironmentShorter : ∀ f r, step (identicalEnvironmentQ (node "ErEnvironmentNil")
    (node "ErEnvironmentCons" [f, r])) (decisionIs false)
  identicalEnvironmentLonger : ∀ h t, step (identicalEnvironmentQ (node "ErEnvironmentCons" [h, t])
    (node "ErEnvironmentNil")) (decisionIs false)
  identicalEnvironmentMore : ∀ h t f r x y (answer : Pattern), step (identicalQ h f) (decisionIs x) →
    step (identicalEnvironmentQ t r) (decisionIs y) → step (decisionBothQ x y) answer →
    step (identicalEnvironmentQ (node "ErEnvironmentCons" [h, t]) (node "ErEnvironmentCons" [f, r])) answer
  decisionBothYes : step (decisionBothQ true true) (decisionIs true)
  decisionBothNoFirst : ∀ y, step (decisionBothQ false y) (decisionIs false)
  decisionBothNoSecond : ∀ x, step (decisionBothQ x false) (decisionIs false)
  asBoolAtom : ∀ d o (answer : Pattern), step (R.lexQ d trueWord) (R.orderIs o) → step (asBoolThenQ o (word d)) answer →
    step (asBoolQ (atomTerm (word d))) answer
  asBoolThenEq : ∀ w, step (asBoolThenQ .eq w) (boolViewIs true)
  asBoolThenApart : ∀ o d, o ≠ .eq → step (R.lexQ d falseWord) (R.orderIs .eq) →
    step (asBoolThenQ o (word d)) (boolViewIs false)
  properList : ∀ v r o (answer : Pattern), step (rankQ v) (R.countIs r) → step (R.countCompareQ r 5) (R.orderIs o) →
    step (properListRankedQ o v) answer → step (properListQ v) answer
  properListRankedLt : ∀ v, step (properListRankedQ .lt v) (decisionIs false)
  properListRankedEq : ∀ v, step (properListRankedQ .eq v) (decisionIs true)
  properListRankedGt : ∀ h t (answer : Pattern), step (properListQ t) answer → step
      (properListRankedQ .gt (consTerm h t)) answer
  closureArity : ∀ v d r o (answer : Pattern), step (rankQ v) (R.countIs r) → step (R.countCompareQ r 2) (R.orderIs o) →
    step (closureArityRankedQ o v d) answer → step (closureArityQ v d) answer
  closureArityRankedApart : ∀ o v d, o ≠ .eq → step (closureArityRankedQ o v d) (decisionIs false)
  closureArityRankedEq : ∀ c f e ds n w o, step (countOfQ c) (R.countIs n) → step (R.ofCountQ n) (R.wordIs w) →
    step (R.lexQ w ds) (R.orderIs o) → step (isEqQ o) (decisionIs (o == .eq)) →
    step (closureArityRankedQ .eq (closureTerm c f e) (word ds)) (decisionIs (o == .eq))
  applyArithmetic : ∀ op s d t e v, (op = .add ∨ op = .subtract ∨ op = .multiply) →
    step ((match op with | .add => integerAddQ | .subtract => integerSubtractQ | _ => integerMultiplyQ) s d t e)
        (valueIs v) →
    step (applyQ op (valueList [integerTerm s d, integerTerm t e])) (primitiveIs (primitiveValue v))
  applyDivision : ∀ op s d t y ys v, (op = .divide ∨ op = .remainder) →
    step ((if op = .divide then integerDivideQ else integerRemainderQ) s d t (word (y :: ys))) (valueIs v) →
    step (applyQ op (valueList [integerTerm s d, integerTerm t (word (y :: ys))])) (primitiveIs (primitiveValue v))
  applyNegate : ∀ s d v, step (integerNegateQ s d) (valueIs v) →
    step (applyQ .negate (valueList [integerTerm s d])) (primitiveIs (primitiveValue v))
  applyEquality : ∀ op polarity l r x (answer : Pattern),
      ((op = .equal ∧ polarity = true) ∨ (op = .different ∧ polarity = false)) →
    step (sameDataQ l r) (sameIs x) → step (equalityQ polarity x) answer → step (applyQ op (valueList [l, r])) answer
  equality : ∀ polarity b, step (equalityQ polarity (sameAs b))
    (primitiveIs (primitiveValue (value (boolean (polarity == b)))))
  equalityProfile : ∀ polarity l r, step (equalityQ polarity (sameProfile l r)) (primitiveIs (primitiveProfile l r))
  applyOrder : ∀ op l r x (answer : Pattern), IsOrderOperator op → step (compareDataQ l r) (compareIs x) →
    step (orderingQ op x) answer → step (applyQ op (valueList [l, r])) answer
  ordering : ∀ op o, IsOrderOperator op → step (orderingQ op (compared o))
    (primitiveIs (primitiveValue (value (boolean (holds op o)))))
  orderingProfile : ∀ op l r, IsOrderOperator op → step (orderingQ op (compareProfile l r))
      (primitiveIs (primitiveProfile l r))
  applyTest : ∀ op k v r o, IsTypeTest op k → step (rankQ v) (R.countIs r) → step (R.countCompareQ r k) (R.orderIs o) →
    step (isEqQ o) (decisionIs (o == .eq)) → step (booleanOfQ (o == .eq)) (valueIs (value (boolean (o == .eq)))) →
    step (applyQ op (valueList [v])) (primitiveIs (primitiveValue (value (boolean (o == .eq)))))
  applyIsList : ∀ v b, step (properListQ v) (decisionIs b) → step (booleanOfQ b) (valueIs (value (boolean b))) →
    step (applyQ .isList (valueList [v])) (primitiveIs (primitiveValue (value (boolean b))))
  applyIsFunctionArity : ∀ v ds b, step (closureArityQ v (word ds)) (decisionIs b) →
    step (booleanOfQ b) (valueIs (value (boolean b))) →
    step (applyQ .isFunctionArity (valueList [v, integerTerm (sign false) (word ds)]))
      (primitiveIs (primitiveValue (value (boolean b))))
  applyBoolean : ∀ op l r x y (answer : Pattern), IsBoolOperator op → step (asBoolQ l) (boolViewIs x) →
    step (asBoolQ r) (boolViewIs y) → step (boolOperationQ op x y) answer → step (applyQ op (valueList [l, r])) answer
  boolOperationTable : ∀ op x y, IsBoolOperator op →
    step (boolOperationQ op x y) (primitiveIs (primitiveValue (value (boolean (boolOperation op x y)))))
  applyNot : ∀ v x (answer : Pattern), step (asBoolQ v) (boolViewIs x) → step (boolNotQ x) answer →
    step (applyQ .notBool (valueList [v])) answer
  boolNot : ∀ x, step (boolNotQ x) (primitiveIs (primitiveValue (value (boolean (!x)))))

/-! ## Answers -/

/-- The signed integer of a sign and a magnitude. -/
def signed (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else n

theorem integer_eq (i : Int) : integer i = integerTerm (sign (decide (i < 0))) (word (Nat.digits 16 i.natAbs)) := rfl

/-- The term of an integer from its sign and magnitude. -/
theorem integer_eq_term {i : Int} {negative : Bool} {n : Nat} (signIs : decide (i < 0) = negative)
    (magnitude : i.natAbs = n) : integer i = integerTerm (sign negative) (word (Nat.digits 16 n)) := by
  rw [integer_eq, signIs, magnitude]

theorem integer_zero : integer 0 = integerTerm (sign false) (word []) := rfl

theorem signed_natAbs (i : Int) : signed (decide (i < 0)) i.natAbs = i := by
  by_cases negative : i < 0
  · simp only [signed, negative, decide_true, ite_true]
    rw [Int.ofNat_natAbs_of_nonpos (le_of_lt negative), neg_neg]
  · simp only [signed, negative, decide_false]
    exact Int.natAbs_of_nonneg (not_lt.mp negative)

variable {step : Pattern → Pattern → Prop} (rules : Rules step)
include rules

theorem rank_answer (v : Value) : step (rankQ (value v)) (R.countIs (rank v)) := by
  cases v with
  | literal datum =>
      cases datum with
      | atom name => exact rules.rankAtom _
      | integer i => exact rules.rankInteger _ _
      | nil => exact rules.rankNil
  | pid identity => exact rules.rankPid _
  | tuple fields => exact rules.rankTuple _
  | cons head tail => exact rules.rankCons _ _
  | closure arity reference captured => exact rules.rankClosure _ _ _

theorem valuesLength_answer : ∀ vs : List Value, step (valuesLengthQ (values vs)) (R.countIs vs.length)
  | [] => rules.valuesLengthNil
  | _ :: vs => rules.valuesLengthCons _ _ _ (valuesLength_answer vs)

theorem countOf_answer : ∀ n : Nat, step (countOfQ (TermEncoding.count n)) (R.countIs n)
  | 0 => rules.countOfZero
  | n + 1 => rules.countOfSucc _ _ (countOf_answer n)

theorem makeInteger_answer (negative : Bool) (n : Nat) :
    step (makeIntegerQ (sign negative) (number n)) (valueIs (integer (signed negative n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · simpa [signed, number] using rules.makeIntegerZero (sign negative)
  · obtain ⟨d, ds, shape⟩ : ∃ d ds, Nat.digits 16 n = d :: ds := ⟨_, _, Hex.digits_of_pos positive⟩
    rw [integer_eq_term (n := n) (negative := negative) (by cases negative <;> simp [signed]; omega)
      (by cases negative <;> simp [signed])]
    have more := rules.makeIntegerMore (sign negative) d ds
    rwa [← shape] at more

/-- **Integer addition** in sign and magnitude. -/
theorem integerAdd_answer (a b : Int) :
    step (integerAddQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (valueIs (integer (a + b))) := by
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · have sum := Radix16Arithmetic.add_digits_answer rules.toRules a.natAbs b.natAbs (c := 0) (by norm_num)
    rw [integer_eq_term (negative := true) (n := a.natAbs + b.natAbs + 0) (by simp; omega) (by omega)]
    simpa [ha, hb] using rules.integerAddSame true _ _ _ sum
  · have order := Radix16Arithmetic.compare_digits_answer rules.toRules a.natAbs b.natAbs
    have sa : decide (a < 0) = true := by simpa using ha
    have sb : decide (b < 0) = !true := by simpa using hb
    rw [sa, sb]
    refine rules.integerAddMixed true _ _ _ _ order ?_
    rcases lt_trichotomy a.natAbs b.natAbs with lt | eq | gt
    · rw [compare_lt_iff_lt.mpr lt, integer_eq_term (negative := false) (n := b.natAbs - a.natAbs) (by simp; omega)
        (by omega)]
      exact rules.integerDifferenceLt _ _ _ _ _ (Radix16Arithmetic.sub_digits_answer rules.toRules (le_of_lt lt))
    · rw [compare_eq_iff_eq.mpr eq, show a + b = 0 by omega]
      exact rules.integerDifferenceEq _ _ _ _
    · rw [compare_gt_iff_gt.mpr gt, integer_eq_term (negative := true) (n := a.natAbs - b.natAbs) (by simp; omega)
        (by omega)]
      exact rules.integerDifferenceGt _ _ _ _ _ (Radix16Arithmetic.sub_digits_answer rules.toRules (le_of_lt gt))
  · have order := Radix16Arithmetic.compare_digits_answer rules.toRules a.natAbs b.natAbs
    have sa : decide (a < 0) = false := by simpa using ha
    have sb : decide (b < 0) = !false := by simpa using hb
    rw [sa, sb]
    refine rules.integerAddMixed false _ _ _ _ order ?_
    rcases lt_trichotomy a.natAbs b.natAbs with lt | eq | gt
    · rw [compare_lt_iff_lt.mpr lt, integer_eq_term (negative := true) (n := b.natAbs - a.natAbs) (by simp; omega)
        (by omega)]
      exact rules.integerDifferenceLt _ _ _ _ _ (Radix16Arithmetic.sub_digits_answer rules.toRules (le_of_lt lt))
    · rw [compare_eq_iff_eq.mpr eq, show a + b = 0 by omega]
      exact rules.integerDifferenceEq _ _ _ _
    · rw [compare_gt_iff_gt.mpr gt, integer_eq_term (negative := false) (n := a.natAbs - b.natAbs) (by simp; omega)
        (by omega)]
      exact rules.integerDifferenceGt _ _ _ _ _ (Radix16Arithmetic.sub_digits_answer rules.toRules (le_of_lt gt))
  · have sum := Radix16Arithmetic.add_digits_answer rules.toRules a.natAbs b.natAbs (c := 0) (by norm_num)
    rw [integer_eq_term (negative := false) (n := a.natAbs + b.natAbs + 0) (by simp; omega) (by omega)]
    simpa [not_lt.mpr ha, not_lt.mpr hb] using rules.integerAddSame false _ _ _ sum

omit rules in
theorem signed_zero (negative : Bool) : signed negative 0 = 0 := by cases negative <;> simp [signed]

omit rules in
/-- An integer is the signed integer of its sign whenever its magnitude is zero or its sign is its own. -/
theorem signed_of (i : Int) {negative : Bool} (signIs : i.natAbs = 0 ∨ decide (i < 0) = negative) :
    signed negative i.natAbs = i := by
  rcases signIs with zero | same
  · rw [zero, signed_zero]; omega
  · rw [← same, signed_natAbs]

theorem integerNegate_answer (a : Int) :
    step (integerNegateQ (sign (decide (a < 0))) (number a.natAbs)) (valueIs (integer (-a))) := by
  rcases eq_or_ne a 0 with rfl | nonzero
  · exact rules.integerNegateZero _
  · obtain ⟨d, ds, shape⟩ : ∃ d ds, Nat.digits 16 a.natAbs = d :: ds :=
      ⟨_, _, Hex.digits_of_pos (Int.natAbs_pos.mpr nonzero)⟩
    rw [integer_eq_term (negative := !decide (a < 0)) (n := a.natAbs) (by
      rcases lt_or_gt_of_ne nonzero with h | h <;> simp [h, not_lt.mpr (le_of_lt h)]) (Int.natAbs_neg a)]
    have more := rules.integerNegateMore (decide (a < 0)) d ds
    rwa [← shape] at more

theorem integerSubtract_answer (a b : Int) :
    step (integerSubtractQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (valueIs (integer (a - b))) := by
  have negated := integerNegate_answer rules b
  rw [integer_eq] at negated
  have sum := integerAdd_answer rules a (-b)
  rw [← sub_eq_add_neg] at sum
  exact rules.integerSubtract _ _ _ _ _ _ _ negated sum

omit rules in
theorem signed_mul (a b : Int) : signed (decide (a < 0) != decide (b < 0)) (a.natAbs * b.natAbs) = a * b := by
  have cast : ((a.natAbs * b.natAbs : Nat) : Int) = |a| * |b| := by push_cast; simp
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb <;>
    simp [signed, ha, hb, not_lt.mpr, cast, abs_of_neg, abs_of_nonneg]

theorem integerMultiply_answer (a b : Int) :
    step (integerMultiplyQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (valueIs (integer (a * b))) := by
  have product := Radix16Arithmetic.mul_answer rules.toRules a.natAbs b.natAbs
  have made := makeInteger_answer rules (decide (a < 0) != decide (b < 0)) (a.natAbs * b.natAbs)
  rw [signed_mul] at made
  exact rules.integerMultiply _ _ _ _ _ _ product made

theorem integerDivide_answer (a b : Int) :
    step (integerDivideQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (valueIs (integer (Int.tdiv a b))) := by
  have quotient := Radix16Arithmetic.divMod_answer rules.toRules a.natAbs b.natAbs
  have made := makeInteger_answer rules (decide (a < 0) != decide (b < 0)) (a.natAbs / b.natAbs)
  have same : signed (decide (a < 0) != decide (b < 0)) (a.natAbs / b.natAbs) = Int.tdiv a b := by
    rw [← Hex.SignMag.tdiv_natAbs]
    apply signed_of
    by_cases zero : (Int.tdiv a b).natAbs = 0
    · exact .inl zero
    · refine .inr ?_
      have sign := Hex.SignMag.tdiv_sign a b
      rw [Hex.SignMag.tdiv_natAbs] at zero
      cases ha : decide (a < 0) <;> cases hb : decide (b < 0) <;> simp_all
  rw [same] at made
  exact rules.integerDivide _ _ _ _ _ _ _ quotient made

theorem integerRemainder_answer (a b : Int) :
    step (integerRemainderQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (valueIs (integer (Int.tmod a b))) := by
  have quotient := Radix16Arithmetic.divMod_answer rules.toRules a.natAbs b.natAbs
  have made := makeInteger_answer rules (decide (a < 0)) (a.natAbs % b.natAbs)
  have same : signed (decide (a < 0)) (a.natAbs % b.natAbs) = Int.tmod a b := by
    rw [← Hex.SignMag.tmod_natAbs]
    apply signed_of
    by_cases zero : (Int.tmod a b).natAbs = 0
    · exact .inl zero
    · refine .inr ?_
      have sign := Hex.SignMag.tmod_sign a b
      rw [Hex.SignMag.tmod_natAbs] at zero
      cases ha : decide (a < 0) <;> simp_all
  rw [same] at made
  exact rules.integerRemainder _ _ _ _ _ _ _ quotient made

/-- **The integer order** in sign and magnitude. -/
theorem integerCompare_answer (a b : Int) :
    step (integerCompareQ (sign (decide (a < 0))) (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs))
      (R.orderIs (compare a b)) := by
  rcases lt_or_ge a 0 with ha | ha <;> rcases lt_or_ge b 0 with hb | hb
  · rw [Hex.SignMag.compare_neg_neg ha hb]
    simpa [ha, hb] using rules.integerCompareNegative _ _ _
      (Radix16Arithmetic.compare_digits_answer rules.toRules b.natAbs a.natAbs)
  · rw [Hex.SignMag.compare_neg_nonneg ha hb]
    simpa [ha, not_lt.mpr hb] using rules.integerCompareMixed true (number a.natAbs) (number b.natAbs)
  · rw [Hex.SignMag.compare_nonneg_neg ha hb]
    simpa [not_lt.mpr ha, hb] using rules.integerCompareMixed false (number a.natAbs) (number b.natAbs)
  · rw [Hex.SignMag.compare_nonneg_nonneg ha hb]
    simpa [not_lt.mpr ha, not_lt.mpr hb] using rules.integerCompareNonnegative _ _ _
      (Radix16Arithmetic.compare_digits_answer rules.toRules a.natAbs b.natAbs)

/-! ## The term order -/

theorem decisionBoth_answer (x y : Bool) : step (decisionBothQ x y) (decisionIs (x && y)) := by
  cases x
  · exact rules.decisionBothNoFirst _
  · cases y
    · exact rules.decisionBothNoSecond _
    · exact rules.decisionBothYes

omit rules in
theorem lexD_isEq {xs ys : Hex.Digits} : (Hex.lexD xs ys == .eq) = decide (xs = ys) := by
  by_cases same : xs = ys
  · simp [same, (Hex.lexD_eq_eq_iff ys ys).mpr rfl]
  · have := mt (Hex.lexD_eq_eq_iff xs ys).mp same
    simp [same, this]

omit rules in
/-- Terms of distinct ranks are not identical. -/
theorem identical_apart {v w : Value} (apart : rank v ≠ rank w) : v.sameTerm w = false := by
  rcases v with (name | i | _) | identity | fields | ⟨head, tail⟩ | ⟨arity, reference, captured⟩ <;>
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
    simp_all [Value.sameTerm, rank]

theorem identical_sameRank (v w : Value) (same : rank v = rank w) {answer : Pattern}
    (kind : step (identicalKindQ (value v) (value w)) answer) : step (identicalQ (value v) (value w)) answer := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  rw [compare_eq_iff_eq.mpr same] at order
  exact rules.identical _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order
    (rules.identicalRankedEq _ _ _ kind)

theorem identical_apart_answer {v w : Value} (apart : rank v ≠ rank w) :
    step (identicalQ (value v) (value w)) (decisionIs (v.sameTerm w)) := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  have notEq : compare (rank v) (rank w) ≠ .eq := fun same => apart (compare_eq_iff_eq.mp same)
  rw [identical_apart apart]
  exact rules.identical _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order
    (rules.identicalRankedApart _ _ _ notEq)

omit rules in
theorem compare_isEq {α : Type} [LinearOrder α] (a b : α) : (compare a b == .eq) = decide (a = b) := by
  by_cases same : a = b
  · subst same; simp
  · have : compare a b ≠ .eq := fun h => same (compare_eq_iff_eq.mp h)
    simp [same, this]

omit rules in
theorem digits_isEq (m n : Nat) : (Hex.lexD (Nat.digits 16 m) (Nat.digits 16 n) == .eq) = decide (m = n) := by
  rw [lexD_isEq]
  by_cases same : m = n
  · subst same; simp
  · have : Nat.digits 16 m ≠ Nat.digits 16 n := fun digits => same (Nat.digits_inj_iff.mp digits)
    simp [same, this]

/-- **The identity of function references**: their codes, as words, and their slots. -/
theorem identicalFunction_answer (f f' : FunctionRef) :
    step (identicalFunctionQ (TermEncoding.function f) (TermEncoding.function f')) (decisionIs (decide (f = f'))) := by
  cases f with
  | lambda r =>
      cases f' with
      | lambda r' =>
          have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 r) (Nat.digits 16 r')
            (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
          have same : decide (FunctionRef.lambda r = .lambda r') =
              (Hex.lexD (Nat.digits 16 r) (Nat.digits 16 r') == .eq) := by
            rw [digits_isEq]; simp
          rw [same]
          exact rules.identicalFunctionLambda _ _ _ _ lex (rules.isEq _)
      | recursive g s =>
          rw [show decide (FunctionRef.lambda r = .recursive g s) = false by simp]
          exact rules.identicalFunctionLambdaRecursive _ _ _
  | recursive g s =>
      cases f' with
      | lambda r =>
          rw [show decide (FunctionRef.recursive g s = .lambda r) = false by simp]
          exact rules.identicalFunctionRecursiveLambda _ _ _
      | recursive g' s' =>
          have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 g) (Nat.digits 16 g')
            (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
          have slots := Radix16Arithmetic.countCompare_answer rules.toRules s s'
          have both := decisionBoth_answer rules (Hex.lexD (Nat.digits 16 g) (Nat.digits 16 g') == .eq)
            (compare s s' == .eq)
          have same : decide (FunctionRef.recursive g s = .recursive g' s') =
              ((Hex.lexD (Nat.digits 16 g) (Nat.digits 16 g') == .eq) && (compare s s' == .eq)) := by
            rw [digits_isEq, compare_isEq]; simp
          rw [same]
          exact rules.identicalFunctionRecursive _ _ _ _ _ _ _ _ _ _ _ lex (rules.isEq _) (countOf_answer rules s)
            (countOf_answer rules s') slots (rules.isEq _) both

/-- **The structural identity of values**: the identity judgment answers `Value.sameTerm`. -/
theorem identical_answer (v : Value) :
    ∀ w, step (identicalQ (value v) (value w)) (decisionIs (v.sameTerm w)) := by
  refine Value.rec
    (motive_1 := fun v => ∀ w, step (identicalQ (value v) (value w)) (decisionIs (v.sameTerm w)))
    (motive_2 := fun vs => ∀ ws,
      step (identicalFieldsQ (values vs) (values ws)) (decisionIs (Value.sameTerms vs ws)) ∧
      step (identicalEnvironmentQ (TermEncoding.environment vs) (TermEncoding.environment ws))
        (decisionIs (Value.sameTerms vs ws)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro datum w
    by_cases same : rank (.literal datum) = rank w
    · rcases datum with name | i | _ <;>
        rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      · refine identical_sameRank rules _ _ (by rfl) ?_
        have lex := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles name) (Hex.nibbles name')
          (Hex.nibbles_lt_16 name) (Hex.nibbles_lt_16 name')
        have result : Value.sameTerm (.literal (.atom name)) (.literal (.atom name')) =
            (Hex.lexD (Hex.nibbles name) (Hex.nibbles name') == .eq) := by
          rw [lexD_isEq]
          simp only [Hex.nibbles_eq_iff]
          by_cases equal : name = name' <;> simp [equal, Value.sameTerm]
        rw [result]
        exact rules.identicalKindAtom _ _ _ _ lex (rules.isEq _)
      · refine identical_sameRank rules _ _ (by rfl) ?_
        have order := integerCompare_answer rules i i'
        have result : Value.sameTerm (.literal (.integer i)) (.literal (.integer i')) = (compare i i' == .eq) := by
          rw [compare_isEq]; simp [Value.sameTerm]
        rw [result]
        exact rules.identicalKindInteger _ _ _ _ _ _ order (rules.isEq _)
      · exact identical_sameRank rules _ _ (by rfl) rules.identicalKindNil
    · exact identical_apart_answer rules same
  · intro identity w
    by_cases same : rank (.pid identity) = rank w
    · rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine identical_sameRank rules _ _ (by rfl) ?_
      have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 identity) (Nat.digits 16 identity')
        (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
      have result : Value.sameTerm (.pid identity) (.pid identity') =
          (Hex.lexD (Nat.digits 16 identity) (Nat.digits 16 identity') == .eq) := by
        rw [digits_isEq]; simp [Value.sameTerm]
      rw [result]
      exact rules.identicalKindPid _ _ _ _ lex (rules.isEq _)
    · exact identical_apart_answer rules same
  · intro fields ih w
    by_cases same : rank (.tuple fields) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      exact identical_sameRank rules _ _ (by rfl) (rules.identicalKindTuple _ _ _ (ih others).1)
    · exact identical_apart_answer rules same
  · intro head tail headIH tailIH w
    by_cases same : rank (.cons head tail) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      exact identical_sameRank rules _ _ (by rfl) (rules.identicalKindCons _ _ _ _ _ _ _ (headIH first)
        (tailIH rest) (decisionBoth_answer rules _ _))
    · exact identical_apart_answer rules same
  · intro arity reference captured ih w
    by_cases same : rank (.closure arity reference captured) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine identical_sameRank rules _ _ (by rfl) ?_
      have result : Value.sameTerm (.closure arity reference captured) (.closure arity' reference' captured') =
          (((compare arity arity' == .eq) && decide (reference = reference')) &&
            Value.sameTerms captured captured') := by
        rw [compare_isEq]; simp [Value.sameTerm]
      rw [result]
      exact rules.identicalKindClosure _ _ _ _ _ _ _ _ _ _ _ _ _ _ (countOf_answer rules arity)
        (countOf_answer rules arity') (Radix16Arithmetic.countCompare_answer rules.toRules arity arity') (rules.isEq _)
        (identicalFunction_answer rules reference reference') (ih captured').2 (decisionBoth_answer rules _ _)
        (decisionBoth_answer rules _ _)
    · exact identical_apart_answer rules same
  · intro ws
    cases ws with
    | nil => exact ⟨rules.identicalFieldsEmpty, rules.identicalEnvironmentEmpty⟩
    | cons first rest => exact ⟨rules.identicalFieldsShorter _ _, rules.identicalEnvironmentShorter _ _⟩
  · intro head tail headIH tailIH ws
    cases ws with
    | nil => exact ⟨rules.identicalFieldsLonger _ _, rules.identicalEnvironmentLonger _ _⟩
    | cons first rest =>
        exact ⟨rules.identicalFieldsMore _ _ _ _ _ _ _ (headIH first) (tailIH rest).1 (decisionBoth_answer rules _ _),
          rules.identicalEnvironmentMore _ _ _ _ _ _ _ (headIH first) (tailIH rest).2 (decisionBoth_answer rules _ _)⟩

/-- The answer of a comparison of terms: an order, or that an identity profile is required. -/
def compareResult : Except InternalError Ordering → Pattern
  | .ok o => compared o
  | .error (.comparisonProfileRequired l r) => compareProfile (value l) (value r)
  | .error _ => node "ErCompareUnanswered"

omit rules in
theorem compareNat_eq (a b : Nat) : compareNat a b = compare a b := by
  simp only [compareNat]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, compare_lt_iff_lt.mpr h]
  · simp
  · simp [not_lt.mpr (le_of_lt h), Nat.ne_of_gt h, compare_gt_iff_gt.mpr h]

omit rules in
theorem compareInt_eq (a b : Int) : compareInt a b = compare a b := by
  simp only [compareInt]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, compare_lt_iff_lt.mpr h]
  · simp
  · simp [not_lt.mpr (le_of_lt h), ne_of_gt h, compare_gt_iff_gt.mpr h]

omit rules in
/-- Terms of distinct ranks are ordered by their ranks. -/
theorem compareData_apart {v w : Value} (apart : rank v ≠ rank w) :
    compareData v w = .ok (compare (rank v) (rank w)) := by
  rw [← compareNat_eq]
  rcases v with (name | i | _) | identity | fields | ⟨head, tail⟩ | ⟨arity, reference, captured⟩ <;>
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
    simp_all [compareData, rank]

omit rules in
/-- **A comparison of terms fails only for want of an identity profile.** -/
theorem compareData_profile (v : Value) :
    ∀ w e, compareData v w = .error e → ∃ l r, e = .comparisonProfileRequired l r := by
  refine Value.rec
    (motive_1 := fun v => ∀ w e, compareData v w = .error e → ∃ l r, e = .comparisonProfileRequired l r)
    (motive_2 := fun vs => ∀ ws e, compareFields vs ws = .error e → ∃ l r, e = .comparisonProfileRequired l r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro datum w e failed
    rcases datum with name | i | _ <;>
      rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp [compareData] at failed
  · intro identity w e failed
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp [compareData] at failed
    split_ifs at failed
    exact ⟨_, _, (Except.error.inj failed).symm⟩
  · intro fields ih w e failed
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp [compareData] at failed
    split_ifs at failed
    exact ih _ _ failed
  · intro head tail headIH tailIH w e failed
    rcases w with (name' | i' | _) | identity' | fields' | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    cases found : compareData head first with
    | error e' =>
        rw [found] at failed
        simp only [bind, Except.bind] at failed
        exact headIH _ _ (found.trans (by rw [failed]))
    | ok o =>
        rw [found] at failed
        cases o
        · simp [bind, Except.bind, pure, Except.pure] at failed
        · exact tailIH _ _ failed
        · simp [bind, Except.bind, pure, Except.pure] at failed
  · intro arity reference captured _ w e failed
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
      simp only [compareData] at failed <;> try simp at failed
    split at failed
    · cases failed
    · cases failed
      exact ⟨_, _, rfl⟩
  · intro ws e failed
    cases ws <;> simp [compareFields] at failed
  · intro head tail headIH tailIH ws e failed
    cases ws with
    | nil => simp [compareFields] at failed
    | cons first rest =>
        simp only [compareFields] at failed
        cases found : compareData head first with
        | error e' =>
            rw [found] at failed
            simp only [bind, Except.bind] at failed
            exact headIH _ _ (found.trans (by rw [failed]))
        | ok o =>
            rw [found] at failed
            cases o
            · simp [bind, Except.bind, pure, Except.pure] at failed
            · exact tailIH _ _ failed
            · simp [bind, Except.bind, pure, Except.pure] at failed

theorem compareData_sameRank (v w : Value) (same : rank v = rank w) {answer : Pattern}
    (kind : step (compareKindQ (value v) (value w)) answer) : step (compareDataQ (value v) (value w)) answer := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  rw [compare_eq_iff_eq.mpr same] at order
  exact rules.compareData _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order
    (rules.compareRankedEq _ _ _ kind)


theorem compareData_apart_answer {v w : Value} (apart : rank v ≠ rank w) :
    step (compareDataQ (value v) (value w)) (compareIs (compareResult (compareData v w))) := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  have notEq : compare (rank v) (rank w) ≠ .eq := fun same => apart (compare_eq_iff_eq.mp same)
  rw [compareData_apart apart]
  exact rules.compareData _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order
    (rules.compareRankedApart _ _ _ notEq)

omit rules in
/-- The answer of a comparison read after the head of a cons or the first field of a tuple. -/
theorem compareThen_answer {x : Except InternalError Ordering} {rest : Except InternalError Ordering}
    {question : Pattern → Pattern} {answer : Pattern}
    (onEq : x = .ok .eq → step (question (compared .eq)) answer ∧ answer = compareIs (compareResult rest))
    (onApart : ∀ o, o ≠ .eq → step (question (compared o)) (compareIs (compared o)))
    (onProfile : ∀ l r, step (question (compareProfile l r)) (compareIs (compareProfile l r)))
    (profile : ∀ e, x = .error e → ∃ l r, e = .comparisonProfileRequired l r) :
    step (question (compareResult x))
      (compareIs (compareResult (do match ← x with | .eq => rest | order => pure order))) := by
  cases x with
  | error e =>
      obtain ⟨l, r, rfl⟩ := profile e rfl
      exact onProfile _ _
  | ok o =>
      cases o with
      | eq => obtain ⟨found, rfl⟩ := onEq rfl; exact found
      | lt => exact onApart .lt (by decide)
      | gt => exact onApart .gt (by decide)

/-- **The term order of Erlang**: the comparison judgment answers `compareData`, an order, or that an identity
profile is required. -/
theorem compareData_answer (v : Value) :
    ∀ w, step (compareDataQ (value v) (value w)) (compareIs (compareResult (compareData v w))) := by
  refine Value.rec
    (motive_1 := fun v => ∀ w, step (compareDataQ (value v) (value w)) (compareIs (compareResult (compareData v w))))
    (motive_2 := fun vs => ∀ ws,
      step (compareFieldsQ (values vs) (values ws)) (compareIs (compareResult (compareFields vs ws))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro datum w
    by_cases same : rank (.literal datum) = rank w
    · rcases datum with name | i | _ <;>
        rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      · refine compareData_sameRank rules _ _ (by rfl) ?_
        have lex := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles name) (Hex.nibbles name')
          (Hex.nibbles_lt_16 name) (Hex.nibbles_lt_16 name')
        rw [← Hex.compare_eq_lexD] at lex
        exact rules.compareKindAtom _ _ _ lex
      · refine compareData_sameRank rules _ _ (by rfl) ?_
        have order := integerCompare_answer rules i i'
        rw [← compareInt_eq] at order
        exact rules.compareKindInteger _ _ _ _ _ order
      · exact compareData_sameRank rules _ _ (by rfl) rules.compareKindNil
    · exact compareData_apart_answer rules same
  · intro identity w
    by_cases same : rank (.pid identity) = rank w
    · rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine compareData_sameRank rules _ _ (by rfl) ?_
      have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 identity) (Nat.digits 16 identity')
        (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
      refine rules.compareKindPid _ _ _ _ lex ?_
      by_cases equal : identity = identity'
      · subst equal
        rw [(Hex.lexD_eq_eq_iff _ _).mpr rfl]
        simpa [compareData, compareResult] using rules.comparePidsEq _ _
      · have apart : Hex.lexD (Nat.digits 16 identity) (Nat.digits 16 identity') ≠ .eq := by
          rw [Ne, Hex.lexD_eq_eq_iff]
          intro digits
          exact equal (by rw [← Nat.ofDigits_digits 16 identity, digits, Nat.ofDigits_digits])
        have result : compareData (.pid identity) (.pid identity') =
            .error (.comparisonProfileRequired (.pid identity) (.pid identity')) := by simp [compareData, equal]
        rw [result]
        exact rules.comparePidsApart _ _ _ apart
    · exact compareData_apart_answer rules same
  · intro fields ih w
    by_cases same : rank (.tuple fields) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine compareData_sameRank rules _ _ (by rfl) ?_
      refine rules.compareKindTuple _ _ _ _ _ _ (valuesLength_answer rules fields) (valuesLength_answer rules others)
        (Radix16Arithmetic.countCompare_answer rules.toRules _ _) ?_
      by_cases lengths : fields.length = others.length
      · rw [compare_eq_iff_eq.mpr lengths]
        simpa [compareData, lengths] using rules.compareTuplesEq _ _ _ (ih others)
      · have apart : compare fields.length others.length ≠ .eq := fun h => lengths (compare_eq_iff_eq.mp h)
        simpa [compareData, lengths, compareResult, compareNat_eq] using rules.compareTuplesApart _ _ _ apart
    · exact compareData_apart_answer rules same
  · intro head tail headIH tailIH w
    by_cases same : rank (.cons head tail) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine compareData_sameRank rules _ _ (by rfl) ?_
      refine rules.compareKindCons _ _ _ _ _ _ (headIH first) ?_
      exact compareThen_answer (question := fun x => compareConsThenQ x (value tail) (value rest))
        (fun _ => ⟨rules.compareConsThenEq _ _ _ (tailIH rest), rfl⟩)
        (fun o apart => rules.compareConsThenApart _ _ _ apart) (fun l r => rules.compareConsThenProfile _ _ _ _)
        (fun e => compareData_profile head first e)
    · exact compareData_apart_answer rules same
  · intro arity reference captured _ w
    by_cases same : rank (.closure arity reference captured) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine compareData_sameRank rules _ _ (by rfl)
        (rules.compareKindClosure _ _ _ _ _ _ _ _
          (identical_answer rules (.closure arity reference captured) (.closure arity' reference' captured')) ?_)
      cases identical : (Value.closure arity reference captured).sameTerm (.closure arity' reference' captured')
      · simp only [compareData, identical, Bool.false_eq_true, ↓reduceIte, compareResult]
        exact rules.compareIdenticalNo _ _
      · simp only [compareData, identical, ↓reduceIte, compareResult]
        exact rules.compareIdenticalYes _ _
    · exact compareData_apart_answer rules same
  · intro ws
    cases ws with
    | nil => exact rules.compareFieldsEmpty
    | cons first rest => exact rules.compareFieldsShorter _ _
  · intro head tail headIH tailIH ws
    cases ws with
    | nil => exact rules.compareFieldsLonger _ _
    | cons first rest =>
        refine rules.compareFieldsMore _ _ _ _ _ _ (headIH first) ?_
        exact compareThen_answer (question := fun x => compareFieldsThenQ x (values tail) (values rest))
          (fun _ => ⟨rules.compareFieldsThenEq _ _ _ (tailIH rest), rfl⟩)
          (fun o apart => rules.compareFieldsThenApart _ _ _ apart) (fun l r => rules.compareFieldsThenProfile _ _ _ _)
          (fun e => compareData_profile head first e)

/-! ## Data equality -/

/-- The answer of a data equality: whether the terms are the same, or that an identity profile is required. -/
def sameResult : Except InternalError Bool → Pattern
  | .ok b => sameAs b
  | .error (.comparisonProfileRequired l r) => sameProfile (value l) (value r)
  | .error _ => node "ErSameUnanswered"

omit rules in
/-- Terms of distinct ranks are distinct data. -/
theorem sameData_apart {v w : Value} (apart : rank v ≠ rank w) : sameData v w = .ok false := by
  rcases v with (name | i | _) | identity | fields | ⟨head, tail⟩ | ⟨arity, reference, captured⟩ <;>
    rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
    simp_all [sameData, rank] <;> rfl

theorem sameData_sameRank (v w : Value) (same : rank v = rank w) {answer : Pattern}
    (kind : step (sameKindQ (value v) (value w)) answer) : step (sameDataQ (value v) (value w)) answer := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  rw [compare_eq_iff_eq.mpr same] at order
  exact rules.sameData _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order (rules.sameRankedEq _ _ _ kind)

theorem sameData_apart_answer {v w : Value} (apart : rank v ≠ rank w) :
    step (sameDataQ (value v) (value w)) (sameIs (sameResult (sameData v w))) := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) (rank w)
  have notEq : compare (rank v) (rank w) ≠ .eq := fun same => apart (compare_eq_iff_eq.mp same)
  rw [sameData_apart apart]
  exact rules.sameData _ _ _ _ _ _ (rank_answer rules v) (rank_answer rules w) order (rules.sameRankedApart _ _ _ notEq)

/-- **Two data equalities combined in no order.** -/
theorem sameBoth_answer {x y : Except InternalError Bool}
    (first : ∀ e, x = .error e → ∃ l r, e = .comparisonProfileRequired l r)
    (second : ∀ e, y = .error e → ∃ l r, e = .comparisonProfileRequired l r) :
    step (sameBothQ (sameResult x) (sameResult y)) (sameIs (sameResult (sameBoth x y))) := by
  rcases x with e | (_ | _)
  · obtain ⟨l, r, rfl⟩ := first e rfl
    rcases y with e' | (_ | _)
    · obtain ⟨l', r', rfl⟩ := second e' rfl
      exact rules.sameBothProfileBoth _ _ _ _
    · exact rules.sameBothNoSecond _
    · exact rules.sameBothProfileFirst _ _
  · exact rules.sameBothNoFirst _
  · rcases y with e' | (_ | _)
    · obtain ⟨l', r', rfl⟩ := second e' rfl
      exact rules.sameBothProfileSecond _ _
    · exact rules.sameBothNoSecond _
    · exact rules.sameBothYes

/-- **The data equality of Erlang**: the equality judgment answers `sameData`, whether two terms are the same
datum, or that an identity profile is required. -/
theorem sameData_answer (v : Value) :
    ∀ w, step (sameDataQ (value v) (value w)) (sameIs (sameResult (sameData v w))) := by
  refine Value.rec
    (motive_1 := fun v => ∀ w, step (sameDataQ (value v) (value w)) (sameIs (sameResult (sameData v w))))
    (motive_2 := fun vs => ∀ ws, step (sameFieldsQ (values vs) (values ws)) (sameIs (sameResult (sameFields vs ws))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro datum w
    by_cases same : rank (.literal datum) = rank w
    · rcases datum with name | i | _ <;>
        rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      · refine sameData_sameRank rules _ _ (by rfl) ?_
        have lex := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles name) (Hex.nibbles name')
          (Hex.nibbles_lt_16 name) (Hex.nibbles_lt_16 name')
        have result : sameData (.literal (.atom name)) (.literal (.atom name')) =
            .ok (Hex.lexD (Hex.nibbles name) (Hex.nibbles name') == .eq) := by
          have beq : (Literal.atom name == Literal.atom name') =
              (Hex.lexD (Hex.nibbles name) (Hex.nibbles name') == .eq) := by
            show (name == name') = _
            rw [lexD_isEq]
            simp only [Hex.nibbles_eq_iff]
            by_cases equal : name = name' <;> simp [equal]
          simp only [sameData, beq]
        rw [result]
        exact rules.sameKindAtom _ _ _ lex (rules.isEq _)
      · refine sameData_sameRank rules _ _ (by rfl) ?_
        have order := integerCompare_answer rules i i'
        have result : sameData (.literal (.integer i)) (.literal (.integer i')) = .ok (compare i i' == .eq) := by
          have beq : (Literal.integer i == Literal.integer i') = (compare i i' == .eq) := by
            show (i == i') = _
            by_cases equal : i = i'
            · subst equal; simp
            · have : compare i i' ≠ .eq := fun h => equal (compare_eq_iff_eq.mp h)
              simp [equal, this]
          simp only [sameData, beq]
        rw [result]
        exact rules.sameKindInteger _ _ _ _ _ order (rules.isEq _)
      · exact sameData_sameRank rules _ _ (by rfl) rules.sameKindNil
    · exact sameData_apart_answer rules same
  · intro identity w
    by_cases same : rank (.pid identity) = rank w
    · rcases w with (name' | i' | _) | identity' | fields' | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine sameData_sameRank rules _ _ (by rfl) ?_
      have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 identity) (Nat.digits 16 identity')
        (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
      have result : sameData (.pid identity) (.pid identity') =
          .ok (Hex.lexD (Nat.digits 16 identity) (Nat.digits 16 identity') == .eq) := by
        rw [lexD_isEq]
        simp only [sameData]
        by_cases equal : identity = identity'
        · subst equal; simp
        · have : Nat.digits 16 identity ≠ Nat.digits 16 identity' := fun digits =>
            equal (by rw [← Nat.ofDigits_digits 16 identity, digits, Nat.ofDigits_digits])
          simp [equal, this]
      rw [result]
      exact rules.sameKindPid _ _ _ lex (rules.isEq _)
    · exact sameData_apart_answer rules same
  · intro fields ih w
    by_cases same : rank (.tuple fields) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨head', tail'⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      exact sameData_sameRank rules _ _ (by rfl) (rules.sameKindTuple _ _ _ (ih others))
    · exact sameData_apart_answer rules same
  · intro head tail headIH tailIH w
    by_cases same : rank (.cons head tail) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine sameData_sameRank rules _ _ (by rfl) ?_
      exact rules.sameKindCons _ _ _ _ _ _ _ (headIH first) (tailIH rest)
        (sameBoth_answer rules (sameData_error head first) (sameData_error tail rest))
    · exact sameData_apart_answer rules same
  · intro arity reference captured _ w
    by_cases same : rank (.closure arity reference captured) = rank w
    · rcases w with (name' | i' | _) | identity' | others | ⟨first, rest⟩ | ⟨arity', reference', captured'⟩ <;>
        simp [rank] at same
      refine sameData_sameRank rules _ _ (by rfl)
        (rules.sameKindClosure _ _ _ _ _ _ _ _
          (identical_answer rules (.closure arity reference captured) (.closure arity' reference' captured')) ?_)
      cases identical : (Value.closure arity reference captured).sameTerm (.closure arity' reference' captured')
      · simp only [sameData, identical, Bool.false_eq_true, ↓reduceIte, sameResult]
        exact rules.sameIdenticalNo _ _
      · simp only [sameData, identical, ↓reduceIte, sameResult]
        exact rules.sameIdenticalYes _ _
    · exact sameData_apart_answer rules same
  · intro ws
    cases ws with
    | nil => exact rules.sameFieldsEmpty
    | cons first rest => exact rules.sameFieldsShorter _ _
  · intro head tail headIH tailIH ws
    cases ws with
    | nil => exact rules.sameFieldsLonger _ _
    | cons first rest =>
        exact rules.sameFieldsMore _ _ _ _ _ _ _ (headIH first) (tailIH rest)
          (sameBoth_answer rules (sameData_error head first)
            (fun e failed => sameData_error (.tuple tail) (.tuple rest) e failed))

/-! ## Boolean views, proper lists and function arities -/

omit rules in
theorem boolean?_eq_some {v : Value} {b : Bool} (viewed : boolean? v = some b) :
    v = .literal (.atom (if b then "true" else "false")) := by
  rcases v with (name | i | _) | identity | fields | ⟨head, tail⟩ | ⟨arity, reference, captured⟩ <;>
    simp [boolean?] at viewed
  · split at viewed <;> simp_all

theorem asBool_answer {v : Value} {b : Bool} (viewed : boolean? v = some b) :
    step (asBoolQ (value v)) (boolViewIs b) := by
  rw [boolean?_eq_some viewed]
  cases b with
  | true =>
      simp only [ite_true]
      have lex := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles "true") trueWord
        (Hex.nibbles_lt_16 _) (Hex.nibbles_lt_16 _)
      have same : Hex.lexD (Hex.nibbles "true") trueWord = .eq := (Hex.lexD_eq_eq_iff _ _).mpr rfl
      rw [same] at lex
      exact rules.asBoolAtom _ _ _ lex (rules.asBoolThenEq _)
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      have lex := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles "false") trueWord
        (Hex.nibbles_lt_16 _) (Hex.nibbles_lt_16 _)
      have below : Hex.lexD (Hex.nibbles "false") trueWord = .lt := by decide +kernel
      rw [below] at lex
      have itself := Radix16Arithmetic.lex_answer rules.toRules (Hex.nibbles "false") falseWord
        (Hex.nibbles_lt_16 _) (Hex.nibbles_lt_16 _)
      have same : Hex.lexD (Hex.nibbles "false") falseWord = .eq := (Hex.lexD_eq_eq_iff _ _).mpr rfl
      rw [same] at itself
      exact rules.asBoolAtom _ _ _ lex (rules.asBoolThenApart _ _ (by decide) itself)

theorem properList_answer (v : Value) : step (properListQ (value v)) (decisionIs v.isProperList) := by
  refine Value.rec (motive_1 := fun v => step (properListQ (value v)) (decisionIs v.isProperList))
    (motive_2 := fun _ => True) ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) v
  · intro datum
    have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank (.literal datum)) 5
    cases datum with
    | nil => exact rules.properList _ _ _ _ (rank_answer rules _) order (rules.properListRankedEq _)
    | _ => exact rules.properList _ _ _ _ (rank_answer rules _) order (rules.properListRankedLt _)
  · intro identity
    exact rules.properList _ _ _ _ (rank_answer rules _)
      (Radix16Arithmetic.countCompare_answer rules.toRules _ 5) (rules.properListRankedLt _)
  · intro fields _
    exact rules.properList _ _ _ _ (rank_answer rules _)
      (Radix16Arithmetic.countCompare_answer rules.toRules _ 5) (rules.properListRankedLt _)
  · intro head tail _ tailIH
    exact rules.properList _ _ _ _ (rank_answer rules _)
      (Radix16Arithmetic.countCompare_answer rules.toRules _ 5) (rules.properListRankedGt _ _ _ tailIH)
  · intro arity reference captured _
    exact rules.properList _ _ _ _ (rank_answer rules _)
      (Radix16Arithmetic.countCompare_answer rules.toRules _ 5) (rules.properListRankedLt _)

/-- Whether a value is a function of the arity a nonnegative integer names. -/
def ofArity (v : Value) (arity : Nat) : Bool := match v with
  | .closure expected _ _ => arity == expected
  | _ => false

theorem closureArity_answer (v : Value) (arity : Nat) :
    step (closureArityQ (value v) (number arity)) (decisionIs (ofArity v arity)) := by
  have order := Radix16Arithmetic.countCompare_answer rules.toRules (rank v) 2
  refine rules.closureArity _ _ _ _ _ (rank_answer rules v) order ?_
  rcases v with (name | i | _) | identity | fields | ⟨head, tail⟩ | ⟨expected, reference, captured⟩
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · exact rules.closureArityRankedApart _ _ _ (by simp only [rank]; decide)
  · have lex := Radix16Arithmetic.lex_answer rules.toRules (Nat.digits 16 expected) (Nat.digits 16 arity)
      (Radix16Arithmetic.digital_digits _) (Radix16Arithmetic.digital_digits _)
    have result : ofArity (.closure expected reference captured) arity =
        (Hex.lexD (Nat.digits 16 expected) (Nat.digits 16 arity) == .eq) := by
      rw [lexD_isEq]
      by_cases equal : expected = arity
      · subst equal; simp [ofArity]
      · have : Nat.digits 16 expected ≠ Nat.digits 16 arity := fun digits =>
          equal (by rw [← Nat.ofDigits_digits 16 expected, digits, Nat.ofDigits_digits])
        simp [ofArity, this, Ne.symm equal]
    rw [result]
    exact rules.closureArityRankedEq _ _ _ _ _ _ _ (countOf_answer rules expected)
      (Radix16Arithmetic.ofCount_answer rules.toRules expected) lex (rules.isEq _)

/-! ## Applications of the primitives -/

/-- The answer of an application of a primitive: its value, or that an identity profile is required. -/
def primitiveResult : Except InternalError (Except Fault Value) → Pattern
  | .ok (.ok v) => primitiveValue (value v)
  | .error (.comparisonProfileRequired l r) => primitiveProfile (value l) (value r)
  | _ => node "ErPrimitiveUnanswered"

theorem equality_answer (polarity : Bool) (l r : Value) :
    step (equalityQ polarity (sameResult (sameData l r)))
      (primitiveIs (primitiveResult
        (do let same ← sameData l r; pure (.ok (boolean (if polarity then same else !same)))))) := by
  cases found : sameData l r with
  | error e =>
      obtain ⟨a, b, rfl⟩ := sameData_error l r e found
      exact rules.equalityProfile _ _ _
  | ok same =>
      have := rules.equality polarity same
      cases polarity <;> cases same <;> exact this

theorem ordering_answer {op : Primitive} (isOrder : IsOrderOperator op) (l r : Value)
    (predicate : Ordering → Bool) (agrees : ∀ o, predicate o = holds op o) :
    step (orderingQ op (compareResult (compareData l r)))
      (primitiveIs (primitiveResult (do pure (.ok (boolean (predicate (← compareData l r))))))) := by
  cases found : compareData l r with
  | error e =>
      obtain ⟨a, b, rfl⟩ := compareData_profile l r e found
      exact rules.orderingProfile _ _ _ isOrder
  | ok o =>
      have := rules.ordering op o isOrder
      rw [← agrees] at this
      exact this

theorem test_answer {op : Primitive} {k : Nat} (isTest : IsTypeTest op k) (v : Value) :
    step (applyQ op (valueList [value v]))
      (primitiveIs (primitiveValue (value (boolean (compare (rank v) k == .eq))))) :=
  rules.applyTest op k (value v) _ _ isTest (rank_answer rules v)
      (Radix16Arithmetic.countCompare_answer rules.toRules _ k)
    (rules.isEq _) (rules.booleanOf _)

theorem boolean_answer {op : Primitive} (isBool : IsBoolOperator op) {l r : Value} {x y : Bool}
    (left : boolean? l = some x) (right : boolean? r = some y) :
    step (applyQ op (valueList [value l, value r]))
      (primitiveIs (primitiveValue (value (boolean (boolOperation op x y))))) :=
  rules.applyBoolean op _ _ _ _ _ isBool (asBool_answer rules left) (asBool_answer rules right)
    (rules.boolOperationTable _ _ _ isBool)

/-- **The application of a primitive answers `Primitive.eval`**: the value it returns, or that an identity profile
is required, wherever it does not fault. -/
theorem apply_answer (op : Primitive) (args : List Value) (answered : ∀ f, Primitive.eval op args ≠ .ok (.error f)) :
    step (applyQ op (values args)) (primitiveIs (primitiveResult (Primitive.eval op args))) := by
  generalize evaluated : Primitive.eval op args = result at answered ⊢
  cases op <;> simp only [Primitive.eval] at evaluated
  case add =>
    split at evaluated
    · rename_i a b; subst evaluated
      exact rules.applyArithmetic .add _ _ _ _ _ (.inl rfl) (integerAdd_answer rules a b)
    · subst evaluated; exact (answered _ rfl).elim
  case subtract =>
    split at evaluated
    · rename_i a b; subst evaluated
      exact rules.applyArithmetic .subtract _ _ _ _ _ (.inr (.inl rfl)) (integerSubtract_answer rules a b)
    · subst evaluated; exact (answered _ rfl).elim
  case multiply =>
    split at evaluated
    · rename_i a b; subst evaluated
      exact rules.applyArithmetic .multiply _ _ _ _ _ (.inr (.inr rfl)) (integerMultiply_answer rules a b)
    · subst evaluated; exact (answered _ rfl).elim
  case divide | remainder =>
    split at evaluated
    · rename_i a b
      split at evaluated
      · subst evaluated; exact (answered _ rfl).elim
      · rename_i zero
        subst evaluated
        obtain ⟨y, ys, shape⟩ : ∃ y ys, Nat.digits 16 b.natAbs = y :: ys :=
          ⟨_, _, Hex.digits_of_pos (Int.natAbs_pos.mpr zero)⟩
        first
          | (have answer := integerDivide_answer rules a b
             simp only [number, shape] at answer
             have applied := rules.applyDivision .divide _ _ _ y ys _ (.inl rfl) answer
             show step (applyQ .divide (valueList [integerTerm _ _, integerTerm (sign (decide (b < 0)))
               (word (Nat.digits 16 b.natAbs))])) _
             rw [shape]
             exact applied)
          | (have answer := integerRemainder_answer rules a b
             simp only [number, shape] at answer
             have applied := rules.applyDivision .remainder _ _ _ y ys _ (.inr rfl) answer
             show step (applyQ .remainder (valueList [integerTerm _ _, integerTerm (sign (decide (b < 0)))
               (word (Nat.digits 16 b.natAbs))])) _
             rw [shape]
             exact applied)
    · subst evaluated; exact (answered _ rfl).elim
  case negate =>
    split at evaluated
    · rename_i a; subst evaluated
      exact rules.applyNegate _ _ _ (integerNegate_answer rules a)
    · subst evaluated; exact (answered _ rfl).elim
  case equal | different =>
    split at evaluated
    · rename_i l r; subst evaluated
      first
        | exact rules.applyEquality .equal true (value l) (value r) _ _ (.inl ⟨rfl, rfl⟩) (sameData_answer rules l r)
            (equality_answer rules true l r)
        | exact rules.applyEquality .different false (value l) (value r) _ _ (.inr ⟨rfl, rfl⟩)
            (sameData_answer rules l r) (equality_answer rules false l r)
    · subst evaluated; exact (answered _ rfl).elim
  case less | lessEqual | greater | greaterEqual =>
    split at evaluated
    · rename_i l r; subst evaluated
      first
        | exact rules.applyOrder .less _ _ _ _ (.inl rfl) (compareData_answer rules l r)
            (ordering_answer rules (.inl rfl) l r _ fun o => by cases o <;> rfl)
        | exact rules.applyOrder .lessEqual _ _ _ _ (.inr (.inl rfl)) (compareData_answer rules l r)
            (ordering_answer rules (.inr (.inl rfl)) l r _ fun o => by cases o <;> rfl)
        | exact rules.applyOrder .greater _ _ _ _ (.inr (.inr (.inl rfl))) (compareData_answer rules l r)
            (ordering_answer rules (.inr (.inr (.inl rfl))) l r _ fun o => by cases o <;> rfl)
        | exact rules.applyOrder .greaterEqual _ _ _ _ (.inr (.inr (.inr rfl))) (compareData_answer rules l r)
            (ordering_answer rules (.inr (.inr (.inr rfl))) l r _ fun o => by cases o <;> rfl)
    · subst evaluated; exact (answered _ rfl).elim
  case isInteger | isAtom | isTuple | isPid | isFunction =>
    split at evaluated
    · rename_i v; subst evaluated
      rcases v with (n | i | _) | identity | fields | ⟨head, tail⟩ | ⟨arity, reference, captured⟩ <;>
      first
        | exact test_answer rules (op := .isInteger) (k := 0) (.inl ⟨rfl, rfl⟩) _
        | exact test_answer rules (op := .isAtom) (k := 1) (.inr (.inl ⟨rfl, rfl⟩)) _
        | exact test_answer rules (op := .isFunction) (k := 2) (.inr (.inr (.inl ⟨rfl, rfl⟩))) _
        | exact test_answer rules (op := .isPid) (k := 3) (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) _
        | exact test_answer rules (op := .isTuple) (k := 4) (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))) _
    · subst evaluated; exact (answered _ rfl).elim
  case isList =>
    split at evaluated
    · rename_i v; subst evaluated
      exact rules.applyIsList (value v) _ (properList_answer rules v) (rules.booleanOf _)
    · subst evaluated; exact (answered _ rfl).elim
  case isFunctionArity =>
    split at evaluated
    · rename_i v arity
      split at evaluated
      · subst evaluated; exact (answered _ rfl).elim
      · rename_i nonnegative
        subst evaluated
        have term : value (.literal (.integer arity)) = integerTerm (sign false)
            (word (Nat.digits 16 arity.natAbs)) := by
          show integer arity = _
          rw [integer_eq, show decide (arity < 0) = false by simpa using nonnegative]
        have answer := rules.applyIsFunctionArity (value v) (Nat.digits 16 arity.natAbs) _
          (closureArity_answer rules v arity.natAbs) (rules.booleanOf _)
        show step (applyQ .isFunctionArity (valuesCons (value v) (valuesCons (value (.literal (.integer arity)))
          valuesNil))) _
        rw [term]
        rcases v with (n | i | _) | identity | fields | ⟨head, tail⟩ | ⟨expected, reference, captured⟩ <;>
          try exact answer
        have key : ofArity (.closure expected reference captured) arity.natAbs = decide (arity = (expected : Int)) := by
          simp only [ofArity]
          have cast : (arity.natAbs : Int) = arity := Int.natAbs_of_nonneg (by simpa using nonnegative)
          by_cases same : arity.natAbs = expected
          · have : arity = (expected : Int) := by rw [← cast, same]
            simp [this]
          · have : arity ≠ (expected : Int) := fun h => same (by rw [← Int.natCast_inj, cast, h])
            simp [same, this]
        rw [key] at answer
        exact answer
    · subst evaluated; exact (answered _ rfl).elim
  case andBool | orBool | xorBool =>
    split at evaluated
    · rename_i l r
      split at evaluated
      · rename_i x y left right; subst evaluated
        first
          | exact boolean_answer rules (op := .andBool) (.inl rfl) left right
          | exact boolean_answer rules (op := .orBool) (.inr (.inl rfl)) left right
          | exact boolean_answer rules (op := .xorBool) (.inr (.inr rfl)) left right
      · subst evaluated; exact (answered _ rfl).elim
    · subst evaluated; exact (answered _ rfl).elim
  case notBool =>
    split at evaluated
    · rename_i v
      split at evaluated
      · rename_i x viewed; subst evaluated
        exact rules.applyNot (value v) x _ (asBool_answer rules viewed) (rules.boolNot x)
      · subst evaluated; exact (answered _ rfl).elim
    · subst evaluated; exact (answered _ rfl).elim

/-! ## The faults -/

/-- The fault of an operator applied outside its domain: `badarith` for the arithmetic operators, `badarg` for the
others. -/
def faultOf : Primitive → Fault
  | .add | .subtract | .multiply | .divide | .remainder | .negate => .badarith
  | _ => .badarg

omit rules in
/-- **The fault of a primitive is a function of its operator alone.** -/
theorem eval_fault {op : Primitive} {args : List Value} {f : Fault}
    (faulted : Primitive.eval op args = .ok (.error f)) :
    f = faultOf op := by
  cases op <;> simp only [Primitive.eval] at faulted <;> (repeat' split at faulted) <;>
    first
      | (cases faulted; rfl)
      | (simp at faulted)


namespace Controls

omit rules

/-- **Closure alone fixes no answer**: the full relation is closed under every rule of both modules. -/
theorem full_relation_closed : Rules (fun _ _ => True) := by
  exact { Radix16Arithmetic.Controls.full_relation_closed with
    rankInteger := by intros; trivial, rankAtom := by intros; trivial, rankClosure := by intros; trivial,
    rankPid := by intros; trivial, rankTuple := by intros; trivial, rankNil := trivial, rankCons := by intros; trivial,
    valuesLengthNil := trivial, valuesLengthCons := by intros; trivial, countOfZero := trivial,
    countOfSucc := by intros; trivial, isEq := by intros; trivial, booleanOf := by intros; trivial,
    makeIntegerZero := by intros; trivial, makeIntegerMore := by intros; trivial,
    integerAddSame := by intros; trivial, integerAddMixed := by intros; trivial,
    integerDifferenceGt := by intros; trivial, integerDifferenceLt := by intros; trivial,
    integerDifferenceEq := by intros; trivial, integerNegateZero := by intros; trivial,
    integerNegateMore := by intros; trivial, integerSubtract := by intros; trivial,
    integerMultiply := by intros; trivial, integerDivide := by intros; trivial,
    integerRemainder := by intros; trivial, integerCompareNonnegative := by intros; trivial,
    integerCompareNegative := by intros; trivial, integerCompareMixed := by intros; trivial,
    compareData := by intros; trivial, compareRankedApart := by intros; trivial,
    compareRankedEq := by intros; trivial, compareKindInteger := by intros; trivial,
    compareKindAtom := by intros; trivial, compareKindPid := by intros; trivial,
    comparePidsEq := by intros; trivial, comparePidsApart := by intros; trivial,
    compareKindClosure := by intros; trivial, compareIdenticalYes := by intros; trivial,
    compareIdenticalNo := by intros; trivial, compareKindTuple := by intros; trivial,
    compareTuplesEq := by intros; trivial, compareTuplesApart := by intros; trivial, compareKindNil := trivial,
    compareKindCons := by intros; trivial, compareConsThenEq := by intros; trivial,
    compareConsThenApart := by intros; trivial, compareConsThenProfile := by intros; trivial,
    compareFieldsEmpty := trivial, compareFieldsShorter := by intros; trivial,
    compareFieldsLonger := by intros; trivial, compareFieldsMore := by intros; trivial,
    compareFieldsThenEq := by intros; trivial, compareFieldsThenApart := by intros; trivial,
    compareFieldsThenProfile := by intros; trivial, sameData := by intros; trivial,
    sameRankedApart := by intros; trivial, sameRankedEq := by intros; trivial,
    sameKindInteger := by intros; trivial, sameKindAtom := by intros; trivial, sameKindPid := by intros; trivial,
    sameKindClosure := by intros; trivial, sameIdenticalYes := by intros; trivial,
    sameIdenticalNo := by intros; trivial, sameKindTuple := by intros; trivial, sameKindNil := trivial,
    sameKindCons := by intros; trivial, sameBothNoFirst := by intros; trivial, sameBothNoSecond := by intros; trivial,
    sameBothYes := trivial, sameBothProfileFirst := by intros; trivial, sameBothProfileSecond := by intros; trivial,
    sameBothProfileBoth := by intros; trivial, sameFieldsEmpty := trivial, sameFieldsShorter := by intros; trivial,
    sameFieldsLonger := by intros; trivial, sameFieldsMore := by intros; trivial,
    identical := by intros; trivial, identicalRankedApart := by intros; trivial,
    identicalRankedEq := by intros; trivial, identicalKindInteger := by intros; trivial,
    identicalKindAtom := by intros; trivial, identicalKindPid := by intros; trivial, identicalKindNil := trivial,
    identicalKindCons := by intros; trivial, identicalKindTuple := by intros; trivial,
    identicalKindClosure := by intros; trivial, identicalFunctionLambda := by intros; trivial,
    identicalFunctionRecursive := by intros; trivial, identicalFunctionLambdaRecursive := by intros; trivial,
    identicalFunctionRecursiveLambda := by intros; trivial, identicalFieldsEmpty := trivial,
    identicalFieldsShorter := by intros; trivial, identicalFieldsLonger := by intros; trivial,
    identicalFieldsMore := by intros; trivial, identicalEnvironmentEmpty := trivial,
    identicalEnvironmentShorter := by intros; trivial, identicalEnvironmentLonger := by intros; trivial,
    identicalEnvironmentMore := by intros; trivial, decisionBothYes := trivial,
    decisionBothNoFirst := by intros; trivial, decisionBothNoSecond := by intros; trivial,
    asBoolAtom := by intros; trivial,
    asBoolThenEq := by intros; trivial, asBoolThenApart := by intros; trivial, properList := by intros; trivial,
    properListRankedLt := by intros; trivial, properListRankedEq := by intros; trivial,
    properListRankedGt := by intros; trivial, closureArity := by intros; trivial,
    closureArityRankedApart := by intros; trivial, closureArityRankedEq := by intros; trivial,
    applyArithmetic := by intros; trivial, applyDivision := by intros; trivial, applyNegate := by intros; trivial,
    applyEquality := by intros; trivial, equality := by intros; trivial, equalityProfile := by intros; trivial,
    applyOrder := by intros; trivial, ordering := by intros; trivial, orderingProfile := by intros; trivial,
    applyTest := by intros; trivial, applyIsList := by intros; trivial,
    applyIsFunctionArity := by intros; trivial, applyBoolean := by intros; trivial,
    boolOperationTable := by intros; trivial, applyNot := by intros; trivial, boolNot := by intros; trivial }

/-- The faults of `badarith` and `badarg` are exactly those of the operators' two classes. -/
example : faultOf .divide = .badarith ∧ faultOf .less = .badarg ∧ faultOf .notBool = .badarg := ⟨rfl, rfl, rfl⟩

/-- Division by zero faults, with the operator's fault. -/
example : Primitive.eval .divide [.literal (.integer 7), .literal (.integer 0)] = .ok (.error (faultOf .divide)) := rfl

/-- Ordering two distinct pids requires an identity profile; equal pids are ordered. -/
example : compareData (.pid 1) (.pid 2) = .error (.comparisonProfileRequired (.pid 1) (.pid 2)) := rfl
example : compareData (.pid 1) (.pid 1) = .ok .eq := rfl

end Controls

end Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives

#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.apply_answer
#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareData_answer
#print axioms Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.sameData_answer
