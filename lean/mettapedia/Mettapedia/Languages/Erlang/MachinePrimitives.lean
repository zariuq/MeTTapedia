module

public import Mettapedia.Languages.Erlang.MachineClauses

/-!
# The application of a primitive as dispatch groups

`ErApplyPrimitive(op, args)` answers `Primitive.eval op args` (`primitiveOutcome`): the value, the fault, or that an
identity profile is required. It is two levels of dispatch:

* an exclusive group on the operator, one arm per operator, handing the arguments to the operator's own question
  `ErApply⟨Op⟩(args)` (operators are pairwise apart, so this group needs no order and no complement);
* a small group per operator, reading the shape of the arguments and asking the primitives module's judgments:
  integer arithmetic, data equality, the term order, proper lists and function arities, and the machine's boolean view
  (`ErBooleanView`, `boolean?`). An operator applied outside its domain falls to its own default, its fault:
  `badarith` for arithmetic, `badarg` otherwise.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node nibble word orderIs lexQ)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision sameDataQ sameIs sameAs sameProfile sameResult
  valueIs decisionIs compareIs compareResult primitiveIs primitiveValue primitiveProfile primitiveResult boolView holds
  boolOperation ofArity)

/-! ## The boolean view -/

/-- The answer shape of an equal comparison of words. -/
def equalOrder : Shape String := .con "R16OrderIs" [.con "R16Eq" []]

/-- A premise that the first binding is the word of a name. -/
def isWord (name : String) : Premise machine Pattern :=
  ⟨[0], fun xs => node "R16Lex" [read xs 0, word (Hex.nibbles name)], .orderJ, equalOrder⟩

/-- An atom whose word is that of `true`. -/
def viewTrue : MArm :=
  ⟨"ViewTrue", .con "ErBooleanView" [.con "ErAtom" [.hole]], [isWord "true"], fun _ => node "ErBoolean" [boolView true]⟩

/-- An atom whose word is that of `false`. -/
def viewFalse : MArm :=
  ⟨"ViewFalse", .con "ErBooleanView" [.con "ErAtom" [.hole]], [isWord "false"],
    fun _ => node "ErBoolean" [boolView false]⟩

/-- `ErBooleanView(_) ~> ErNotBoolean`. -/
def viewNone : MArm := ⟨"ViewNone", .con "ErBooleanView" [.hole], [], fun _ => node "ErNotBoolean"⟩

/-- **The boolean view of a value** (`boolean?`). -/
def booleanViewGroup : Group machine String := ⟨"ErBooleanView", [viewTrue, viewFalse, viewNone]⟩

theorem lexD_nibbles (a b : String) : (Hex.lexD (Hex.nibbles a) (Hex.nibbles b) = .eq) ↔ a = b := by
  rw [Hex.lexD_eq_eq_iff]
  exact Hex.nibbles_eq_iff a b

theorem run_equalOrder {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {o : Ordering} (answered : answer (p.ask σ) = some (orderIs o)) (shape : p.shape = equalOrder) :
    run answer (p :: rest) σ = if o = .eq then run answer rest σ else .fails := by
  cases o
  · have unfitted : p.shape.binds (V := terms) (orderIs .lt) = none := by rw [shape]; rfl
    exact run_misfit (V := terms) answer answered unfitted
  · have fitted : p.shape.binds (V := terms) (orderIs .eq) = some [] := by rw [shape]; rfl
    exact (run_fit (V := terms) answer answered fitted).trans (congrArg (run answer rest) (List.append_nil σ))
  · have unfitted : p.shape.binds (V := terms) (orderIs .gt) = none := by rw [shape]; rfl
    exact run_misfit (V := terms) answer answered unfitted

theorem run_equalOrder_eq {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {o : Ordering} (answered : answer (p.ask σ) = some (orderIs o)) (shape : p.shape = equalOrder) (equal : o = .eq) :
    run answer (p :: rest) σ = run answer rest σ := by
  rw [run_equalOrder answered shape]; simp [equal]

theorem run_equalOrder_ne {p : Premise machine Pattern} {rest : List (Premise machine Pattern)} {σ : List Pattern}
    {o : Ordering} (answered : answer (p.ask σ) = some (orderIs o)) (shape : p.shape = equalOrder) (differ : o ≠ .eq) :
    run answer (p :: rest) σ = .fails := by
  rw [run_equalOrder answered shape]; simp [differ]

theorem atomDigits_lex (name other : String) :
    answer (node "R16Lex" [word (Hex.nibbles name), word (Hex.nibbles other)]) =
      some (orderIs (Hex.lexD (Hex.nibbles name) (Hex.nibbles other))) :=
  answer_lex (atomDigits name) (atomDigits other)

theorem booleanView_dispatches (v : Value) : ∃ label,
    firstMatch answer booleanViewGroup.arms (node "ErBooleanView" [value v]) =
      .dispatched label (booleanViewA (boolean? v)) := by
  show ∃ label, firstMatch answer [viewTrue, viewFalse, viewNone] _ = _
  rcases v with ((name | i | _) | p | xs | ⟨h, t⟩ | ⟨n, f, e⟩)
  · by_cases named : name = "true"
    · subst named
      exact ⟨"ViewTrue", (firstMatch_fire (V := terms) (arm := viewTrue) answer rfl
        ((run_equalOrder_eq (p := isWord "true") (rest := []) (σ := [word (Hex.nibbles "true")])
          (atomDigits_lex _ _) rfl ((lexD_nibbles _ _).mpr rfl)).trans (run_nil (V := terms) answer _))).trans rfl⟩
    · have notTrue := run_equalOrder_ne (p := isWord "true") (rest := []) (σ := [word (Hex.nibbles name)])
        (atomDigits_lex name "true") rfl (fun same => named ((lexD_nibbles _ _).mp same))
      by_cases falseNamed : name = "false"
      · subst falseNamed
        refine ⟨"ViewFalse", (firstMatch_pass (V := terms) (arm := viewTrue) answer rfl notTrue).trans ?_⟩
        exact (firstMatch_fire (V := terms) (arm := viewFalse) answer rfl
          ((run_equalOrder_eq (p := isWord "false") (rest := []) (σ := [word (Hex.nibbles "false")])
            (atomDigits_lex _ _) rfl ((lexD_nibbles _ _).mpr rfl)).trans (run_nil (V := terms) answer _))).trans rfl
      · have none_ : boolean? (.literal (.atom name)) = none := by
          simp [boolean?, named, falseNamed]
        rw [none_]
        refine ⟨"ViewNone", (firstMatch_pass (V := terms) (arm := viewTrue) answer rfl notTrue).trans ?_⟩
        refine (firstMatch_pass (V := terms) (arm := viewFalse) answer rfl
          (run_equalOrder_ne (p := isWord "false") (rest := []) (σ := [word (Hex.nibbles name)])
            (atomDigits_lex name "false") rfl (fun same => falseNamed ((lexD_nibbles _ _).mp same)))).trans ?_
        exact firstMatch_fire (V := terms) (arm := viewNone) answer rfl (run_nil (V := terms) answer _)
  all_goals exact ⟨"ViewNone", by catch_all viewNone⟩


theorem booleanView_sound : ∀ arm ∈ booleanViewGroup.arms, arm.Sound machineValues answer "ErBooleanView" := by
  intro arm member
  simp only [booleanViewGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [viewTrue, List.mem_singleton] at premise
    subst premise
    exact ⟨by show WellSorted values .orderJ equalOrder; sorted, fun xs a answered => lex_conforms answered⟩
  · refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩
    simp only [viewFalse, List.mem_singleton] at premise
    subst premise
    exact ⟨by show WellSorted values .orderJ equalOrder; sorted, fun xs a answered => lex_conforms answered⟩
  · exact ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => by cases premise⟩

theorem lex_step {step : Pattern → Pattern → Prop} (rules :
    Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.Rules step) (xs ys : Digital) :
    step (node "R16Lex" [digitWord xs, digitWord ys]) (orderIs (Hex.lexD xs.1 ys.1)) :=
  Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.lex_answer rules.toRules xs.1 ys.1 xs.2 ys.2

theorem booleanView_complete {step : Pattern → Pattern → Prop}
    (closed : booleanViewGroup.Closed machineValues step)
        (rules : Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.Rules step) (v : Value) :
    step (node "ErBooleanView" [value v]) (booleanViewA (boolean? v)) := by
  obtain ⟨label, fired⟩ := booleanView_dispatches v
  refine Group.derives (g := booleanViewGroup) closed (ts := [value v]) rfl (.cons (conforms_value v) .nil)
    booleanView_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  intro arm member σ bound
  simp only [booleanViewGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rcases v with ((name | i | _) | p | xs | ⟨h, t⟩ | ⟨n, f, e⟩) <;> cases bound
    exact asked_closed (agrees_of (atomDigits_lex name "true") (lex_step rules (atomDigits name) (atomDigits "true")))
      trivial
  · rcases v with ((name | i | _) | p | xs | ⟨h, t⟩ | ⟨n, f, e⟩) <;> cases bound
    exact asked_closed (agrees_of (atomDigits_lex name "false")
      (lex_step rules (atomDigits name) (atomDigits "false"))) trivial
  · exact trivial

set_option maxRecDepth 100000 in
theorem booleanViewGroup_ruleCount : loweredRuleCount machineValues booleanViewGroup.arms = 20 := by decide


/-! ## Applications of primitives -/

open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (integerAddQ integerSubtractQ integerMultiplyQ
  integerDivideQ integerRemainderQ integerNegateQ booleanOfQ properListQ closureArityQ compareDataQ applyQ)

/-- The shape of an integer. -/
def intShape : Shape String := .con "ErInteger" [.hole, .hole]

/-- The shape of an argument vector. -/
def argsShape : List (Shape String) → Shape String
  | [] => .con "ErValuesNil" []
  | p :: ps => .con "ErValuesCons" [p, argsShape ps]

/-- An application of an operator to arguments of these shapes. -/
def applying (op : Primitive) (ps : List (Shape String)) : Shape String := .con (applyHead op) [argsShape ps]

/-- A premise whose answer is a value, which it binds. -/
def valuePremise (reads : List Nat) (ask : List (Option Pattern) → Pattern) : Premise machine Pattern :=
  ⟨reads, ask, .valueJ, .con "ErValueIs" [.hole]⟩

/-- Integer arithmetic on two integers. -/
def arithmeticArm (label : String) (op : Primitive) (ask : Pattern → Pattern → Pattern → Pattern → Pattern) : MArm :=
  ⟨label, applying op [intShape, intShape],
    [valuePremise [0, 1, 2, 3] fun xs => ask (read xs 0) (read xs 1) (read xs 2) (read xs 3)],
    fun σ => primitiveIs (primitiveValue (bound σ 4))⟩

/-- A divisor that is not zero: its magnitude's word follows the empty word. -/
def nonzero : Premise machine Pattern :=
  ⟨[3], fun xs => node "R16Lex" [read xs 0, word []], .orderJ, .con "R16OrderIs" [.con "R16Gt" []]⟩

/-- Integer division or remainder by a divisor that is not zero. -/
def divisionArm (label : String) (op : Primitive) (ask : Pattern → Pattern → Pattern → Pattern → Pattern) : MArm :=
  ⟨label, applying op [intShape, intShape],
    [nonzero, valuePremise [0, 1, 2, 3] fun xs => ask (read xs 0) (read xs 1) (read xs 2) (read xs 3)],
    fun σ => primitiveIs (primitiveValue (bound σ 4))⟩

/-- Negation of an integer. -/
def negateArm : MArm :=
  ⟨"PrimitiveNegate", applying .negate [intShape],
    [valuePremise [0, 1] fun xs => integerNegateQ (read xs 0) (read xs 1)],
    fun σ => primitiveIs (primitiveValue (bound σ 2))⟩

/-- The default of an operator: its fault. -/
def faultArm (label : String) (op : Primitive) (raised : Fault) : MArm :=
  ⟨label, .con (applyHead op) [.hole], [], fun _ => primitiveIs (node "ErPrimitiveFault" [fault raised])⟩

/-- Equality or difference of two values, by data equality. -/
def equalityArm (label : String) (op : Primitive) (polarity : Bool) : MArm :=
  ⟨label, applying op [.hole, .hole],
    [⟨[0, 1], fun xs => sameDataQ (read xs 0) (read xs 1), .sameJ, .con "ErSameIs" [.hole]⟩,
      ⟨[2], fun xs => node "ErEquality" [decision polarity, read xs 0], .primitiveJ, .hole⟩], fun σ => bound σ 3⟩

/-- An order test of two values, by the term order. -/
def orderingArm (label : String) (op : Primitive) : MArm :=
  ⟨label, applying op [.hole, .hole],
    [⟨[0, 1], fun xs => compareDataQ (read xs 0) (read xs 1), .compareJ, .con "ErCompareIs" [.hole]⟩,
      ⟨[2], fun xs => node "ErOrdering" [primitive op, read xs 0], .primitiveJ, .hole⟩], fun σ => bound σ 3⟩

/-- A type test that holds. -/
def testYes (label : String) (op : Primitive) (kind : Shape String) : MArm :=
  ⟨label, applying op [kind], [], fun _ => primitiveIs (primitiveValue (value (boolean true)))⟩

/-- A type test that does not hold. -/
def testNo (label : String) (op : Primitive) : MArm :=
  ⟨label, applying op [.hole], [], fun _ => primitiveIs (primitiveValue (value (boolean false)))⟩

/-- Whether a value is a proper list. -/
def isListArm : MArm :=
  ⟨"PrimitiveIsList", applying .isList [.hole],
    [⟨[0], fun xs => properListQ (read xs 0), .decisionJ, .con "ErDecisionIs" [.hole]⟩,
      valuePremise [1] fun xs => node "ErBooleanOf" [read xs 0]], fun σ => primitiveIs (primitiveValue (bound σ 2))⟩

/-- Whether a value is a function of a nonnegative arity. -/
def isFunctionArityArm : MArm :=
  ⟨"PrimitiveIsFunctionArity", applying .isFunctionArity [.hole, .con "ErInteger" [.con "ErNonnegative" [], .hole]],
    [⟨[0, 1], fun xs => closureArityQ (read xs 0) (read xs 1), .decisionJ, .con "ErDecisionIs" [.hole]⟩,
      valuePremise [2] fun xs => node "ErBooleanOf" [read xs 0]], fun σ => primitiveIs (primitiveValue (bound σ 3))⟩

/-- A binary boolean operator on two booleans. -/
def booleanArm (label : String) (op : Primitive) : MArm :=
  ⟨label, applying op [.hole, .hole],
    [⟨[0], fun xs => node "ErBooleanView" [read xs 0], .booleanJ, .con "ErBoolean" [.hole]⟩,
      ⟨[1], fun xs => node "ErBooleanView" [read xs 0], .booleanJ, .con "ErBoolean" [.hole]⟩,
      ⟨[2, 3], fun xs => node "ErBoolOperation" [primitive op, read xs 0, read xs 1], .primitiveJ, .hole⟩],
    fun σ => bound σ 4⟩

/-- Negation of a boolean. -/
def notArm : MArm :=
  ⟨"PrimitiveNot", applying .notBool [.hole],
    [⟨[0], fun xs => node "ErBooleanView" [read xs 0], .booleanJ, .con "ErBoolean" [.hole]⟩,
      ⟨[1], fun xs => node "ErBoolNot" [read xs 0], .primitiveJ, .hole⟩], fun σ => bound σ 2⟩

/-- **The arms of one operator**: its cases, then its fault. -/
def operatorArms : Primitive → List MArm
  | .add => [arithmeticArm "PrimitiveAdd" .add integerAddQ, faultArm "AddBadarith" .add .badarith]
  | .subtract => [arithmeticArm "PrimitiveSubtract" .subtract integerSubtractQ,
      faultArm "SubtractBadarith" .subtract .badarith]
  | .multiply => [arithmeticArm "PrimitiveMultiply" .multiply integerMultiplyQ,
      faultArm "MultiplyBadarith" .multiply .badarith]
  | .divide => [divisionArm "PrimitiveDivide" .divide integerDivideQ, faultArm "DivideBadarith" .divide .badarith]
  | .remainder => [divisionArm "PrimitiveRemainder" .remainder integerRemainderQ,
      faultArm "RemainderBadarith" .remainder .badarith]
  | .negate => [negateArm, faultArm "NegateBadarith" .negate .badarith]
  | .equal => [equalityArm "PrimitiveEqual" .equal true, faultArm "EqualBadarg" .equal .badarg]
  | .different => [equalityArm "PrimitiveDifferent" .different false, faultArm "DifferentBadarg" .different .badarg]
  | .less => [orderingArm "PrimitiveLess" .less, faultArm "LessBadarg" .less .badarg]
  | .lessEqual => [orderingArm "PrimitiveLessEqual" .lessEqual, faultArm "LessEqualBadarg" .lessEqual .badarg]
  | .greater => [orderingArm "PrimitiveGreater" .greater, faultArm "GreaterBadarg" .greater .badarg]
  | .greaterEqual => [orderingArm "PrimitiveGreaterEqual" .greaterEqual,
      faultArm "GreaterEqualBadarg" .greaterEqual .badarg]
  | .isInteger => [testYes "IsIntegerYes" .isInteger intShape, testNo "IsIntegerNo" .isInteger,
      faultArm "IsIntegerBadarg" .isInteger .badarg]
  | .isAtom => [testYes "IsAtomYes" .isAtom (.con "ErAtom" [.hole]), testNo "IsAtomNo" .isAtom,
      faultArm "IsAtomBadarg" .isAtom .badarg]
  | .isTuple => [testYes "IsTupleYes" .isTuple (.con "ErTuple" [.hole]), testNo "IsTupleNo" .isTuple,
      faultArm "IsTupleBadarg" .isTuple .badarg]
  | .isList => [isListArm, faultArm "IsListBadarg" .isList .badarg]
  | .isPid => [testYes "IsPidYes" .isPid (.con "ErPid" [.hole]), testNo "IsPidNo" .isPid,
      faultArm "IsPidBadarg" .isPid .badarg]
  | .isFunction => [testYes "IsFunctionYes" .isFunction (.con "ErClosure" [.hole, .hole, .hole]),
      testNo "IsFunctionNo" .isFunction, faultArm "IsFunctionBadarg" .isFunction .badarg]
  | .isFunctionArity => [isFunctionArityArm, faultArm "IsFunctionArityBadarg" .isFunctionArity .badarg]
  | .andBool => [booleanArm "PrimitiveAnd" .andBool, faultArm "AndBadarg" .andBool .badarg]
  | .orBool => [booleanArm "PrimitiveOr" .orBool, faultArm "OrBadarg" .orBool .badarg]
  | .xorBool => [booleanArm "PrimitiveXor" .xorBool, faultArm "XorBadarg" .xorBool .badarg]
  | .notBool => [notArm, faultArm "NotBadarg" .notBool .badarg]

/-- **The group of one operator** (`Primitive.eval op`). -/
def operatorGroup (op : Primitive) : Group machine String := ⟨applyHead op, operatorArms op⟩

/-- The label of an operator, as a term. -/
def operatorLabel : Primitive → String
  | .add => "ErAdd" | .subtract => "ErSubtract" | .multiply => "ErMultiply" | .divide => "ErDivide"
  | .remainder => "ErRemainder" | .negate => "ErNegate" | .equal => "ErEqual" | .different => "ErDifferent"
  | .less => "ErLess" | .lessEqual => "ErLessEqual" | .greater => "ErGreater" | .greaterEqual => "ErGreaterEqual"
  | .isInteger => "ErIsInteger" | .isAtom => "ErIsAtom" | .isTuple => "ErIsTuple" | .isList => "ErIsList"
  | .isPid => "ErIsPid" | .isFunction => "ErIsFunction" | .isFunctionArity => "ErIsFunctionArity"
  | .andBool => "ErAnd" | .orBool => "ErOr" | .xorBool => "ErXor" | .notBool => "ErNot"

theorem primitive_label (op : Primitive) : primitive op = node (operatorLabel op) := by
  cases op <;> rfl

/-- The arm handing an operator's application to the operator's own question. -/
def handOff (op : Primitive) : MArm :=
  ⟨applyHead op, .con "ErApplyPrimitive" [.con (operatorLabel op) [], .hole],
    [⟨[0], fun xs => applyAtQ op (read xs 0), .primitiveJ, .hole⟩], fun σ => bound σ 1⟩

/-- Every operator. -/
def operators : List Primitive :=
  [.add, .subtract, .multiply, .divide, .remainder, .negate, .equal, .different, .less, .lessEqual, .greater,
   .greaterEqual, .isInteger, .isAtom, .isTuple, .isList, .isPid, .isFunction, .isFunctionArity, .andBool, .orBool,
   .xorBool, .notBool]

theorem mem_operators (op : Primitive) : op ∈ operators := by
  cases op <;> simp [operators]

/-- **The application of a primitive** (`Primitive.eval`): an exclusive group on the operator. -/
def primitiveGroup : Group machine String := ⟨"ErApplyPrimitive", operators.map handOff⟩

set_option maxRecDepth 100000 in
/-- Operators are pairwise apart, so the hand-off arms are exclusive. -/
theorem primitiveGroup_exclusive : Exclusive primitiveGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide

/-! ## Applications dispatch as `Primitive.eval` -/

/-- The digits of a number, as a radix-16 word. -/
def digitsOf (n : Nat) : Digital := ⟨Nat.digits 16 n, fun _ member => Nat.digits_lt_base (by norm_num) member⟩

/-- The empty word. -/
def emptyDigits : Digital := ⟨[], fun _ member => by cases member⟩

theorem lexD_empty (n : Nat) : Hex.lexD (digitsOf n).1 emptyDigits.1 = if n = 0 then .eq else .gt := by
  by_cases zero : n = 0
  · subst zero; rfl
  · have : Nat.digits 16 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr zero
    obtain ⟨d, ds, digits⟩ := List.exists_cons_of_ne_nil this
    simp only [digitsOf, digits, emptyDigits, zero, ↓reduceIte]
    rfl

theorem value_negSucc (n : Nat) :
    value (.literal (.integer (.negSucc n))) = node "ErInteger" [node "ErNegative", number (n + 1)] := by
  show node "ErInteger" [sign (decide (Int.negSucc n < 0)), number (Int.negSucc n).natAbs] = _
  rw [decide_eq_true (Int.negSucc_lt_zero n)]
  rfl

theorem answer_booleanView_of {v : Value} {found : Option Bool} (viewed : boolean? v = found) :
    answer (node "ErBooleanView" [value v]) = some (booleanViewA found) := by
  rw [answer_booleanView, viewed]

theorem ofArity_eq (v : Value) (n : Nat) :
    ofArity v n = match v with
      | .closure expected _ _ => decide ((Int.ofNat n) = (expected : Int))
      | _ => false := by
  cases v with
  | closure expected _ _ => by_cases same : n = expected <;> simp [ofArity, same]
  | _ => rfl

/-- Fire the first arm whose shape fits and that asks nothing. -/
macro "prim_default" : tactic =>
  `(tactic| (skip_arms
             exact firstMatch_fire (V := terms) answer rfl (run_nil (V := terms) answer _)))

set_option hygiene false in
/-- Split an argument vector into its first two values' constructors, and dispatch the defaults. -/
macro "split_args" : tactic =>
  `(tactic| (rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
             all_goals (try rcases x with ((a | i | _) | p | xs | ⟨h, t⟩ | ⟨n, f, e⟩))
             all_goals (try rcases y with ((a' | i' | _) | p' | xs' | ⟨h', t'⟩ | ⟨n', f', e'⟩))
             all_goals (try exact ⟨_, by prim_default⟩)))

set_option hygiene false in
/-- Split an argument vector by its length only, and dispatch the defaults. -/
macro "split_length" : tactic =>
  `(tactic| (rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
             all_goals (try exact ⟨_, by prim_default⟩)))

/-- Fire an arm whose run is given, after the arms whose shapes do not fit. -/
macro "prim_fire " arm:term:max ran:term:max : tactic =>
  `(tactic| exact ⟨_, by
      skip_arms
      refine Eq.trans (firstMatch_fire (V := terms) (arm := $arm) answer rfl $ran) ?_
      rfl⟩)

/-- An argument vector of another length does not fit the shapes. -/
theorem argsShape_length : ∀ (ps : List (Shape String)) (args : List Value), ps.length ≠ args.length →
    (argsShape ps).binds (V := terms) (TermEncoding.values args) = none
  | [], [], differ => absurd rfl differ
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, a :: as, differ => by
      have later := argsShape_length ps as (by simpa using differ)
      show (Shape.con "ErValuesCons" [p, argsShape ps]).binds (V := terms)
        (node "ErValuesCons" [value a, TermEncoding.values as]) = none
      rw [Shape.binds_con (V := terms) rfl]
      simp only [ite_true]
      rw [Shape.bindsArgs_cons_none]
      right
      rw [Shape.bindsArgs_cons_none]
      exact .inl later

theorem applying_length {op : Primitive} {ps : List (Shape String)} {args : List Value}
    (differ : ps.length ≠ args.length) :
    (applying op ps).binds (V := terms) (applyAtQ op (TermEncoding.values args)) = none := by
  rw [applying, applyAtQ, node, Shape.binds_con (V := terms) rfl]
  simp only [ite_true]
  rw [Shape.bindsArgs_cons_none]
  exact .inl (argsShape_length ps args differ)

theorem eval_boolean {op : Primitive} (isBool : op = .andBool ∨ op = .orBool ∨ op = .xorBool) (x y : Value) :
    op.eval [x, y] = match boolean? x, boolean? y with
      | some a, some b => .ok (.ok (boolean (boolOperation op a b)))
      | _, _ => .ok (.error .badarg) := by
  rcases isBool with rfl | rfl | rfl <;> simp only [Primitive.eval] <;>
    cases boolean? x <;> cases boolean? y <;> simp [boolOperation]

/-- A binary boolean operator: both views booleans, or the default. -/
theorem boolean_dispatches (label default : String) (op : Primitive)
    (isBool : op = .andBool ∨ op = .orBool ∨ op = .xorBool) (args : List Value) : ∃ l,
    firstMatch answer [booleanArm label op, faultArm default op .badarg] (applyAtQ op (TermEncoding.values args)) =
      .dispatched l (primitiveOutcome (op.eval args)) := by
  have other : ∀ (args : List Value), args.length ≠ 2 → op.eval args = .ok (.error .badarg) := by
    intro args long
    rcases isBool with rfl | rfl | rfl <;>
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> simp_all [Primitive.eval]
  have evaluated := eval_boolean isBool
  rcases isBool with rfl | rfl | rfl <;>
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · rw [other [] (by simp)]; exact ⟨_, by prim_default⟩
    · rw [other [x] (by simp)]; exact ⟨_, by prim_default⟩
    · rw [evaluated]
      cases hx : boolean? x with
      | none =>
          exact ⟨_, by
            refine Eq.trans (firstMatch_pass (V := terms) answer rfl
              (run_misfit (V := terms) answer (answer_booleanView_of hx) rfl)) ?_
            prim_default⟩
      | some a =>
          cases hy : boolean? y with
          | none =>
              exact ⟨_, by
                refine Eq.trans (firstMatch_pass (V := terms) answer rfl
                  (Eq.trans (run_fit (V := terms) answer (answer_booleanView_of hx) rfl)
                    (run_misfit (V := terms) answer (answer_booleanView_of hy) rfl))) ?_
                prim_default⟩
          | some b =>
              exact ⟨_, Eq.trans (firstMatch_fire (V := terms) answer rfl
                (Eq.trans (run_fit (V := terms) answer (answer_booleanView_of hx) rfl)
                  (Eq.trans (run_fit (V := terms) answer (answer_booleanView_of hy) rfl)
                    (Eq.trans (run_fit (V := terms) answer (answer_boolOperation _ rfl a b) rfl)
                      (run_nil (V := terms) answer _))))) rfl⟩
    · rw [other (x :: y :: z :: rest) (by simp)]; exact ⟨_, by prim_default⟩

/-- **Each operator's group dispatches as `Primitive.eval`.** -/
theorem operator_dispatches (op : Primitive) (args : List Value) : ∃ label,
    firstMatch answer (operatorGroup op).arms (applyAtQ op (TermEncoding.values args)) =
      .dispatched label (primitiveOutcome (op.eval args)) := by
  cases op
  case add =>
    split_args
    prim_fire (arithmeticArm "PrimitiveAdd" .add integerAddQ)
      (Eq.trans (run_fit (V := terms) answer (answer_integerAdd i i') rfl) (run_nil (V := terms) answer _))
  case subtract =>
    split_args
    prim_fire (arithmeticArm "PrimitiveSubtract" .subtract integerSubtractQ)
      (Eq.trans (run_fit (V := terms) answer (answer_integerSubtract i i') rfl) (run_nil (V := terms) answer _))
  case multiply =>
    split_args
    prim_fire (arithmeticArm "PrimitiveMultiply" .multiply integerMultiplyQ)
      (Eq.trans (run_fit (V := terms) answer (answer_integerMultiply i i') rfl) (run_nil (V := terms) answer _))
  case divide =>
    split_args
    by_cases zero : i' = 0
    · subst zero
      exact ⟨_, by
        refine Eq.trans (firstMatch_pass (V := terms) answer rfl
          (run_misfit (V := terms) answer (answer_lex (digitsOf 0) emptyDigits) rfl)) ?_
        prim_default⟩
    · have nonzeroAnswer := answer_lex (digitsOf i'.natAbs) emptyDigits
      simp only [lexD_empty, Int.natAbs_eq_zero, zero, ↓reduceIte] at nonzeroAnswer
      rw [show Primitive.eval .divide [.literal (.integer i), .literal (.integer i')] =
          .ok (.ok (.literal (.integer (i.tdiv i')))) by simp [Primitive.eval, zero,
            show (Primitive.divide == Primitive.divide) = true from rfl]]
      prim_fire (divisionArm "PrimitiveDivide" .divide integerDivideQ)
        (Eq.trans (run_fit (V := terms) answer nonzeroAnswer rfl) (Eq.trans (run_fit (V := terms) answer
          (answer_integerDivide i i') rfl) (run_nil (V := terms) answer _)))
  case remainder =>
    split_args
    by_cases zero : i' = 0
    · subst zero
      exact ⟨_, by
        refine Eq.trans (firstMatch_pass (V := terms) answer rfl
          (run_misfit (V := terms) answer (answer_lex (digitsOf 0) emptyDigits) rfl)) ?_
        prim_default⟩
    · have nonzeroAnswer := answer_lex (digitsOf i'.natAbs) emptyDigits
      simp only [lexD_empty, Int.natAbs_eq_zero, zero, ↓reduceIte] at nonzeroAnswer
      rw [show Primitive.eval .remainder [.literal (.integer i), .literal (.integer i')] =
          .ok (.ok (.literal (.integer (i.tmod i')))) by simp [Primitive.eval, zero,
            show (Primitive.remainder == Primitive.divide) = false from rfl]]
      prim_fire (divisionArm "PrimitiveRemainder" .remainder integerRemainderQ)
        (Eq.trans (run_fit (V := terms) answer nonzeroAnswer rfl) (Eq.trans (run_fit (V := terms) answer
          (answer_integerRemainder i i') rfl) (run_nil (V := terms) answer _)))
  case negate =>
    split_args
    prim_fire negateArm
      (Eq.trans (run_fit (V := terms) answer (answer_integerNegate i) rfl) (run_nil (V := terms) answer _))
  case equal | different =>
    split_length
    first
      | exact ⟨_, by
          refine Eq.trans (firstMatch_fire (V := terms) (arm := equalityArm "PrimitiveEqual" .equal true) answer rfl
            (Eq.trans (run_fit (V := terms) answer (answer_sameData x y) rfl) (Eq.trans (run_fit (V := terms) answer
              (answer_equality true (sameData x y) (sameData_error x y)) rfl) (run_nil (V := terms) answer _)))) ?_
          simp only [Primitive.eval]
          cases sameData x y <;> rfl⟩
      | exact ⟨_, by
          refine Eq.trans (firstMatch_fire (V := terms)
              (arm := equalityArm "PrimitiveDifferent" .different false) answer rfl
            (Eq.trans (run_fit (V := terms) answer (answer_sameData x y) rfl) (Eq.trans (run_fit (V := terms) answer
              (answer_equality false (sameData x y) (sameData_error x y)) rfl) (run_nil (V := terms) answer _)))) ?_
          simp only [Primitive.eval]
          cases sameData x y <;> rfl⟩
  case less | lessEqual | greater | greaterEqual =>
    split_length
    exact ⟨_, by
      refine Eq.trans (firstMatch_fire (V := terms) answer rfl
        (Eq.trans (run_fit (V := terms) answer (answer_compareData x y) rfl) (Eq.trans (run_fit (V := terms) answer
          (answer_ordering _ rfl (compareData x y)
            (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareData_profile x y)) rfl)
          (run_nil (V := terms) answer _)))) ?_
      simp only [Primitive.eval]
      cases compareData x y <;> rfl⟩
  case isInteger | isAtom | isTuple | isPid | isFunction => split_args
  case isList =>
    split_length
    prim_fire isListArm
      (Eq.trans (run_fit (V := terms) answer (answer_properList x) rfl) (Eq.trans (run_fit (V := terms) answer
        (answer_booleanOf x.isProperList) rfl) (run_nil (V := terms) answer _)))
  case isFunctionArity =>
    show ∃ label, firstMatch answer [isFunctionArityArm, faultArm "IsFunctionArityBadarg" .isFunctionArity .badarg] _ =
        _
    rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    all_goals (try exact ⟨_, by prim_default⟩)
    case cons.cons.cons =>
      have badarg : Primitive.eval .isFunctionArity (x :: y :: z :: rest) = .ok (.error .badarg) := by
        rcases y with ((a' | i' | _) | p' | xs' | ⟨h', t'⟩ | ⟨n', f', e'⟩) <;> rfl
      rw [badarg]
      exact ⟨_, by
        refine Eq.trans (firstMatch_skip (V := terms) answer (applying_length (by simp))) ?_
        prim_default⟩
    rcases y with ((a' | i' | _) | p' | xs' | ⟨h', t'⟩ | ⟨n', f', e'⟩)
    all_goals (try exact ⟨_, by prim_default⟩)
    · rcases i' with m | m
      · rw [show Primitive.eval .isFunctionArity [x, .literal (.integer (.ofNat m))] =
            .ok (.ok (boolean (ofArity x m))) by
          rw [ofArity_eq]; cases x <;> simp [Primitive.eval]]
        prim_fire isFunctionArityArm
          (Eq.trans (run_fit (V := terms) answer (answer_closureArity x m) rfl) (Eq.trans (run_fit (V := terms) answer
            (answer_booleanOf (ofArity x m)) rfl) (run_nil (V := terms) answer _)))
      · rw [show Primitive.eval .isFunctionArity [x, .literal (.integer (.negSucc m))] = .ok (.error .badarg) by
          simp [Primitive.eval, Int.negSucc_lt_zero]]
        rw [show TermEncoding.values [x, .literal (.integer (.negSucc m))] =
          node "ErValuesCons" [value x, node "ErValuesCons" [node "ErInteger" [node "ErNegative", number (m + 1)],
            node "ErValuesNil"]] by rw [← value_negSucc]; rfl]
        exact ⟨_, by prim_default⟩
  case andBool => exact boolean_dispatches "PrimitiveAnd" "AndBadarg" .andBool (.inl rfl) args
  case orBool => exact boolean_dispatches "PrimitiveOr" "OrBadarg" .orBool (.inr (.inl rfl)) args
  case xorBool => exact boolean_dispatches "PrimitiveXor" "XorBadarg" .xorBool (.inr (.inr rfl)) args
  case notBool =>
    split_length
    cases hx : boolean? x with
    | none =>
        rw [show Primitive.eval .notBool [x] = .ok (.error .badarg) by simp [Primitive.eval, hx]]
        exact ⟨_, by
          refine Eq.trans (firstMatch_pass (V := terms) (arm := notArm) answer rfl
            (run_misfit (V := terms) answer (answer_booleanView_of hx) rfl)) ?_
          prim_default⟩
    | some a =>
        rw [show Primitive.eval .notBool [x] = .ok (.ok (boolean (!a))) by simp [Primitive.eval, hx]]
        prim_fire notArm
          (Eq.trans (run_fit (V := terms) answer (answer_booleanView_of hx) rfl) (Eq.trans (run_fit (V := terms) answer
            (answer_boolNot a) rfl) (run_nil (V := terms) answer _)))

/-- **The application of a primitive dispatches as `Primitive.eval`**: the hand-off arm of its operator fires, asking
the operator's own group. -/
theorem primitive_dispatches (op : Primitive) (args : List Value) : ∃ label,
    firstMatch answer primitiveGroup.arms (applyQ op (TermEncoding.values args)) =
      .dispatched label (primitiveOutcome (op.eval args)) := by
  show ∃ label, firstMatch answer (operators.map handOff) _ = _
  cases op <;>
    exact ⟨_, by
      skip_arms
      exact Eq.trans (firstMatch_fire (V := terms) answer rfl
        (Eq.trans (run_fit (V := terms) answer (answer_applyAt _ args) rfl) (run_nil (V := terms) answer _))) rfl⟩

/-! ## The primitive groups are sound -/

theorem integerAdd_conforms {a b c d r : Pattern} (h : answer (integerAddQ a b c d) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem integerSubtract_conforms {a b c d r : Pattern} (h : answer (integerSubtractQ a b c d) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem integerMultiply_conforms {a b c d r : Pattern} (h : answer (integerMultiplyQ a b c d) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem integerDivide_conforms {a b c d r : Pattern} (h : answer (integerDivideQ a b c d) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem integerRemainder_conforms {a b c d r : Pattern} (h : answer (integerRemainderQ a b c d) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem integerNegate_conforms {a b r : Pattern} (h : answer (integerNegateQ a b) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem booleanOf_conforms {x r : Pattern} (h : answer (node "ErBooleanOf" [x]) = some r) :
    Conforms values .valueJ r := by conforms_by h
theorem properList_conforms {x r : Pattern} (h : answer (properListQ x) = some r) :
    Conforms values .decisionJ r := by conforms_by h
theorem closureArity_conforms {x n r : Pattern} (h : answer (closureArityQ x n) = some r) :
    Conforms values .decisionJ r := by conforms_by h
theorem compareData_conforms {x y r : Pattern} (h : answer (compareDataQ x y) = some r) :
    Conforms values .compareJ r := by conforms_by h
theorem equality_conforms {x y r : Pattern} (h : answer (node "ErEquality" [x, y]) = some r) :
    Conforms values .primitiveJ r := by conforms_by h
theorem ordering_conforms {x y r : Pattern} (h : answer (node "ErOrdering" [x, y]) = some r) :
    Conforms values .primitiveJ r := by conforms_by h
theorem boolOperation_conforms {o x y r : Pattern} (h : answer (node "ErBoolOperation" [o, x, y]) = some r) :
    Conforms values .primitiveJ r := by conforms_by h
theorem boolNot_conforms {x r : Pattern} (h : answer (node "ErBoolNot" [x]) = some r) :
    Conforms values .primitiveJ r := by conforms_by h
theorem booleanView_conforms {x r : Pattern} (h : answer (node "ErBooleanView" [x]) = some r) :
    Conforms values .booleanJ r := by conforms_by h

/-- Every premise of the primitive groups asks a question whose answers conform. -/
macro "primitive_premise" : tactic =>
  `(tactic| first
    | exact ⟨by sorted, fun xs a answered => integerAdd_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => integerSubtract_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => integerMultiply_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => integerDivide_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => integerRemainder_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => integerNegate_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => booleanOf_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => properList_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => closureArity_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => compareData_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => sameData_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => equality_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => ordering_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => boolOperation_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => boolNot_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => booleanView_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => lex_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => applyAt_conforms answered⟩)

set_option maxRecDepth 100000 in
theorem operator_sound (op : Primitive) :
    ∀ arm ∈ (operatorGroup op).arms, arm.Sound machineValues answer (applyHead op) := by
  intro arm member
  cases op <;>
    simp only [operatorGroup, operatorArms, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl | rfl <;>
    refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩ <;>
    simp only [arithmeticArm, divisionArm, negateArm, faultArm, equalityArm, orderingArm, testYes, testNo, isListArm,
      isFunctionArityArm, booleanArm, notArm, valuePremise, nonzero, List.mem_cons, List.not_mem_nil,
      or_false] at premise <;>
    rcases premise with rfl | rfl | rfl <;>
    primitive_premise

theorem primitive_sound : ∀ arm ∈ primitiveGroup.arms, arm.Sound machineValues answer "ErApplyPrimitive" := by
  intro arm member
  obtain ⟨op, -, rfl⟩ := List.mem_map.mp member
  refine ⟨.inr ⟨_, rfl, by cases op <;> sorted⟩, fun p premise => ?_⟩
  simp only [handOff, List.mem_singleton] at premise
  subst premise
  primitive_premise

/-- **The two levels lower proportionally**: the hand-off group is exclusive, two rules per arm; the operators' groups
lower to 259 rules in all. A single first-match group on the operator needs 969. -/
theorem primitiveGroup_exclusiveRules : 2 * primitiveGroup.arms.length = 46 := rfl

set_option maxRecDepth 100000 in
theorem operatorGroups_ruleCount :
    (operators.map fun op => loweredRuleCount machineValues (operatorGroup op).arms).sum = 259 := by decide

/-! ## The primitive groups are complete -/

/-- A step relation closed under the hand-off group's exclusive rules, every operator's group, the boolean view, and the
primitives module. -/
structure PrimitiveClosed (step : Pattern → Pattern → Prop) : Prop where
  top : primitiveGroup.ExclusiveClosed machineValues step
  operator : ∀ op, (operatorGroup op).Closed machineValues step
  view : booleanViewGroup.Closed machineValues step
  rules : Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.Rules step

section PrimitiveComplete

variable {step : Pattern → Pattern → Prop}

open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (Rules IsOrderOperator IsBoolOperator integerAdd_answer
  integerSubtract_answer integerMultiply_answer integerDivide_answer integerRemainder_answer integerNegate_answer
  properList_answer closureArity_answer sameData_answer compareData_answer)

set_option hygiene false in
/-- The question an answered term is, its parts named. -/
macro "agrees_from " h:ident : tactic =>
  `(tactic| (question_of $h
             all_goals (simp only [true_and, List.cons.injEq, and_true] at termOf)
             all_goals (repeat (first | (obtain ⟨equal, termOf⟩ := termOf; subst equal) | subst termOf))
             all_goals (simp only [denote, Option.some.injEq] at denoted)))

theorem isOrder_of {op : Primitive} (isOrder : isOrderOperator op = true) : IsOrderOperator op := by
  cases op <;> simp_all [isOrderOperator, IsOrderOperator]

theorem isBool_of {op : Primitive} (isBool : isBoolOperator op = true) : IsBoolOperator op := by
  cases op <;> simp_all [isBoolOperator, Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.IsBoolOperator]

theorem integerAdd_agrees (rules : Rules step) (a b c d : Pattern) : Agrees step (integerAddQ a b c d) := by
  intro r answered; agrees_from answered; subst denoted; exact integerAdd_answer rules _ _
theorem integerSubtract_agrees (rules : Rules step) (a b c d : Pattern) : Agrees step (integerSubtractQ a b c d) := by
  intro r answered; agrees_from answered; subst denoted; exact integerSubtract_answer rules _ _
theorem integerMultiply_agrees (rules : Rules step) (a b c d : Pattern) : Agrees step (integerMultiplyQ a b c d) := by
  intro r answered; agrees_from answered; subst denoted; exact integerMultiply_answer rules _ _
theorem integerDivide_agrees (rules : Rules step) (a b c d : Pattern) : Agrees step (integerDivideQ a b c d) := by
  intro r answered; agrees_from answered; subst denoted; exact integerDivide_answer rules _ _
theorem integerRemainder_agrees (rules : Rules step) (a b c d : Pattern) : Agrees step (integerRemainderQ a b c d) := by
  intro r answered; agrees_from answered; subst denoted; exact integerRemainder_answer rules _ _
theorem integerNegate_agrees (rules : Rules step) (a b : Pattern) : Agrees step (integerNegateQ a b) := by
  intro r answered; agrees_from answered; subst denoted; exact integerNegate_answer rules _
theorem lex_agrees (rules : Rules step) (x y : Pattern) : Agrees step (node "R16Lex" [x, y]) := by
  intro r answered; agrees_from answered; subst denoted; exact lex_step rules _ _
theorem booleanOf_agrees (rules : Rules step) (x : Pattern) : Agrees step (node "ErBooleanOf" [x]) := by
  intro r answered; agrees_from answered; subst denoted; exact rules.booleanOf _
theorem properList_agrees (rules : Rules step) (x : Pattern) : Agrees step (properListQ x) := by
  intro r answered; agrees_from answered; subst denoted; exact properList_answer rules _
theorem closureArity_agrees (rules : Rules step) (x n : Pattern) : Agrees step (closureArityQ x n) := by
  intro r answered; agrees_from answered; subst denoted; exact closureArity_answer rules _ _
theorem sameData_agrees_all (rules : Rules step) (x y : Pattern) : Agrees step (sameDataQ x y) := by
  intro r answered; agrees_from answered; subst denoted; exact sameData_answer rules _ _
theorem compareData_agrees (rules : Rules step) (x y : Pattern) : Agrees step (compareDataQ x y) := by
  intro r answered; agrees_from answered; subst denoted; exact compareData_answer rules _ _
theorem equality_agrees (rules : Rules step) (x y : Pattern) : Agrees step (node "ErEquality" [x, y]) := by
  intro r answered; agrees_from answered
  · subst denoted; exact rules.equality _ _
  · subst denoted; exact rules.equalityProfile _ _ _
theorem ordering_agrees (rules : Rules step) (x y : Pattern) : Agrees step (node "ErOrdering" [x, y]) := by
  intro r answered; agrees_from answered
  · split at denoted
    · rename_i isOrder; simp only [Option.some.injEq] at denoted; subst denoted
      exact rules.ordering _ _ (isOrder_of isOrder)
    · cases denoted
  · split at denoted
    · rename_i isOrder; simp only [Option.some.injEq] at denoted; subst denoted
      exact rules.orderingProfile _ _ _ (isOrder_of isOrder)
    · cases denoted
theorem boolOperation_agrees (rules : Rules step) (o x y : Pattern) :
    Agrees step (node "ErBoolOperation" [o, x, y]) := by
  intro r answered; agrees_from answered
  split at denoted
  · rename_i isBool; simp only [Option.some.injEq] at denoted; subst denoted
    exact rules.boolOperationTable _ _ _ (isBool_of isBool)
  · cases denoted
theorem boolNot_agrees (rules : Rules step) (x : Pattern) : Agrees step (node "ErBoolNot" [x]) := by
  intro r answered; agrees_from answered; subst denoted; exact rules.boolNot _
theorem booleanView_agrees (closed : booleanViewGroup.Closed machineValues step) (rules : Rules step) (x : Pattern) :
    Agrees step (node "ErBooleanView" [x]) := by
  intro r answered; agrees_from answered; subst denoted; exact booleanView_complete closed rules _

set_option hygiene false in
/-- Every premise of an operator's group asks a question the step relation agrees on. -/
macro "primitive_agrees" : tactic =>
  `(tactic| first
    | exact integerAdd_agrees closed.rules _ _ _ _ | exact integerSubtract_agrees closed.rules _ _ _ _
    | exact integerMultiply_agrees closed.rules _ _ _ _ | exact integerDivide_agrees closed.rules _ _ _ _
    | exact integerRemainder_agrees closed.rules _ _ _ _ | exact integerNegate_agrees closed.rules _ _
    | exact lex_agrees closed.rules _ _ | exact booleanOf_agrees closed.rules _
    | exact properList_agrees closed.rules _ | exact closureArity_agrees closed.rules _ _
    | exact sameData_agrees_all closed.rules _ _ | exact compareData_agrees closed.rules _ _
    | exact equality_agrees closed.rules _ _ | exact ordering_agrees closed.rules _ _
    | exact boolOperation_agrees closed.rules _ _ _ | exact boolNot_agrees closed.rules _
    | exact booleanView_agrees closed.view closed.rules _)

set_option maxRecDepth 100000 in
/-- **Every operator's group is complete.** -/
theorem operator_complete (closed : PrimitiveClosed step) (op : Primitive) (args : List Value) :
    step (applyAtQ op (TermEncoding.values args)) (primitiveOutcome (op.eval args)) := by
  obtain ⟨label, fired⟩ := operator_dispatches op args
  have conforming : ConformsArgs (machine.values machineValues)
      ((machine.values machineValues).arguments (operatorGroup op).head) [TermEncoding.values args] := by
    cases op <;> exact .cons (conforms_values args) .nil
  refine Group.derives (g := operatorGroup op) (closed.operator op) (ts := [TermEncoding.values args]) rfl
    conforming (operator_sound op) (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ _
  refine AskedWithin.of_forall (fun p premise xs => ?_) _
  cases op <;>
    simp only [operatorGroup, operatorArms, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl | rfl <;>
    simp only [arithmeticArm, divisionArm, negateArm, faultArm, equalityArm, orderingArm, testYes, testNo, isListArm,
      isFunctionArityArm, booleanArm, notArm, valuePremise, nonzero, List.mem_cons, List.not_mem_nil,
      or_false] at premise <;>
    rcases premise with rfl | rfl | rfl <;>
    primitive_agrees

theorem applyAt_agrees (closed : PrimitiveClosed step) (op : Primitive) (x : Pattern) :
    Agrees step (applyAtQ op x) := by
  intro r answered
  agrees_from answered
  obtain ⟨heads, rfl⟩ := termOf
  obtain rfl := applyHead_injective heads
  subst denoted
  exact operator_complete closed _ _

/-- **The application of a primitive is complete**: a step relation closed under the two levels answers every
application as `Primitive.eval` does. -/
theorem primitive_complete (closed : PrimitiveClosed step) (op : Primitive) (args : List Value) :
    step (applyQ op (TermEncoding.values args)) (primitiveOutcome (op.eval args)) := by
  obtain ⟨label, fired⟩ := primitive_dispatches op args
  refine Group.derives_exclusive primitiveGroup_exclusive closed.top (ts := [primitive op, TermEncoding.values args])
    rfl (.cons (conforms_primitive op) (.cons (conforms_values args) .nil)) primitive_sound (P := Agrees step) ?_
    (fun q a agrees answered => agrees a answered) fired
  intro arm member σ _
  refine AskedWithin.of_forall (fun p premise xs => ?_) _
  obtain ⟨op', -, rfl⟩ := List.mem_map.mp member
  simp only [handOff, List.mem_singleton] at premise
  subst premise
  exact applyAt_agrees closed _ _

end PrimitiveComplete
