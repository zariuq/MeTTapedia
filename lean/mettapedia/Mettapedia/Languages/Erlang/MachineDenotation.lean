module

public import Mettapedia.GSLT.Control.JudgmentSystems
public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitivesAnswers
public import Mettapedia.Languages.Erlang.PatternProperties

/-!
# The sequential Erlang machine as judgments: signature, questions and their denotation

The machine module states the sequential machine of `Machine.lean` as dispatch groups over the data terms of
`ErlangData`. Each function of the machine is a judgment: a question constructor, in the sort of its answers, and a
group of arms. This file holds the sorted signature of the module, the values (every constructor but the questions),
the question and answer terms, and `answer`, the denotation of every question by the function it states.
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

/-- MeTTaIL patterns as terms. -/
noncomputable abbrev terms : TermView := TermView.ofPattern

/-- The sorts of the machine module; words of radix-16 digits are opaque. -/
inductive MachineSort where
  | value | values | sign | code | count | function | environment | word | decision | order | orderJ | primitive
  | actorOperation | codes | pattern | patterns | clauses | definitions | instruction | slot | arena | build | fault
  | diagnostic | request | continuation | state | config | lookup | definition | single | matched | sameResult
  | sameJ | valueJ | decisionJ | compareResult | compareJ | boolView | booleanJ | primitiveResult | primitiveJ
  deriving DecidableEq

/-- **The sorted signature of the machine module**: the data of Erlang, programs, machine configurations, and the
judgments the machine asks, each question constructor in the sort of its answers. -/
def machine : SortedSignature terms where
  Sorts := MachineSort
  constructors
    | .value => ["ErAtom", "ErInteger", "ErPid", "ErNil", "ErCons", "ErTuple", "ErClosure"]
    | .values => ["ErValuesNil", "ErValuesCons", "ErReverseOnto", "ErAppend", "ErRecBindings"]
    | .sign => ["ErNonnegative", "ErNegative"]
    | .code => ["ErCodeNumber"]
    | .count => ["ErZero", "ErSucc", "ErLength"]
    | .function => ["ErLambdaFunction", "ErRecursiveFunction"]
    | .environment => ["ErEnvironmentNil", "ErEnvironmentCons", "ErExtend"]
    | .word => []
    | .decision => ["ErYes", "ErNo", "ErCountEq", "ErAcceptsGuard", "ErGuardActive"]
    | .order => ["R16Lt", "R16Eq", "R16Gt"]
    | .orderJ => ["R16OrderIs", "R16Lex"]
    | .primitive => ["ErAdd", "ErSubtract", "ErMultiply", "ErDivide", "ErRemainder", "ErNegate", "ErEqual",
      "ErDifferent", "ErLess", "ErLessEqual", "ErGreater", "ErGreaterEqual", "ErIsInteger", "ErIsAtom", "ErIsTuple",
      "ErIsList", "ErIsPid", "ErIsFunction", "ErIsFunctionArity", "ErAnd", "ErOr", "ErXor", "ErNot"]
    | .actorOperation => ["ErSelf", "ErSpawn", "ErSend", "ErPeekMessage", "ErNextMessage", "ErRemoveMessage",
      "ErWaitInfinity"]
    | .codes => ["ErCodesNil", "ErCodesCons"]
    | .pattern => ["ErPBind", "ErPWildcard", "ErPLiteral", "ErPPinned", "ErPAlias", "ErPTuple", "ErPCons",
      "ErErasePins"]
    | .patterns => ["ErPatternsNil", "ErPatternsCons", "ErErasePinsFields"]
    | .clauses => ["ErClausesNil", "ErClausesCons"]
    | .definitions => ["ErDefinitionsNil", "ErDefinitionsCons"]
    | .instruction => ["ErILiteral", "ErIVariable", "ErILambda", "ErIApply", "ErILet", "ErILetRec", "ErISequence",
      "ErIValues", "ErITuple", "ErICons", "ErICase", "ErIPrimitive", "ErIActor", "ErIMatchFail"]
    | .slot => ["ErSlotEmpty", "ErSlotCode", "ErFetch"]
    | .arena => ["ErArenaEmpty", "ErArenaNode"]
    | .build => ["ErBuildValues", "ErBuildTuple", "ErBuildCons", "ErBuildApply", "ErBuildPrimitive", "ErBuildActor"]
    | .fault => ["ErBadarith", "ErBadarg", "ErBadfun", "ErBadarity", "ErCaseClause", "ErMatchFail"]
    | .diagnostic => ["ErMissingCode", "ErUnboundVariable", "ErInvalidRecursiveGroup", "ErReturnArity",
      "ErComparisonProfileRequired", "ErEffectfulGuard"]
    | .request => ["ErRSelf", "ErRSpawn", "ErRSend", "ErRPeek", "ErRNext", "ErRRemove", "ErRWait"]
    | .continuation => ["ErKDone", "ErKApply", "ErKLet", "ErKSequence", "ErKGather", "ErKCase", "ErKGuard",
      "ErKGuardRequired", "ErKMatchFail"]
    | .state => ["ErEvaluate", "ErReturned", "ErChoose", "ErRequest", "ErDone", "ErFault", "ErInvalid", "ErUnwind",
      "ErChooseClause", "ErExec", "ErExecute", "ErStart", "ErFinish", "ErApplyClosure", "ErActor", "ErReturn", "ErRun",
      "ErExecuteVariable", "ErFinishCons", "ErFinishPrimitive", "ErApplyLambda", "ErApplyRecursive", "ErReturnApply",
      "ErReturnLet", "ErReturnGather", "ErReturnGuard", "ErReturnGuardRequired", "ErReturnMatchFail"]
    | .config => []
    | .lookup => ["ErFound", "ErMissing", "ErLookup"]
    | .definition => ["ErDefinition", "ErNoDefinition", "ErNth"]
    | .single => ["ErOne", "ErNotOne", "ErOneValue"]
    | .matched => ["ErBound", "ErNoMatch", "ErMatchInvalid", "ErMatch", "ErMatchFields", "ErBoth"]
    | .sameResult => ["ErSameAs", "ErSameProfileRequired", "ErSameUnanswered"]
    | .sameJ => ["ErSameIs", "ErSameData"]
    | .valueJ => ["ErValueIs", "ErIntegerAdd", "ErIntegerSubtract", "ErIntegerMultiply", "ErIntegerDivide",
      "ErIntegerRemainder", "ErIntegerNegate", "ErBooleanOf"]
    | .decisionJ => ["ErDecisionIs", "ErProperList", "ErClosureArity"]
    | .compareResult => ["ErCompared", "ErCompareProfileRequired", "ErCompareUnanswered"]
    | .compareJ => ["ErCompareIs", "ErCompareData"]
    | .boolView => ["ErBoolTrue", "ErBoolFalse"]
    | .booleanJ => ["ErBoolean", "ErNotBoolean", "ErBooleanView"]
    | .primitiveResult => ["ErPrimitiveValue", "ErPrimitiveProfileRequired", "ErPrimitiveFault",
      "ErPrimitiveUnanswered"]
    | .primitiveJ => ["ErPrimitiveIs", "ErApplyPrimitive", "ErEquality", "ErOrdering", "ErBoolOperation", "ErBoolNot",
      "ErApplyAdd", "ErApplySubtract", "ErApplyMultiply", "ErApplyDivide", "ErApplyRemainder", "ErApplyNegate",
          "ErApplyEqual", "ErApplyDifferent", "ErApplyLess", "ErApplyLessEqual", "ErApplyGreater",
          "ErApplyGreaterEqual", "ErApplyIsInteger", "ErApplyIsAtom", "ErApplyIsTuple", "ErApplyIsList", "ErApplyIsPid",
          "ErApplyIsFunction", "ErApplyIsFunctionArity", "ErApplyAnd", "ErApplyOr", "ErApplyXor", "ErApplyNot"]
  arguments
    | "ErAtom" => [.word]
    | "ErInteger" => [.sign, .word]
    | "ErPid" => [.word]
    | "ErCons" => [.value, .value]
    | "ErTuple" => [.values]
    | "ErClosure" => [.count, .function, .environment]
    | "ErValuesCons" => [.value, .values]
    | "ErReverseOnto" => [.values, .values]
    | "ErAppend" => [.values, .values]
    | "ErRecBindings" => [.code, .definitions, .count, .environment]
    | "ErCodeNumber" => [.word]
    | "ErSucc" => [.count]
    | "ErLength" => [.values]
    | "ErLambdaFunction" => [.code]
    | "ErRecursiveFunction" => [.code, .count]
    | "ErEnvironmentCons" => [.value, .environment]
    | "ErExtend" => [.environment, .values]
    | "ErCountEq" => [.count, .count]
    | "ErAcceptsGuard" => [.values]
    | "ErGuardActive" => [.continuation]
    | "R16OrderIs" => [.order]
    | "R16Lex" => [.word, .word]
    | "ErCodesCons" => [.code, .codes]
    | "ErPLiteral" => [.value]
    | "ErPPinned" => [.count]
    | "ErPAlias" => [.pattern]
    | "ErPTuple" => [.patterns]
    | "ErPCons" => [.pattern, .pattern]
    | "ErPatternsCons" => [.pattern, .patterns]
    | "ErClausesCons" => [.patterns, .code, .code, .clauses]
    | "ErDefinitionsCons" => [.count, .code, .definitions]
    | "ErILiteral" => [.value]
    | "ErIVariable" => [.count]
    | "ErILambda" => [.count, .code]
    | "ErIApply" => [.code, .codes]
    | "ErILet" => [.count, .code, .code]
    | "ErILetRec" => [.definitions, .code]
    | "ErISequence" => [.code, .code]
    | "ErIValues" => [.codes]
    | "ErITuple" => [.codes]
    | "ErICons" => [.code, .code]
    | "ErICase" => [.code, .clauses]
    | "ErIPrimitive" => [.primitive, .codes]
    | "ErIActor" => [.actorOperation, .codes]
    | "ErIMatchFail" => [.code]
    | "ErSlotCode" => [.instruction]
    | "ErArenaNode" => .slot :: List.replicate 16 .arena
    | "ErBuildApply" => [.value]
    | "ErBuildPrimitive" => [.primitive]
    | "ErBuildActor" => [.actorOperation]
    | "ErBadfun" => [.value]
    | "ErBadarity" => [.value, .values]
    | "ErCaseClause" => [.values]
    | "ErMatchFail" => [.value]
    | "ErMissingCode" => [.code]
    | "ErUnboundVariable" => [.count]
    | "ErInvalidRecursiveGroup" => [.code, .count]
    | "ErReturnArity" => [.count, .count]
    | "ErComparisonProfileRequired" => [.value, .value]
    | "ErRSpawn" => [.value]
    | "ErRSend" => [.value, .value]
    | "ErKApply" => [.codes, .environment, .continuation]
    | "ErKLet" => [.count, .code, .environment, .continuation]
    | "ErKSequence" => [.code, .environment, .continuation]
    | "ErKGather" => [.build, .codes, .environment, .values, .continuation]
    | "ErKCase" => [.clauses, .environment, .continuation]
    | "ErKGuard" => [.values, .clauses, .code, .environment, .environment, .continuation]
    | "ErKGuardRequired" => [.diagnostic, .values, .clauses, .environment, .continuation]
    | "ErKMatchFail" => [.continuation]
    | "ErEvaluate" => [.code, .environment, .continuation]
    | "ErReturned" => [.values, .continuation]
    | "ErChoose" => [.values, .clauses, .environment, .continuation]
    | "ErRequest" => [.request, .continuation]
    | "ErDone" => [.values]
    | "ErFault" => [.fault]
    | "ErInvalid" => [.diagnostic]
    | "ErUnwind" => [.fault, .continuation]
    | "ErRun" => [.arena, .state]
    | "ErFetch" => [.arena, .code]
    | "ErExec" => [.arena, .code, .environment, .continuation]
    | "ErExecute" => [.arena, .code, .instruction, .environment, .continuation]
    | "ErStart" => [.arena, .build, .codes, .environment, .continuation]
    | "ErFinish" => [.arena, .build, .values, .continuation]
    | "ErApplyClosure" => [.arena, .value, .values, .continuation]
    | "ErActor" => [.actorOperation, .values, .continuation]
    | "ErReturn" => [.arena, .values, .continuation]
    | "ErExecuteVariable" => [.arena, .code, .count, .environment, .continuation]
    | "ErFinishCons" => [.arena, .values, .continuation]
    | "ErFinishPrimitive" => [.arena, .primitive, .values, .continuation]
    | "ErApplyLambda" => [.arena, .count, .code, .environment, .values, .continuation]
    | "ErApplyRecursive" => [.arena, .count, .code, .count, .environment, .values, .continuation]
    | "ErReturnApply" => [.arena, .values, .codes, .environment, .continuation]
    | "ErReturnLet" => [.arena, .values, .count, .code, .environment, .continuation]
    | "ErReturnGather" => [.arena, .values, .build, .codes, .environment, .values, .continuation]
    | "ErReturnGuard" => [.arena, .values, .values, .clauses, .code, .environment, .environment, .continuation]
    | "ErReturnGuardRequired" => [.arena, .values, .diagnostic, .values, .clauses, .environment, .continuation]
    | "ErReturnMatchFail" => [.arena, .values, .continuation]
    | "ErFound" => [.value]
    | "ErLookup" => [.environment, .count]
    | "ErDefinition" => [.count, .code]
    | "ErNth" => [.definitions, .count]
    | "ErOne" => [.value]
    | "ErNotOne" => [.count]
    | "ErOneValue" => [.values]
    | "ErSameAs" => [.decision]
    | "ErSameProfileRequired" => [.value, .value]
    | "ErSameIs" => [.sameResult]
    | "ErSameData" => [.value, .value]
    | "ErValueIs" => [.value]
    | "ErIntegerAdd" => [.sign, .word, .sign, .word]
    | "ErIntegerSubtract" => [.sign, .word, .sign, .word]
    | "ErIntegerMultiply" => [.sign, .word, .sign, .word]
    | "ErIntegerDivide" => [.sign, .word, .sign, .word]
    | "ErIntegerRemainder" => [.sign, .word, .sign, .word]
    | "ErIntegerNegate" => [.sign, .word]
    | "ErBooleanOf" => [.decision]
    | "ErDecisionIs" => [.decision]
    | "ErProperList" => [.value]
    | "ErClosureArity" => [.value, .word]
    | "ErCompared" => [.order]
    | "ErCompareProfileRequired" => [.value, .value]
    | "ErCompareIs" => [.compareResult]
    | "ErCompareData" => [.value, .value]
    | "ErBoolean" => [.boolView]
    | "ErBooleanView" => [.value]
    | "ErPrimitiveValue" => [.value]
    | "ErPrimitiveProfileRequired" => [.value, .value]
    | "ErPrimitiveFault" => [.fault]
    | "ErPrimitiveIs" => [.primitiveResult]
    | "ErApplyPrimitive" => [.primitive, .values]
    | "ErApplyAdd" => [.values]
    | "ErApplySubtract" => [.values]
    | "ErApplyMultiply" => [.values]
    | "ErApplyDivide" => [.values]
    | "ErApplyRemainder" => [.values]
    | "ErApplyNegate" => [.values]
    | "ErApplyEqual" => [.values]
    | "ErApplyDifferent" => [.values]
    | "ErApplyLess" => [.values]
    | "ErApplyLessEqual" => [.values]
    | "ErApplyGreater" => [.values]
    | "ErApplyGreaterEqual" => [.values]
    | "ErApplyIsInteger" => [.values]
    | "ErApplyIsAtom" => [.values]
    | "ErApplyIsTuple" => [.values]
    | "ErApplyIsList" => [.values]
    | "ErApplyIsPid" => [.values]
    | "ErApplyIsFunction" => [.values]
    | "ErApplyIsFunctionArity" => [.values]
    | "ErApplyAnd" => [.values]
    | "ErApplyOr" => [.values]
    | "ErApplyXor" => [.values]
    | "ErApplyNot" => [.values]
    | "ErEquality" => [.decision, .sameResult]
    | "ErOrdering" => [.primitive, .compareResult]
    | "ErBoolOperation" => [.primitive, .boolView, .boolView]
    | "ErBoolNot" => [.boolView]
    | "ErMatchInvalid" => [.diagnostic]
    | "ErBoth" => [.matched, .matched]
    | "ErChooseClause" => [.values, .clauses, .environment, .continuation]
    | "ErBound" => [.values]
    | "ErMatch" => [.pattern, .value, .environment]
    | "ErMatchFields" => [.patterns, .values, .environment]
    | "ErErasePins" => [.pattern]
    | "ErErasePinsFields" => [.patterns]
    | _ => []
  nodup s := by cases s <;> decide

/-- The question constructors of the machine module; every other constructor is a value. -/
def questionLabels : List String :=
  ["ErReverseOnto", "ErAppend", "ErRecBindings", "ErLength", "ErExtend", "ErCountEq", "ErAcceptsGuard",
   "ErGuardActive", "R16Lex", "ErUnwind", "ErRun", "ErLookup", "ErNth", "ErOneValue", "ErSameData", "ErBoth",
   "ErIntegerAdd", "ErIntegerSubtract", "ErIntegerMultiply", "ErIntegerDivide", "ErIntegerRemainder",
   "ErIntegerNegate", "ErBooleanOf", "ErProperList", "ErClosureArity", "ErCompareData", "ErBooleanView",
   "ErApplyPrimitive", "ErEquality", "ErOrdering", "ErBoolOperation", "ErBoolNot", "ErChooseClause", "ErMatch",
   "ErMatchFields", "ErErasePins", "ErErasePinsFields", "ErFetch", "ErExec", "ErExecute", "ErStart", "ErFinish",
   "ErApplyClosure", "ErActor", "ErReturn", "ErExecuteVariable", "ErFinishCons", "ErFinishPrimitive", "ErApplyLambda",
   "ErApplyRecursive", "ErReturnApply", "ErReturnLet", "ErReturnGather", "ErReturnGuard", "ErReturnGuardRequired",
   "ErReturnMatchFail",
   "ErApplyAdd", "ErApplySubtract", "ErApplyMultiply", "ErApplyDivide", "ErApplyRemainder", "ErApplyNegate",
       "ErApplyEqual", "ErApplyDifferent", "ErApplyLess", "ErApplyLessEqual", "ErApplyGreater", "ErApplyGreaterEqual",
       "ErApplyIsInteger", "ErApplyIsAtom", "ErApplyIsTuple", "ErApplyIsList", "ErApplyIsPid", "ErApplyIsFunction",
       "ErApplyIsFunctionArity", "ErApplyAnd", "ErApplyOr", "ErApplyXor", "ErApplyNot"]

/-- Every sort of the machine module. -/
def allSorts : List MachineSort :=
  [.value, .values, .sign, .code, .count, .function, .environment, .word, .decision, .order, .orderJ, .primitive,
   .actorOperation, .codes, .pattern, .patterns, .clauses, .definitions, .instruction, .slot, .arena, .build, .fault,
   .diagnostic, .request, .continuation, .state, .config, .lookup, .definition, .single, .matched, .sameResult,
   .sameJ, .valueJ, .decisionJ, .compareResult, .compareJ, .boolView, .booleanJ, .primitiveResult, .primitiveJ]

/-- **The values of the machine module**: every constructor but the questions. -/
def machineValues : Declaration terms :=
  ⟨(allSorts.flatMap machine.constructors).filter fun c => decide (c ∉ questionLabels), fun _ => []⟩

/-- The value view of the machine signature. -/
noncomputable abbrev values : SortedSignature terms := machine.values machineValues

/-! ## Decoding -/

theorem environment_injective : Function.Injective TermEncoding.environment := fun _ _ same => environment_inj.mp same
theorem count_injective' : Function.Injective count := fun _ _ same => count_inj.mp same
theorem values_injective : Function.Injective TermEncoding.values := fun _ _ same => values_inj.mp same
theorem code_injective' : Function.Injective TermEncoding.code := fun _ _ same => code_inj.mp same
theorem definitions_injective : Function.Injective definitions := fun _ _ same => definitions_inj.mp same
theorem continuation_injective : Function.Injective continuation := fun _ _ same => continuation_inj.mp same
theorem value_injective' : Function.Injective value := fun _ _ same => value_inj.mp same
theorem function_injective' : Function.Injective function := fun _ _ same => function_injective same
theorem matchPattern_injective' : Function.Injective TermEncoding.matchPattern := fun _ _ same =>
    matchPattern_inj.mp same
theorem matchPatterns_injective : Function.Injective matchPatterns := fun _ _ same => matchPatterns_inj.mp same
theorem fault_injective : Function.Injective fault := fun _ _ same => fault_inj.mp same
theorem clauses_injective : Function.Injective clauses := fun _ _ same => clauses_inj.mp same
theorem primitive_injective : Function.Injective primitive := fun _ _ same => primitive_inj.mp same
theorem number_injective' : Function.Injective number := fun _ _ same => number_inj.mp same
theorem decision_injective : Function.Injective decision := by
  intro a b same; cases a <;> cases b <;> simp_all [decision, node]
theorem boolView_injective : Function.Injective boolView := by
  intro a b same; cases a <;> cases b <;> simp_all [boolView, node]
theorem order_injective : Function.Injective Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.order := by
  intro a b same; cases a <;> cases b <;> simp_all [Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.order,
      node]
theorem integer_injective : Function.Injective TermEncoding.integer := by
  intro a b same
  have := literal_inj.mp (show TermEncoding.literal (.integer a) = TermEncoding.literal (.integer b) from same)
  cases this; rfl

/-- Lists of radix-16 digits. -/
abbrev Digital : Type := {xs : List Nat // ∀ d ∈ xs, d < 16}

/-- The word of a list of radix-16 digits. -/
def digitWord (xs : Digital) : Pattern := word xs.1

theorem digitWord_injective : Function.Injective digitWord := fun xs ys same =>
  Subtype.ext (word_injective xs.2 ys.2 same)

/-! ## Questions and answers -/

/-- The term standing for a missing binding. -/
abbrev missing : Pattern := .bvar 0

/-- The binding at a position. -/
def bound (σ : List Pattern) (i : Nat) : Pattern := σ.getD i missing

/-- The binding at a position a question reads. -/
def read (xs : List (Option Pattern)) (k : Nat) : Pattern := (xs.getD k none).getD missing

/-- Looking up an environment position. -/
def lookupQ (env n : Pattern) : Pattern := node "ErLookup" [env, n]

/-- The answer of a lookup. -/
def lookupA : Option Value → Pattern
  | some v => node "ErFound" [value v]
  | none => node "ErMissing"

/-- Extending an environment by a value vector, the vector's last value first. -/
def extendQ (env vs : Pattern) : Pattern := node "ErExtend" [env, vs]

/-- The length of a value vector. -/
def lengthQ (vs : Pattern) : Pattern := node "ErLength" [vs]

/-- Whether two counts are equal. -/
def countEqQ (m n : Pattern) : Pattern := node "ErCountEq" [m, n]

/-- A value vector reversed onto another. -/
def reverseOntoQ (xs acc : Pattern) : Pattern := node "ErReverseOnto" [xs, acc]

/-- Two value vectors appended. -/
def appendQ (xs ys : Pattern) : Pattern := node "ErAppend" [xs, ys]

/-- Whether a value vector holds one value. -/
def oneValueQ (vs : Pattern) : Pattern := node "ErOneValue" [vs]

/-- The answer of `oneValue`: its value, or the length of the vector. -/
def oneValueA : List Value → Pattern
  | [v] => node "ErOne" [value v]
  | vs => node "ErNotOne" [count vs.length]

/-- Whether a guard's results accept it. -/
def acceptsGuardQ (vs : Pattern) : Pattern := node "ErAcceptsGuard" [vs]

/-- Whether a guard attempt is active in a continuation. -/
def guardActiveQ (k : Pattern) : Pattern := node "ErGuardActive" [k]

/-- A slot of a recursive group. -/
def nthQ (defs n : Pattern) : Pattern := node "ErNth" [defs, n]

/-- The answer of a slot lookup. -/
def nthA : Option FunctionDefinition → Pattern
  | some definition => node "ErDefinition" [count definition.arity, code definition.body]
  | none => node "ErNoDefinition"

/-- The closures of a recursive group from a slot. -/
def recBindingsQ (group defs slot captured : Pattern) : Pattern := node "ErRecBindings" [group, defs, slot, captured]

/-- The closures of a recursive group's definitions, from slot `start`. -/
def recBindingsFrom (group : Code) (defs : List FunctionDefinition) (start : Nat) (captured : Environment) :
    List Value :=
  (defs.zipIdx start).map fun (definition, slot) => .closure definition.arity (.recursive group slot) captured

/-- Matching a pattern against a value in an environment. -/
def matchQ (p v env : Pattern) : Pattern := node "ErMatch" [p, v, env]

/-- Matching patterns against values position by position. -/
def matchFieldsQ (ps vs env : Pattern) : Pattern := node "ErMatchFields" [ps, vs, env]

/-- **The arena of a code array**: the program as data. -/
def codeArena (code : Array Instruction) : Pattern := arena ⟨code, 0⟩

theorem slot_injective {a b : Option Instruction} (same : slot a = slot b) : a = b := by
  cases a <;> cases b <;> simp_all [slot, node]

theorem codeArena_injective {c c' : Array Instruction} (same : codeArena c = codeArena c') : c = c' := by
  apply Array.ext_getElem?
  intro i
  have first := fetch_arena ⟨c, 0⟩ i
  have second := fetch_arena ⟨c', 0⟩ i
  unfold codeArena at same
  rw [same, second] at first
  exact (slot_injective first).symm

@[simp] theorem codeArena_inj {c c' : Array Instruction} : codeArena c = codeArena c' ↔ c = c' :=
  ⟨codeArena_injective, congrArg codeArena⟩

/-- Fetching the instruction at a reference from the arena. -/
def fetchQ (arenaTerm reference : Pattern) : Pattern := node "ErFetch" [arenaTerm, reference]
/-- Evaluating the instruction at a reference. -/
def execQ (arenaTerm reference env k : Pattern) : Pattern := node "ErExec" [arenaTerm, reference, env, k]
/-- Executing an instruction fetched from a reference. -/
def executeQ (arenaTerm reference held env k : Pattern) : Pattern :=
  node "ErExecute" [arenaTerm, reference, held, env, k]
/-- Starting to evaluate the arguments of a build. -/
def startQ (arenaTerm kind arguments env k : Pattern) : Pattern := node "ErStart" [arenaTerm, kind, arguments, env, k]
/-- Finishing a build with its values. -/
def finishQ (arenaTerm kind vs k : Pattern) : Pattern := node "ErFinish" [arenaTerm, kind, vs, k]
/-- Applying a closure to arguments. -/
def applyClosureQ (arenaTerm function vs k : Pattern) : Pattern := node "ErApplyClosure" [arenaTerm, function, vs, k]
/-- An actor operation on arguments. -/
def actorQ (op vs k : Pattern) : Pattern := node "ErActor" [op, vs, k]
/-- Returning values to a continuation. -/
def returnQ (arenaTerm vs k : Pattern) : Pattern := node "ErReturn" [arenaTerm, vs, k]
/-! Each of the following questions is a step question restricted to one constructor, with that constructor's fields as
its arguments: the second level of a two-level group, whose first level is exclusive on the constructor. -/

/-- Executing a variable. -/
def executeVariableQ (arenaTerm reference index env k : Pattern) : Pattern :=
  node "ErExecuteVariable" [arenaTerm, reference, index, env, k]
/-- Finishing a cons cell. -/
def finishConsQ (arenaTerm vs k : Pattern) : Pattern := node "ErFinishCons" [arenaTerm, vs, k]
/-- Finishing a primitive application. -/
def finishPrimitiveQ (arenaTerm op vs k : Pattern) : Pattern := node "ErFinishPrimitive" [arenaTerm, op, vs, k]
/-- Applying a lambda closure. -/
def applyLambdaQ (arenaTerm arity reference captured vs k : Pattern) : Pattern :=
  node "ErApplyLambda" [arenaTerm, arity, reference, captured, vs, k]
/-- Applying a closure of a recursive definition. -/
def applyRecursiveQ (arenaTerm arity group slotTerm captured vs k : Pattern) : Pattern :=
  node "ErApplyRecursive" [arenaTerm, arity, group, slotTerm, captured, vs, k]
/-- Returning to an application frame. -/
def returnApplyQ (arenaTerm vs arguments env rest : Pattern) : Pattern :=
  node "ErReturnApply" [arenaTerm, vs, arguments, env, rest]
/-- Returning to a `let` frame. -/
def returnLetQ (arenaTerm vs arity body env rest : Pattern) : Pattern :=
  node "ErReturnLet" [arenaTerm, vs, arity, body, env, rest]
/-- Returning to a gather frame. -/
def returnGatherQ (arenaTerm vs kind remaining env collected rest : Pattern) : Pattern :=
  node "ErReturnGather" [arenaTerm, vs, kind, remaining, env, collected, rest]
/-- Returning to a guard frame. -/
def returnGuardQ (arenaTerm vs arguments remaining body boundEnv outer rest : Pattern) : Pattern :=
  node "ErReturnGuard" [arenaTerm, vs, arguments, remaining, body, boundEnv, outer, rest]
/-- Returning to a guard frame whose clause requires a profile. -/
def returnGuardRequiredQ (arenaTerm vs required arguments remaining outer rest : Pattern) : Pattern :=
  node "ErReturnGuardRequired" [arenaTerm, vs, required, arguments, remaining, outer, rest]
/-- Returning to a `match_fail` frame. -/
def returnMatchFailQ (arenaTerm vs rest : Pattern) : Pattern := node "ErReturnMatchFail" [arenaTerm, vs, rest]

/-- **A step of a configuration**: a program and a machine state, answered by the next state. -/
def runQ (arenaTerm current : Pattern) : Pattern := node "ErRun" [arenaTerm, current]

/-- **The head of the application of one operator**, a question of its own. -/
def applyHead : Primitive → String
  | .add => "ErApplyAdd"
  | .subtract => "ErApplySubtract"
  | .multiply => "ErApplyMultiply"
  | .divide => "ErApplyDivide"
  | .remainder => "ErApplyRemainder"
  | .negate => "ErApplyNegate"
  | .equal => "ErApplyEqual"
  | .different => "ErApplyDifferent"
  | .less => "ErApplyLess"
  | .lessEqual => "ErApplyLessEqual"
  | .greater => "ErApplyGreater"
  | .greaterEqual => "ErApplyGreaterEqual"
  | .isInteger => "ErApplyIsInteger"
  | .isAtom => "ErApplyIsAtom"
  | .isTuple => "ErApplyIsTuple"
  | .isList => "ErApplyIsList"
  | .isPid => "ErApplyIsPid"
  | .isFunction => "ErApplyIsFunction"
  | .isFunctionArity => "ErApplyIsFunctionArity"
  | .andBool => "ErApplyAnd"
  | .orBool => "ErApplyOr"
  | .xorBool => "ErApplyXor"
  | .notBool => "ErApplyNot"

/-- The heads of the applications of the operators. -/
def applyHeads : List String :=
  ["ErApplyAdd", "ErApplySubtract", "ErApplyMultiply", "ErApplyDivide", "ErApplyRemainder", "ErApplyNegate",
      "ErApplyEqual", "ErApplyDifferent", "ErApplyLess", "ErApplyLessEqual", "ErApplyGreater", "ErApplyGreaterEqual",
      "ErApplyIsInteger", "ErApplyIsAtom", "ErApplyIsTuple", "ErApplyIsList", "ErApplyIsPid", "ErApplyIsFunction",
      "ErApplyIsFunctionArity", "ErApplyAnd", "ErApplyOr", "ErApplyXor", "ErApplyNot"]

theorem applyHead_mem (op : Primitive) : applyHead op ∈ applyHeads := by
  cases op <;> simp [applyHead, applyHeads]

theorem applyHead_mem' {op : Primitive} {s : String} (named : applyHead op = s) : s ∈ applyHeads :=
  named ▸ applyHead_mem op

theorem applyHead_injective : Function.Injective applyHead := by
  intro a b same
  cases a <;> cases b <;> simp_all [applyHead]

/-- The application of one operator to arguments. -/
def applyAtQ (op : Primitive) (arguments : Pattern) : Pattern := node (applyHead op) [arguments]

/-- A pattern with its pinned variables erased. -/
def erasePinsQ (p : Pattern) : Pattern := node "ErErasePins" [p]

/-- A vector of patterns with their pinned variables erased. -/
def erasePinsFieldsQ (ps : Pattern) : Pattern := node "ErErasePinsFields" [ps]

/-- The answer of matching: the bindings, no match, or the diagnostic that the identity profile is required. -/
def matchedA : Except InternalError (Option (List Value)) → Pattern
  | .ok (some bs) => node "ErBound" [TermEncoding.values bs]
  | .ok none => node "ErNoMatch"
  | .error e => node "ErMatchInvalid" [diagnostic e]

/-- The match of two parts of a pattern, in no order (`both`). -/
def bothQ (first second : Pattern) : Pattern := node "ErBoth" [first, second]

/-- **The answer of an application of a primitive** (`Primitive.eval`): its value, the fault it raises, or that an
identity profile is required. -/
def primitiveOutcome : PrimitiveResult → Pattern
  | .ok (.ok v) => primitiveIs (primitiveValue (value v))
  | .ok (.error f) => primitiveIs (node "ErPrimitiveFault" [fault f])
  | .error e => primitiveIs (primitiveResult (.error e))

/-- The answer of a boolean view: the boolean, or that the value is not one. -/
def booleanViewA : Option Bool → Pattern
  | some b => node "ErBoolean" [boolView b]
  | none => node "ErNotBoolean"

/-- Whether an operator is one of the term order's. -/
def isOrderOperator : Primitive → Bool
  | .less | .lessEqual | .greater | .greaterEqual => true
  | _ => false

/-- Whether an operator is a binary boolean one. -/
def isBoolOperator : Primitive → Bool
  | .andBool | .orBool | .xorBool => true
  | _ => false

/-- A state the machine reaches, or the configuration with no step that an internal error reaches. -/
def outcome : Except InternalError MachineState → Pattern
  | .ok next => state next
  | .error e => invalid e

/-- Raising a fault through a continuation. -/
def unwindQ (f k : Pattern) : Pattern := node "ErUnwind" [f, k]

/-- Choosing a clause for argument values. -/
def chooseClauseQ (arguments alternatives env k : Pattern) : Pattern :=
  node "ErChooseClause" [arguments, alternatives, env, k]

/-- The word of the atom `true`. -/
def trueWord : Pattern := word (Hex.nibbles "true")

/-! ## The questions, and their denotation -/

/-- **The questions of the machine module**, with their decoded arguments. -/
inductive Question where
  | lookup (env : Environment) (index : Nat)
  | extend (env : Environment) (bindings : List Value)
  | length (vs : List Value)
  | countEq (m n : Nat)
  | reverseOnto (bs rest : List Value)
  | append (bs cs : List Value)
  | oneValue (vs : List Value)
  | acceptsGuard (vs : List Value)
  | guardActive (frames : Continuation)
  | nth (ds : List FunctionDefinition) (index : Nat)
  | recBindings (group : Code) (ds : List FunctionDefinition) (start : Nat) (captured : Environment)
  | lex (xs ys : Digital)
  | sameData (v w : Value)
  | both (x y : Except InternalError (Option (List Value)))
  | matchOne (env : Environment) (p : MatchPattern) (v : Value)
  | matchFields (env : Environment) (ps : List MatchPattern) (vs : List Value)
  | erasePins (p : MatchPattern)
  | erasePinsFields (ps : List MatchPattern)
  | applyAt (op : Primitive) (arguments : List Value)
  | fetchAt (code : Array Instruction) (reference : Code)
  | exec (code : Array Instruction) (reference : Code) (env : Environment) (frames : Continuation)
  | execute (code : Array Instruction) (reference : Code) (held : Instruction) (env : Environment)
      (frames : Continuation)
  | start (code : Array Instruction) (kind : Build) (arguments : List Code) (env : Environment) (frames : Continuation)
  | finish (code : Array Instruction) (kind : Build) (vs : List Value) (frames : Continuation)
  | applyClosure (code : Array Instruction) (function : Value) (vs : List Value) (frames : Continuation)
  | actor (op : ActorOperation) (vs : List Value) (frames : Continuation)
  | returnTo (code : Array Instruction) (vs : List Value) (frames : Continuation)
  | run (code : Array Instruction) (current : MachineState)
  | executeVariable (code : Array Instruction) (reference : Code) (index : Nat) (env : Environment)
      (frames : Continuation)
  | finishCons (code : Array Instruction) (vs : List Value) (frames : Continuation)
  | finishPrimitive (code : Array Instruction) (op : Primitive) (vs : List Value) (frames : Continuation)
  | applyLambda (code : Array Instruction) (arity : Nat) (reference : Code) (captured : Environment) (vs : List Value)
      (frames : Continuation)
  | applyRecursive (code : Array Instruction) (arity : Nat) (group : Code) (slotIndex : Nat) (captured : Environment)
      (vs : List Value) (frames : Continuation)
  | returnApply (code : Array Instruction) (vs : List Value) (arguments : List Code) (env : Environment)
      (rest : Continuation)
  | returnLet (code : Array Instruction) (vs : List Value) (arity : Nat) (body : Code) (env : Environment)
      (rest : Continuation)
  | returnGather (code : Array Instruction) (vs : List Value) (kind : Build) (remaining : List Code)
      (env : Environment) (collected : List Value) (rest : Continuation)
  | returnGuard (code : Array Instruction) (vs : List Value) (arguments : List Value) (remaining : List Clause)
      (body : Code) (boundEnv : Environment) (outer : Environment) (rest : Continuation)
  | returnGuardRequired (code : Array Instruction) (vs : List Value) (required : InternalError)
      (arguments : List Value) (remaining : List Clause) (outer : Environment) (rest : Continuation)
  | returnMatchFail (code : Array Instruction) (vs : List Value) (rest : Continuation)
  | unwind (raised : Fault) (frames : Continuation)
  | chooseClause (arguments : List Value) (alternatives : List Clause) (env : Environment) (frames : Continuation)
  | apply (op : Primitive) (arguments : List Value)
  | integerAdd (a b : Int)
  | integerSubtract (a b : Int)
  | integerMultiply (a b : Int)
  | integerDivide (a b : Int)
  | integerRemainder (a b : Int)
  | integerNegate (a : Int)
  | booleanOf (b : Bool)
  | properList (v : Value)
  | closureArity (v : Value) (n : Nat)
  | compareData (v w : Value)
  | equality (polarity same : Bool)
  | equalityProfile (polarity : Bool) (l r : Value)
  | ordering (op : Primitive) (o : Ordering)
  | orderingProfile (op : Primitive) (l r : Value)
  | boolOperation (op : Primitive) (a b : Bool)
  | boolNot (a : Bool)
  | booleanView (v : Value)

/-- An integer's sign and magnitude, as the primitives module asks them. -/
def signOf (a : Int) : Pattern := sign (decide (a < 0))

/-- **The term of a question.** -/
def questionTerm : Question → Pattern
  | .lookup env i => lookupQ (TermEncoding.environment env) (count i)
  | .extend env bs => extendQ (TermEncoding.environment env) (TermEncoding.values bs)
  | .length vs => lengthQ (TermEncoding.values vs)
  | .countEq m n => countEqQ (count m) (count n)
  | .reverseOnto bs rest => reverseOntoQ (TermEncoding.values bs) (TermEncoding.values rest)
  | .append bs cs => appendQ (TermEncoding.values bs) (TermEncoding.values cs)
  | .oneValue vs => oneValueQ (TermEncoding.values vs)
  | .acceptsGuard vs => acceptsGuardQ (TermEncoding.values vs)
  | .guardActive frames => guardActiveQ (continuation frames)
  | .nth ds i => nthQ (definitions ds) (count i)
  | .recBindings group ds start captured =>
      recBindingsQ (TermEncoding.code group) (definitions ds) (count start) (TermEncoding.environment captured)
  | .lex xs ys => node "R16Lex" [digitWord xs, digitWord ys]
  | .sameData v w => sameDataQ (value v) (value w)
  | .both x y => bothQ (matchedA x) (matchedA y)
  | .matchOne env p v => matchQ (TermEncoding.matchPattern p) (value v) (TermEncoding.environment env)
  | .matchFields env ps vs => matchFieldsQ (matchPatterns ps) (TermEncoding.values vs) (TermEncoding.environment env)
  | .erasePins p => erasePinsQ (TermEncoding.matchPattern p)
  | .erasePinsFields ps => erasePinsFieldsQ (matchPatterns ps)
  | .applyAt op arguments => applyAtQ op (TermEncoding.values arguments)
  | .fetchAt cs reference => fetchQ (codeArena cs) (TermEncoding.code reference)
  | .exec cs reference env frames =>
      execQ (codeArena cs) (TermEncoding.code reference) (TermEncoding.environment env) (continuation frames)
  | .execute cs reference held env frames =>
      executeQ (codeArena cs) (TermEncoding.code reference) (instruction held) (TermEncoding.environment env)
        (continuation frames)
  | .start cs kind arguments env frames =>
      startQ (codeArena cs) (build kind) (codes arguments) (TermEncoding.environment env) (continuation frames)
  | .finish cs kind vs frames => finishQ (codeArena cs) (build kind) (TermEncoding.values vs) (continuation frames)
  | .applyClosure cs f vs frames =>
      applyClosureQ (codeArena cs) (value f) (TermEncoding.values vs) (continuation frames)
  | .actor op vs frames => actorQ (actorOperation op) (TermEncoding.values vs) (continuation frames)
  | .returnTo cs vs frames => returnQ (codeArena cs) (TermEncoding.values vs) (continuation frames)
  | .run cs current => runQ (codeArena cs) (state current)
  | .executeVariable cs reference index env frames =>
      executeVariableQ (codeArena cs) (TermEncoding.code reference) (count index) (TermEncoding.environment env)
        (continuation frames)
  | .finishCons cs vs frames => finishConsQ (codeArena cs) (TermEncoding.values vs) (continuation frames)
  | .finishPrimitive cs op vs frames =>
      finishPrimitiveQ (codeArena cs) (primitive op) (TermEncoding.values vs) (continuation frames)
  | .applyLambda cs arity reference captured vs frames =>
      applyLambdaQ (codeArena cs) (count arity) (TermEncoding.code reference) (TermEncoding.environment captured)
        (TermEncoding.values vs) (continuation frames)
  | .applyRecursive cs arity group slotIndex captured vs frames =>
      applyRecursiveQ (codeArena cs) (count arity) (TermEncoding.code group) (count slotIndex)
        (TermEncoding.environment captured) (TermEncoding.values vs) (continuation frames)
  | .returnApply cs vs arguments env rest =>
      returnApplyQ (codeArena cs) (TermEncoding.values vs) (codes arguments) (TermEncoding.environment env)
        (continuation rest)
  | .returnLet cs vs arity body env rest =>
      returnLetQ (codeArena cs) (TermEncoding.values vs) (count arity) (TermEncoding.code body)
        (TermEncoding.environment env) (continuation rest)
  | .returnGather cs vs kind remaining env collected rest =>
      returnGatherQ (codeArena cs) (TermEncoding.values vs) (build kind) (codes remaining)
        (TermEncoding.environment env) (TermEncoding.values collected) (continuation rest)
  | .returnGuard cs vs arguments remaining body boundEnv outer rest =>
      returnGuardQ (codeArena cs) (TermEncoding.values vs) (TermEncoding.values arguments) (clauses remaining)
        (TermEncoding.code body) (TermEncoding.environment boundEnv) (TermEncoding.environment outer)
        (continuation rest)
  | .returnGuardRequired cs vs required arguments remaining outer rest =>
      returnGuardRequiredQ (codeArena cs) (TermEncoding.values vs) (diagnostic required)
        (TermEncoding.values arguments) (clauses remaining) (TermEncoding.environment outer) (continuation rest)
  | .returnMatchFail cs vs rest => returnMatchFailQ (codeArena cs) (TermEncoding.values vs) (continuation rest)
  | .unwind raised frames => unwindQ (fault raised) (continuation frames)
  | .chooseClause arguments alternatives env frames =>
      chooseClauseQ (TermEncoding.values arguments) (clauses alternatives) (TermEncoding.environment env)
        (continuation frames)
  | .apply op arguments => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.applyQ op
      (TermEncoding.values arguments)
  | .integerAdd a b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerAddQ (signOf a)
      (number a.natAbs) (signOf b) (number b.natAbs)
  | .integerSubtract a b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerSubtractQ (signOf a)
      (number a.natAbs) (signOf b) (number b.natAbs)
  | .integerMultiply a b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerMultiplyQ (signOf a)
      (number a.natAbs) (signOf b) (number b.natAbs)
  | .integerDivide a b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerDivideQ (signOf a)
      (number a.natAbs) (signOf b) (number b.natAbs)
  | .integerRemainder a b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerRemainderQ (signOf a)
      (number a.natAbs) (signOf b) (number b.natAbs)
  | .integerNegate a => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerNegateQ (signOf a)
      (number a.natAbs)
  | .booleanOf b => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.booleanOfQ b
  | .properList v => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.properListQ (value v)
  | .closureArity v n => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.closureArityQ (value v) (number n)
  | .compareData v w => Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareDataQ (value v) (value w)
  | .equality polarity same => node "ErEquality" [decision polarity, sameAs same]
  | .equalityProfile polarity l r => node "ErEquality" [decision polarity, sameProfile (value l) (value r)]
  | .ordering op o => node "ErOrdering" [primitive op,
      Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compared o]
  | .orderingProfile op l r => node "ErOrdering" [primitive op,
      Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareProfile (value l) (value r)]
  | .boolOperation op a b => node "ErBoolOperation" [primitive op, boolView a, boolView b]
  | .boolNot a => node "ErBoolNot" [boolView a]
  | .booleanView v => node "ErBooleanView" [value v]

/-- **The answer to a question**: the function of `Machine.lean`, `Syntax.lean`, `PatternMatching.lean` or
`Primitives.lean` it states. -/
def denote : Question → Option Pattern
  | .lookup env i => some (lookupA env[i]?)
  | .extend env bs => some (TermEncoding.environment (extend env bs))
  | .length vs => some (count vs.length)
  | .countEq m n => some (decision (decide (m = n)))
  | .reverseOnto bs rest => some (TermEncoding.values (bs.reverse ++ rest))
  | .append bs cs => some (TermEncoding.values (bs ++ cs))
  | .oneValue vs => some (oneValueA vs)
  | .acceptsGuard vs => some (decision (acceptsGuard vs))
  | .guardActive frames => some (decision (guardActive frames))
  | .nth ds i => some (nthA ds[i]?)
  | .recBindings group ds start captured => some (TermEncoding.values (recBindingsFrom group ds start captured))
  | .lex xs ys => some (orderIs (Hex.lexD xs.1 ys.1))
  | .sameData v w => some (sameIs (sameResult (Erlang.sameData v w)))
  | .both x y => some (matchedA (Erlang.both x y))
  | .matchOne env p v => some (matchedA (Erlang.matchPattern env p v))
  | .matchFields env ps vs => some (matchedA (Erlang.matchFields env ps vs))
  | .erasePins p => some (TermEncoding.matchPattern p.erasePins)
  | .erasePinsFields ps => some (matchPatterns (MatchPattern.erasePinsFields ps))
  | .applyAt op arguments => some (primitiveOutcome (op.eval arguments))
  | .fetchAt cs reference => some (slot cs[reference]?)
  | .exec cs reference env frames => some (outcome (evaluateInstruction ⟨cs, 0⟩ reference env frames))
  | .execute cs reference held env frames => some (outcome (execute ⟨cs, 0⟩ reference held env frames))
  | .start cs kind arguments env frames => some (outcome (startArguments ⟨cs, 0⟩ kind arguments env frames))
  | .finish cs kind vs frames => some (outcome (finishBuild ⟨cs, 0⟩ kind vs frames))
  | .applyClosure cs f vs frames => some (outcome (Erlang.applyClosure ⟨cs, 0⟩ f vs frames))
  | .actor op vs frames => some (outcome (actorRequest op vs frames))
  | .returnTo cs vs frames => some (outcome (returnValues ⟨cs, 0⟩ vs frames))
  | .run cs current => match current.step? ⟨cs, 0⟩ with
    | .ok (some next) => some (state next)
    | .error error => some (invalid error)
    | .ok none => none
  | .executeVariable cs reference index env frames =>
      some (outcome (execute ⟨cs, 0⟩ reference (.variable index) env frames))
  | .finishCons cs vs frames => some (outcome (finishBuild ⟨cs, 0⟩ .cons vs frames))
  | .finishPrimitive cs op vs frames => some (outcome (finishBuild ⟨cs, 0⟩ (.primitive op) vs frames))
  | .applyLambda cs arity reference captured vs frames =>
      some (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.lambda reference) captured) vs frames))
  | .applyRecursive cs arity group slotIndex captured vs frames =>
      some (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.recursive group slotIndex) captured) vs frames))
  | .returnApply cs vs arguments env rest =>
      some (outcome (returnValues ⟨cs, 0⟩ vs (.applyFunction arguments env :: rest)))
  | .returnLet cs vs arity body env rest => some (outcome (returnValues ⟨cs, 0⟩ vs (.letValues arity body env :: rest)))
  | .returnGather cs vs kind remaining env collected rest =>
      some (outcome (returnValues ⟨cs, 0⟩ vs (.gather kind remaining env collected :: rest)))
  | .returnGuard cs vs arguments remaining body boundEnv outer rest =>
      some (outcome (returnValues ⟨cs, 0⟩ vs (.guardResult arguments remaining body boundEnv outer :: rest)))
  | .returnGuardRequired cs vs required arguments remaining outer rest =>
      some (outcome (returnValues ⟨cs, 0⟩ vs (.guardRequired required arguments remaining outer :: rest)))
  | .returnMatchFail cs vs rest => some (outcome (returnValues ⟨cs, 0⟩ vs (.matchFail :: rest)))
  | .unwind raised frames => some (state (raiseFault raised frames))
  | .chooseClause arguments alternatives env frames =>
      some (outcome (Erlang.chooseClause arguments alternatives env frames))
  | .apply op arguments => some (primitiveOutcome (op.eval arguments))
  | .integerAdd a b => some (valueIs (integer (a + b)))
  | .integerSubtract a b => some (valueIs (integer (a - b)))
  | .integerMultiply a b => some (valueIs (integer (a * b)))
  | .integerDivide a b => some (valueIs (integer (a.tdiv b)))
  | .integerRemainder a b => some (valueIs (integer (a.tmod b)))
  | .integerNegate a => some (valueIs (integer (-a)))
  | .booleanOf b => some (valueIs (value (boolean b)))
  | .properList v => some (decisionIs v.isProperList)
  | .closureArity v n => some (decisionIs (ofArity v n))
  | .compareData v w => some (compareIs (compareResult (Erlang.compareData v w)))
  | .equality polarity same => some (primitiveIs (primitiveValue (value (boolean (polarity == same)))))
  | .equalityProfile _ l r => some (primitiveIs (primitiveProfile (value l) (value r)))
  | .ordering op o =>
      if isOrderOperator op then some (primitiveIs (primitiveValue (value (boolean (holds op o))))) else none
  | .orderingProfile op l r =>
      if isOrderOperator op then some (primitiveIs (primitiveProfile (value l) (value r))) else none
  | .boolOperation op a b =>
      if isBoolOperator op then some (primitiveIs (primitiveValue (value (boolean (boolOperation op a b))))) else none
  | .boolNot a => some (primitiveIs (primitiveValue (value (boolean (!a)))))
  | .booleanView v => some (booleanViewA (boolean? v))

theorem matchedA_injective : Function.Injective matchedA := by
  intro x y same
  rcases x with e | (_ | bs) <;> rcases y with f | (_ | cs) <;>
    simp [matchedA, node, diagnostic_inj, values_inj] at same <;> simp [same]

theorem int_of_signOf {a b : Int} (signs : signOf a = signOf b) (magnitudes : a.natAbs = b.natAbs) :
    a = b := by
  have sameSign : decide (a < 0) = decide (b < 0) := by
    unfold signOf sign at signs
    cases ha : decide (a < 0) <;> cases hb : decide (b < 0) <;> simp_all [node]
  have sameAbs : a.natAbs = b.natAbs := magnitudes
  rcases Int.natAbs_eq_natAbs_iff.mp sameAbs with same | opposite
  · exact same
  · by_cases negative : b < 0
    · have : ¬ a < 0 := by omega
      simp [negative, this] at sameSign
    · by_cases positive : 0 < b
      · have : a < 0 := by omega
        simp [negative, this] at sameSign
      · omega

theorem digitWord_inj {xs ys : Digital} : digitWord xs = digitWord ys ↔ xs = ys :=
  ⟨fun same => digitWord_injective same, fun same => same ▸ rfl⟩

set_option maxHeartbeats 4000000 in
/-- Distinct questions have distinct terms. -/
theorem questionTerm_injective : Function.Injective questionTerm := by
  intro q q' same
  cases q <;> cases q' <;>
    simp only [questionTerm, lookupQ, extendQ, lengthQ, countEqQ, reverseOntoQ, appendQ, oneValueQ, acceptsGuardQ,
      guardActiveQ, nthQ, recBindingsQ, sameDataQ, bothQ, matchQ, matchFieldsQ, erasePinsQ, erasePinsFieldsQ, applyAtQ,
      fetchQ, execQ, executeQ, startQ, finishQ, applyClosureQ, actorQ, returnQ, runQ, unwindQ, chooseClauseQ,
          executeVariableQ, finishConsQ, finishPrimitiveQ, applyLambdaQ, applyRecursiveQ, returnApplyQ, returnLetQ,
          returnGatherQ, returnGuardQ, returnGuardRequiredQ, returnMatchFailQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.applyQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerAddQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerSubtractQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerMultiplyQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerDivideQ,
      Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerRemainderQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerNegateQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.booleanOfQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.properListQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.closureArityQ,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareDataQ,
      sameAs, sameProfile, Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compared,
          Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareProfile, node, Pattern.apply.injEq,
          List.cons.injEq, and_true,
      reduceCtorEq, and_false] at same <;>
    (try simp only [String.reduceEq, false_and, and_false] at same)
  all_goals try first
    | exact absurd (applyHead_mem' same.1) (by decide)
    | exact absurd (applyHead_mem' same.1.symm) (by decide)
  all_goals simp_all [digitWord_inj, matchedA_injective.eq_iff, decision_injective.eq_iff, boolView_injective.eq_iff,
    order_injective.eq_iff, primitive_inj, fault_inj, applyHead_injective.eq_iff]
  all_goals first
    | (obtain ⟨s₁, m₁, s₂, m₂⟩ := same; exact ⟨int_of_signOf s₁ m₁, int_of_signOf s₂ m₂⟩)
    | (obtain ⟨s₁, m₁⟩ := same; exact int_of_signOf s₁ m₁)

open Classical in
/-- **The denotation of the machine's terms**: a term that is a question has the answer the question denotes. -/
noncomputable def answer (t : Pattern) : Option Pattern :=
  if h : ∃ q, questionTerm q = t then denote (Classical.choose h) else none

theorem answer_question (q : Question) : answer (questionTerm q) = denote q := by
  have h : ∃ q', questionTerm q' = questionTerm q := ⟨q, rfl⟩
  unfold answer
  rw [dite_eq_left_of_eq_true (eq_true h), questionTerm_injective (Classical.choose_spec h)]

theorem answer_inv {t a : Pattern} (answered : answer t = some a) : ∃ q, questionTerm q = t ∧ denote q = some a := by
  unfold answer at answered
  split at answered
  · exact ⟨_, Classical.choose_spec ‹_›, answered⟩
  · cases answered

theorem answer_lookup (env : Environment) (i : Nat) :
    answer (lookupQ (TermEncoding.environment env) (count i)) = some (lookupA env[i]?) :=
        answer_question (.lookup env i)
theorem answer_extend (env bs : List Value) :
    answer (extendQ (TermEncoding.environment env) (TermEncoding.values bs)) =
      some (TermEncoding.environment (extend env bs)) := answer_question (.extend env bs)
theorem answer_length (bs : List Value) : answer (lengthQ (TermEncoding.values bs)) = some (count bs.length) :=
  answer_question (.length bs)
theorem answer_countEq (i j : Nat) : answer (countEqQ (count i) (count j)) = some (decision (decide (i = j))) :=
  answer_question (.countEq i j)
theorem answer_reverseOnto (bs rest : List Value) :
    answer (reverseOntoQ (TermEncoding.values bs) (TermEncoding.values rest)) =
      some (TermEncoding.values (bs.reverse ++ rest)) := answer_question (.reverseOnto bs rest)
theorem answer_append (bs cs : List Value) :
    answer (appendQ (TermEncoding.values bs) (TermEncoding.values cs)) = some (TermEncoding.values (bs ++ cs)) :=
  answer_question (.append bs cs)
theorem answer_oneValue (bs : List Value) : answer (oneValueQ (TermEncoding.values bs)) = some (oneValueA bs) :=
  answer_question (.oneValue bs)
theorem answer_acceptsGuard (bs : List Value) :
    answer (acceptsGuardQ (TermEncoding.values bs)) = some (decision (acceptsGuard bs)) :=
  answer_question (.acceptsGuard bs)
theorem answer_guardActive (frames : Continuation) :
    answer (guardActiveQ (continuation frames)) = some (decision (guardActive frames)) :=
  answer_question (.guardActive frames)
theorem answer_nth (ds : List FunctionDefinition) (i : Nat) :
    answer (nthQ (definitions ds) (count i)) = some (nthA ds[i]?) := answer_question (.nth ds i)
theorem answer_recBindings (group : Code) (ds : List FunctionDefinition) (start : Nat) (captured : Environment) :
    answer (recBindingsQ (TermEncoding.code group) (definitions ds) (count start) (TermEncoding.environment captured)) =
      some (TermEncoding.values (recBindingsFrom group ds start captured)) :=
  answer_question (.recBindings group ds start captured)
theorem answer_lex (xs ys : Digital) :
    answer (node "R16Lex" [digitWord xs, digitWord ys]) = some (orderIs (Hex.lexD xs.1 ys.1)) :=
  answer_question (.lex xs ys)
theorem answer_sameData (v w : Value) :
    answer (sameDataQ (value v) (value w)) = some (sameIs (sameResult (sameData v w))) :=
  answer_question (.sameData v w)
theorem answer_both (x y : Except InternalError (Option (List Value))) :
    answer (bothQ (matchedA x) (matchedA y)) = some (matchedA (both x y)) := answer_question (.both x y)
theorem answer_match (env : Environment) (p : MatchPattern) (v : Value) :
    answer (matchQ (TermEncoding.matchPattern p) (value v) (TermEncoding.environment env)) =
      some (matchedA (Erlang.matchPattern env p v)) := answer_question (.matchOne env p v)
theorem answer_matchFields (env : Environment) (ps : List MatchPattern) (vs : List Value) :
    answer (matchFieldsQ (matchPatterns ps) (TermEncoding.values vs) (TermEncoding.environment env)) =
      some (matchedA (matchFields env ps vs)) := answer_question (.matchFields env ps vs)
theorem answer_erasePins (p : MatchPattern) :
    answer (erasePinsQ (TermEncoding.matchPattern p)) = some (TermEncoding.matchPattern p.erasePins) :=
  answer_question (.erasePins p)
theorem answer_erasePinsFields (ps : List MatchPattern) :
    answer (erasePinsFieldsQ (matchPatterns ps)) = some (matchPatterns (MatchPattern.erasePinsFields ps)) :=
  answer_question (.erasePinsFields ps)
theorem answer_applyAt (op : Primitive) (args : List Value) :
    answer (applyAtQ op (TermEncoding.values args)) = some (primitiveOutcome (op.eval args)) :=
  answer_question (.applyAt op args)
theorem answer_unwind (f : Fault) (frames : Continuation) :
    answer (unwindQ (fault f) (continuation frames)) = some (state (raiseFault f frames)) :=
  answer_question (.unwind f frames)
theorem answer_chooseClause (arguments : List Value) (alternatives : List Clause) (env : Environment)
    (frames : Continuation) :
    answer (chooseClauseQ (TermEncoding.values arguments) (clauses alternatives) (TermEncoding.environment env)
      (continuation frames)) = some (outcome (chooseClause arguments alternatives env frames)) :=
  answer_question (.chooseClause arguments alternatives env frames)
theorem answer_apply (op : Primitive) (args : List Value) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.applyQ op (TermEncoding.values args)) = some
        (primitiveOutcome (op.eval args)) :=
  answer_question (.apply op args)
theorem answer_integerAdd (a b : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerAddQ (sign (decide (a < 0)))
        (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs)) =
      some (valueIs (integer (a + b))) := answer_question (.integerAdd a b)
theorem answer_integerSubtract (a b : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerSubtractQ (sign (decide (a < 0)))
        (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs)) =
      some (valueIs (integer (a - b))) := answer_question (.integerSubtract a b)
theorem answer_integerMultiply (a b : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerMultiplyQ (sign (decide (a < 0)))
        (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs)) =
      some (valueIs (integer (a * b))) := answer_question (.integerMultiply a b)
theorem answer_integerDivide (a b : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerDivideQ (sign (decide (a < 0)))
        (number a.natAbs) (sign (decide (b < 0))) (number b.natAbs)) =
      some (valueIs (integer (a.tdiv b))) := answer_question (.integerDivide a b)
theorem answer_integerRemainder (a b : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerRemainderQ (sign (decide (a < 0)))
        (number a.natAbs) (sign (decide (b < 0)))
      (number b.natAbs)) = some (valueIs (integer (a.tmod b))) := answer_question (.integerRemainder a b)
theorem answer_integerNegate (a : Int) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerNegateQ (sign (decide (a < 0)))
        (number a.natAbs)) = some (valueIs (integer (-a))) :=
  answer_question (.integerNegate a)
theorem answer_booleanOf (b : Bool) : answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.booleanOfQ b) =
    some (valueIs (value (boolean b))) :=
  answer_question (.booleanOf b)
theorem answer_properList (v : Value) : answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.properListQ
    (value v)) = some (decisionIs v.isProperList) :=
  answer_question (.properList v)
theorem answer_closureArity (v : Value) (n : Nat) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.closureArityQ (value v) (number n)) = some
        (decisionIs (ofArity v n)) :=
  answer_question (.closureArity v n)
theorem answer_compareData (v w : Value) :
    answer (Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareDataQ (value v) (value w)) = some
        (compareIs (compareResult (compareData v w))) :=
  answer_question (.compareData v w)
theorem answer_booleanView (v : Value) : answer (node "ErBooleanView" [value v]) = some (booleanViewA (boolean? v)) :=
  answer_question (.booleanView v)
theorem answer_boolNot (b : Bool) :
    answer (node "ErBoolNot" [boolView b]) = some (primitiveIs (primitiveValue (value (boolean (!b))))) :=
  answer_question (.boolNot b)
theorem answer_boolOperation (op : Primitive) (isBool : isBoolOperator op = true) (a b : Bool) :
    answer (node "ErBoolOperation" [primitive op, boolView a, boolView b]) =
      some (primitiveIs (primitiveValue (value (boolean (boolOperation op a b))))) := by
  rw [show node "ErBoolOperation" [primitive op, boolView a, boolView b] = questionTerm
      (.boolOperation op a b) from rfl,
    answer_question]
  simp [denote, isBool]
theorem answer_equality (polarity : Bool) (result : Except InternalError Bool)
    (profile : ∀ e, result = .error e → ∃ l r, e = .comparisonProfileRequired l r) :
    answer (node "ErEquality" [decision polarity, sameResult result]) =
      some (primitiveIs (primitiveResult
        (do let same ← result; pure (.ok (boolean (if polarity then same else !same)))))) := by
  rcases result with e | b
  · obtain ⟨l, r, rfl⟩ := profile e rfl
    exact answer_question (.equalityProfile polarity l r)
  · rw [show node "ErEquality" [decision polarity, sameResult (.ok b)] = questionTerm (.equality polarity b) from rfl,
      answer_question]
    cases polarity <;> cases b <;> rfl
theorem answer_ordering (op : Primitive) (isOrder : isOrderOperator op = true) (result : Except InternalError Ordering)
    (profile : ∀ e, result = .error e → ∃ l r, e = .comparisonProfileRequired l r) :
    answer (node "ErOrdering" [primitive op, compareResult result]) =
      some (primitiveIs (primitiveResult (do pure (.ok (boolean (holds op (← result))))))) := by
  rcases result with e | o
  · obtain ⟨l, r, rfl⟩ := profile e rfl
    rw [show node "ErOrdering" [primitive op, compareResult (.error (.comparisonProfileRequired l r))] =
      questionTerm (.orderingProfile op l r) from rfl, answer_question]
    simp [denote, isOrder]
    rfl
  · rw [show node "ErOrdering" [primitive op, compareResult (.ok o)] = questionTerm (.ordering op o) from rfl,
      answer_question]
    simp [denote, isOrder]
    rfl

/-- A machine arm: labelled by its rule name, asking machine questions, answering terms. -/
abbrev MArm : Type := Arm machine String Pattern Pattern

/-! ## Values conform -/

theorem conforms_count (n : Nat) : Conforms values .count (count n) := by
  induction n with
  | zero => exact .mk rfl (by decide) .nil
  | succ n ih => exact .mk rfl (by decide) (.cons ih .nil)

theorem conforms_code (reference : Nat) : Conforms values .code (code reference) :=
  .mk rfl (by decide) (.cons (.unshaped (by decide) rfl) .nil)

theorem conforms_function (f : FunctionRef) : Conforms values .function (function f) := by
  cases f with
  | lambda reference => exact .mk rfl (by decide) (.cons (conforms_code reference) .nil)
  | recursive group slot =>
      exact .mk rfl (by decide) (.cons (conforms_code group) (.cons (conforms_count slot) .nil))

theorem conforms_literal (datum : Literal) : Conforms values .value (literal datum) := by
  cases datum with
  | atom name => exact .mk rfl (by decide) (.cons (.unshaped (by decide) rfl) .nil)
  | integer i =>
      refine .mk rfl (by decide) (.cons ?_ (.cons (.unshaped (by decide) rfl) .nil))
      unfold sign
      split
      · exact .mk rfl (by decide) .nil
      · exact .mk rfl (by decide) .nil
  | nil => exact .mk rfl (by decide) .nil

mutual
theorem conforms_value : ∀ v : Value, Conforms values .value (value v)
  | .literal datum => conforms_literal datum
  | .pid identity => .mk rfl (by decide) (.cons (.unshaped (by decide) rfl) .nil)
  | .tuple fields => .mk rfl (by decide) (.cons (conforms_values fields) .nil)
  | .cons head tail => .mk rfl (by decide) (.cons (conforms_value head) (.cons (conforms_value tail) .nil))
  | .closure arity reference captured =>
      .mk rfl (by decide) (.cons (conforms_count arity) (.cons (conforms_function reference)
        (.cons (conforms_environment captured) .nil)))

theorem conforms_values : ∀ vs : List Value, Conforms values .values (TermEncoding.values vs)
  | [] => .mk rfl (by decide) .nil
  | v :: vs => .mk rfl (by decide) (.cons (conforms_value v) (.cons (conforms_values vs) .nil))

theorem conforms_environment : ∀ vs : List Value, Conforms values .environment (TermEncoding.environment vs)
  | [] => .mk rfl (by decide) .nil
  | v :: vs => .mk rfl (by decide) (.cons (conforms_value v) (.cons (conforms_environment vs) .nil))
end

theorem conforms_lookupA (found : Option Value) : Conforms values .lookup (lookupA found) := by
  cases found with
  | some v => exact .mk rfl (by decide) (.cons (conforms_value v) .nil)
  | none => exact .mk rfl (by decide) .nil

/-! ## Completeness, judgment by judgment -/

/-- A step relation answers a question wherever the denotation does. -/
def Agrees (step : Pattern → Pattern → Prop) (q : Pattern) : Prop := ∀ a, answer q = some a → step q a

theorem agrees_of {step : Pattern → Pattern → Prop} {q a : Pattern} (answered : answer q = some a)
    (stepped : step q a) :
    Agrees step q := fun a' answered' => by
  rw [answered] at answered'
  cases answered'
  exact stepped


/-! ## Computing first match -/

/-- Skip the arms whose shapes do not fit, then fire the given arm at the given bindings of its shape, with the given
run of its premises. -/
macro "fire_arm " arm:term:max σ:term:max ran:term:max : tactic =>
  `(tactic| (repeat (refine (firstMatch_skip (V := terms) answer rfl).trans ?_);
             refine (firstMatch_fire (V := terms) (arm := $arm) (σ := $σ) answer ?_ $ran).trans ?_;
             · rfl
             · rfl))

/-- One premise whose hole-shaped answer is given. -/
theorem run_one {p : Premise machine Pattern} {σ : List Pattern} {a : Pattern} (answered : answer (p.ask σ) = some a)
    (shape : p.shape = .hole) : run answer [p] σ = .fires (σ ++ [a]) := by
  rw [run_fit (V := terms) answer answered (by rw [shape]; rfl), run_nil (V := terms) answer]

/-! ## Programs and continuations conform -/

theorem conforms_codes : ∀ references : List Code, Conforms values .codes (codes references)
  | [] => .mk rfl (by decide) .nil
  | r :: rest => .mk rfl (by decide) (.cons (conforms_code r) (.cons (conforms_codes rest) .nil))

theorem conforms_primitive (op : Primitive) : Conforms values .primitive (primitive op) := by
  cases op <;> exact .mk rfl (by decide) .nil

theorem conforms_actorOperation (op : ActorOperation) : Conforms values .actorOperation (actorOperation op) := by
  cases op <;> exact .mk rfl (by decide) .nil

mutual
theorem conforms_matchPattern : ∀ p : MatchPattern, Conforms values .pattern (TermEncoding.matchPattern p)
  | .bind => .mk rfl (by decide) .nil
  | .wildcard => .mk rfl (by decide) .nil
  | .literal datum => .mk rfl (by decide) (.cons (conforms_literal datum) .nil)
  | .pinned index => .mk rfl (by decide) (.cons (conforms_count index) .nil)
  | .alias inner => .mk rfl (by decide) (.cons (conforms_matchPattern inner) .nil)
  | .tuple fields => .mk rfl (by decide) (.cons (conforms_matchPatterns fields) .nil)
  | .cons head tail =>
      .mk rfl (by decide) (.cons (conforms_matchPattern head) (.cons (conforms_matchPattern tail) .nil))

theorem conforms_matchPatterns : ∀ ps : List MatchPattern, Conforms values .patterns (matchPatterns ps)
  | [] => .mk rfl (by decide) .nil
  | p :: ps => .mk rfl (by decide) (.cons (conforms_matchPattern p) (.cons (conforms_matchPatterns ps) .nil))
end

theorem conforms_clauses : ∀ cs : List Clause, Conforms values .clauses (clauses cs)
  | [] => .mk rfl (by decide) .nil
  | c :: rest => .mk rfl (by decide) (.cons (conforms_matchPatterns c.patterns) (.cons (conforms_code c.guard)
      (.cons (conforms_code c.body) (.cons (conforms_clauses rest) .nil))))

theorem conforms_definitions : ∀ ds : List FunctionDefinition, Conforms values .definitions (definitions ds)
  | [] => .mk rfl (by decide) .nil
  | d :: rest => .mk rfl (by decide) (.cons (conforms_count d.arity) (.cons (conforms_code d.body)
      (.cons (conforms_definitions rest) .nil)))

theorem conforms_build (kind : Build) : Conforms values .build (build kind) := by
  cases kind with
  | apply function => exact .mk rfl (by decide) (.cons (conforms_value function) .nil)
  | primitive op => exact .mk rfl (by decide) (.cons (conforms_primitive op) .nil)
  | actor op => exact .mk rfl (by decide) (.cons (conforms_actorOperation op) .nil)
  | _ => exact .mk rfl (by decide) .nil

theorem conforms_diagnostic (e : InternalError) : Conforms values .diagnostic (diagnostic e) := by
  cases e with
  | missingCode reference => exact .mk rfl (by decide) (.cons (conforms_code reference) .nil)
  | unboundVariable index => exact .mk rfl (by decide) (.cons (conforms_count index) .nil)
  | invalidRecursiveGroup group slot =>
      exact .mk rfl (by decide) (.cons (conforms_code group) (.cons (conforms_count slot) .nil))
  | returnArity expected actual =>
      exact .mk rfl (by decide) (.cons (conforms_count expected) (.cons (conforms_count actual) .nil))
  | comparisonProfileRequired left right =>
      exact .mk rfl (by decide) (.cons (conforms_value left) (.cons (conforms_value right) .nil))
  | effectfulGuard => exact .mk rfl (by decide) .nil

theorem conforms_continuation : ∀ frames : Continuation, Conforms values .continuation (continuation frames)
  | [] => .mk rfl (by decide) .nil
  | .applyFunction arguments env :: rest => .mk rfl (by decide) (.cons (conforms_codes arguments)
      (.cons (conforms_environment env) (.cons (conforms_continuation rest) .nil)))
  | .letValues arity body env :: rest => .mk rfl (by decide) (.cons (conforms_count arity) (.cons (conforms_code body)
      (.cons (conforms_environment env) (.cons (conforms_continuation rest) .nil))))
  | .sequence second env :: rest => .mk rfl (by decide) (.cons (conforms_code second)
      (.cons (conforms_environment env) (.cons (conforms_continuation rest) .nil)))
  | .gather kind remaining env collected :: rest => .mk rfl (by decide) (.cons (conforms_build kind)
      (.cons (conforms_codes remaining) (.cons (conforms_environment env) (.cons (conforms_values collected)
        (.cons (conforms_continuation rest) .nil)))))
  | .caseArgument alternatives env :: rest => .mk rfl (by decide) (.cons (conforms_clauses alternatives)
      (.cons (conforms_environment env) (.cons (conforms_continuation rest) .nil)))
  | .guardResult arguments remaining body boundEnv outer :: rest => .mk rfl (by decide)
      (.cons (conforms_values arguments) (.cons (conforms_clauses remaining) (.cons (conforms_code body)
        (.cons (conforms_environment boundEnv) (.cons (conforms_environment outer)
          (.cons (conforms_continuation rest) .nil))))))
  | .guardRequired required arguments remaining outer :: rest => .mk rfl (by decide)
      (.cons (conforms_diagnostic required) (.cons (conforms_values arguments) (.cons (conforms_clauses remaining)
        (.cons (conforms_environment outer) (.cons (conforms_continuation rest) .nil)))))
  | .matchFail :: rest => .mk rfl (by decide) (.cons (conforms_continuation rest) .nil)

/-! ## Answers conform -/

/-- Well-sorted shapes in the value view, constructor by constructor. -/
macro "sorted" : tactic =>
  `(tactic| (repeat (first | exact WellSorted.hole | exact WellSortedArgs.nil | refine WellSortedArgs.cons ?_ ?_ |
              refine WellSorted.con (by decide) ?_)))

theorem conforms_decision (b : Bool) : Conforms values .decision (decision b) := by
  cases b
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) .nil

theorem conforms_order (o : Ordering) : Conforms values .orderJ (orderIs o) := by
  refine .mk rfl (by decide) (.cons ?_ .nil)
  cases o
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) .nil

theorem conforms_oneValueA (bs : List Value) : Conforms values .single (oneValueA bs) := by
  match bs with
  | [b] => exact .mk rfl (by decide) (.cons (conforms_value b) .nil)
  | [] => exact .mk rfl (by decide) (.cons (conforms_count 0) .nil)
  | b :: c :: rest => exact .mk rfl (by decide) (.cons (conforms_count _) .nil)

theorem conforms_nthA (found : Option FunctionDefinition) : Conforms values .definition (nthA found) := by
  cases found with
  | some d => exact .mk rfl (by decide) (.cons (conforms_count _) (.cons (conforms_code _) .nil))
  | none => exact .mk rfl (by decide) .nil

theorem conforms_fault (f : Fault) : Conforms values .fault (fault f) := by
  cases f with
  | badarith => exact .mk rfl (by decide) .nil
  | badarg => exact .mk rfl (by decide) .nil
  | badfun v => exact .mk rfl (by decide) (.cons (conforms_value v) .nil)
  | badarity function arguments =>
      exact .mk rfl (by decide) (.cons (conforms_value function) (.cons (conforms_values arguments) .nil))
  | caseClause vs => exact .mk rfl (by decide) (.cons (conforms_values vs) .nil)
  | matchFail reason => exact .mk rfl (by decide) (.cons (conforms_value reason) .nil)

theorem conforms_actorRequest (r : ActorRequest) : Conforms values .request (TermEncoding.actorRequest r) := by
  cases r with
  | spawn function => exact .mk rfl (by decide) (.cons (conforms_value function) .nil)
  | send receiver message => exact .mk rfl (by decide) (.cons (conforms_value (.pid receiver))
      (.cons (conforms_value message) .nil))
  | _ => exact .mk rfl (by decide) .nil

theorem conforms_state (current : MachineState) : Conforms values .state (state current) := by
  cases current with
  | evaluate reference env k => exact .mk rfl (by decide) (.cons (conforms_code reference)
      (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil)))
  | returned results k => exact .mk rfl (by decide) (.cons (conforms_values results)
      (.cons (conforms_continuation k) .nil))
  | choose arguments alternatives env k => exact .mk rfl (by decide) (.cons (conforms_values arguments)
      (.cons (conforms_clauses alternatives) (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil))))
  | request operation k => exact .mk rfl (by decide) (.cons (conforms_actorRequest operation)
      (.cons (conforms_continuation k) .nil))
  | halted result =>
      cases result with
      | ok results => exact .mk rfl (by decide) (.cons (conforms_values results) .nil)
      | error raised => exact .mk rfl (by decide) (.cons (conforms_fault raised) .nil)

theorem conforms_outcome (result : Except InternalError MachineState) : Conforms values .state (outcome result) := by
  cases result with
  | ok next => exact conforms_state next
  | error e => exact .mk rfl (by decide) (.cons (conforms_diagnostic e) .nil)

theorem conforms_instruction (held : Instruction) : Conforms values .instruction (instruction held) := by
  cases held with
  | literal datum => exact .mk rfl (by decide) (.cons (conforms_literal datum) .nil)
  | «variable» index => exact .mk rfl (by decide) (.cons (conforms_count index) .nil)
  | lambda arity body => exact .mk rfl (by decide) (.cons (conforms_count arity) (.cons (conforms_code body) .nil))
  | apply function arguments =>
      exact .mk rfl (by decide) (.cons (conforms_code function) (.cons (conforms_codes arguments) .nil))
  | letValues arity argument body => exact .mk rfl (by decide) (.cons (conforms_count arity)
      (.cons (conforms_code argument) (.cons (conforms_code body) .nil)))
  | letRecursive group body =>
      exact .mk rfl (by decide) (.cons (conforms_definitions group) (.cons (conforms_code body) .nil))
  | sequence first second => exact .mk rfl (by decide) (.cons (conforms_code first) (.cons (conforms_code second) .nil))
  | values fields => exact .mk rfl (by decide) (.cons (conforms_codes fields) .nil)
  | tuple fields => exact .mk rfl (by decide) (.cons (conforms_codes fields) .nil)
  | cons head tail => exact .mk rfl (by decide) (.cons (conforms_code head) (.cons (conforms_code tail) .nil))
  | caseValues argument alternatives =>
      exact .mk rfl (by decide) (.cons (conforms_code argument) (.cons (conforms_clauses alternatives) .nil))
  | primitive operator arguments =>
      exact .mk rfl (by decide) (.cons (conforms_primitive operator) (.cons (conforms_codes arguments) .nil))
  | actor operation arguments =>
      exact .mk rfl (by decide) (.cons (conforms_actorOperation operation) (.cons (conforms_codes arguments) .nil))
  | matchFail reason => exact .mk rfl (by decide) (.cons (conforms_code reason) .nil)

theorem conforms_slot (found : Option Instruction) : Conforms values .slot (slot found) := by
  cases found with
  | none => exact .mk rfl (by decide) .nil
  | some held => exact .mk rfl (by decide) (.cons (conforms_instruction held) .nil)

theorem conforms_arenas : ∀ children : List Pattern, (∀ child ∈ children, Conforms values .arena child) →
    ConformsArgs values (List.replicate children.length .arena) children
  | [], _ => .nil
  | child :: rest, conforming => .cons (conforming child (List.mem_cons_self ..))
      (conforms_arenas rest fun c member => conforming c (List.mem_cons_of_mem _ member))

theorem conforms_arenaAt (program : Program) :
    ∀ fuel value scale, Conforms values .arena (arenaAt program fuel value scale)
  | 0, _, _ => .mk rfl (by decide) .nil
  | fuel + 1, value, scale => by
      unfold arenaAt
      split
      · exact .mk rfl (by decide) .nil
      · refine .mk rfl (by decide) (.cons (conforms_slot _) ?_)
        have := conforms_arenas ((List.range 16).map fun digit =>
            arenaAt program fuel (value + digit * scale) (16 * scale))
          (fun child member => by
            obtain ⟨digit, -, rfl⟩ := List.mem_map.mp member
            exact conforms_arenaAt program fuel _ _)
        rw [List.length_map, List.length_range] at this
        exact this

theorem conforms_codeArena (code : Array Instruction) : Conforms values .arena (codeArena code) :=
  conforms_arenaAt _ _ _ _

theorem conforms_matchedA (found : Except InternalError (Option (List Value))) :
    Conforms values .matched (matchedA found) := by
  rcases found with e | (_ | bs)
  · exact .mk rfl (by decide) (.cons (conforms_diagnostic e) .nil)
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) (.cons (conforms_values bs) .nil)

theorem conforms_sameResult (result : Except InternalError Bool) : Conforms values .sameJ
    (sameIs (sameResult result)) := by
  refine .mk rfl (by decide) (.cons ?_ .nil)
  rcases result with e | b
  · cases e with
    | comparisonProfileRequired left right =>
        exact .mk rfl (by decide) (.cons (conforms_value left) (.cons (conforms_value right) .nil))
    | _ => exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) (.cons (conforms_decision b) .nil)

/-! ## Every answer conforms -/

/-- The sort of a question's answers. -/
def Question.sort : Question → MachineSort
  | .lookup .. => .lookup
  | .extend .. => .environment
  | .length .. => .count
  | .countEq .. | .acceptsGuard .. | .guardActive .. => .decision
  | .reverseOnto .. | .append .. | .recBindings .. => .values
  | .oneValue .. => .single
  | .nth .. => .definition
  | .lex .. => .orderJ
  | .sameData .. => .sameJ
  | .both .. | .matchOne .. | .matchFields .. => .matched
  | .erasePins .. => .pattern
  | .erasePinsFields .. => .patterns
  | .applyAt .. => .primitiveJ
  | .fetchAt .. => .slot
  | .exec .. | .execute .. | .start .. | .finish .. | .applyClosure .. | .actor .. | .returnTo .. | .run .. => .state
  | .executeVariable .. | .finishCons .. | .finishPrimitive .. | .applyLambda .. | .applyRecursive ..
  | .returnApply .. | .returnLet .. | .returnGather .. | .returnGuard .. | .returnGuardRequired ..
  | .returnMatchFail .. => .state
  | .unwind .. | .chooseClause .. => .state
  | .apply .. | .equality .. | .equalityProfile .. | .ordering .. | .orderingProfile .. | .boolOperation ..
  | .boolNot .. => .primitiveJ
  | .integerAdd .. | .integerSubtract .. | .integerMultiply .. | .integerDivide .. | .integerRemainder ..
  | .integerNegate .. | .booleanOf .. => .valueJ
  | .properList .. | .closureArity .. => .decisionJ
  | .compareData .. => .compareJ
  | .booleanView .. => .booleanJ

theorem conforms_valueIs (v : Value) : Conforms values .valueJ (valueIs (value v)) :=
  .mk rfl (by decide) (.cons (conforms_value v) .nil)

theorem conforms_decisionIs (b : Bool) : Conforms values .decisionJ (decisionIs b) :=
  .mk rfl (by decide) (.cons (conforms_decision b) .nil)

theorem conforms_orderTerm (o : Ordering) :
    Conforms values .order (Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic.order o) := by
  cases o <;> exact .mk rfl (by decide) .nil

theorem conforms_compareIs (result : Except InternalError Ordering) :
    Conforms values .compareJ (compareIs (compareResult result)) := by
  refine .mk rfl (by decide) (.cons ?_ .nil)
  rcases result with e | o
  · cases e with
    | comparisonProfileRequired l r =>
        exact .mk rfl (by decide) (.cons (conforms_value l) (.cons (conforms_value r) .nil))
    | _ => exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) (.cons (conforms_orderTerm o) .nil)

theorem conforms_primitiveValue (v : Value) : Conforms values .primitiveJ (primitiveIs (primitiveValue (value v))) :=
  .mk rfl (by decide) (.cons (.mk rfl (by decide) (.cons (conforms_value v) .nil)) .nil)

theorem conforms_primitiveProfile (l r : Value) :
    Conforms values .primitiveJ (primitiveIs (primitiveProfile (value l) (value r))) :=
  .mk rfl (by decide) (.cons (.mk rfl (by decide) (.cons (conforms_value l) (.cons (conforms_value r) .nil))) .nil)

theorem conforms_primitiveOutcome (result : PrimitiveResult) : Conforms values .primitiveJ
    (primitiveOutcome result) := by
  rcases result with e | (f | v)
  · cases e with
    | comparisonProfileRequired l r => exact conforms_primitiveProfile l r
    | _ => exact .mk rfl (by decide) (.cons (.mk rfl (by decide) .nil) .nil)
  · exact .mk rfl (by decide) (.cons (.mk rfl (by decide) (.cons (conforms_fault f) .nil)) .nil)
  · exact conforms_primitiveValue v

theorem conforms_booleanViewA (found : Option Bool) : Conforms values .booleanJ (booleanViewA found) := by
  rcases found with _ | b
  · exact .mk rfl (by decide) .nil
  · exact .mk rfl (by decide) (.cons (by cases b <;> exact .mk rfl (by decide) .nil) .nil)

/-- **Every answer conforms to the sort of its question.** -/
theorem denote_conforms : ∀ (q : Question) (a : Pattern), denote q = some a → Conforms values q.sort a := by
  intro q a denoted
  cases q <;> simp only [denote, Option.some.injEq] at denoted
  all_goals first
    | (subst denoted; first
        | exact conforms_lookupA _ | exact conforms_environment _ | exact conforms_count _ | exact conforms_decision _
        | exact conforms_values _ | exact conforms_oneValueA _ | exact conforms_nthA _ | exact conforms_order _
        | exact conforms_sameResult _ | exact conforms_matchedA _ | exact conforms_state _ | exact conforms_outcome _
        | exact conforms_primitiveOutcome _ | exact conforms_valueIs (.literal (.integer _))
        | exact conforms_valueIs _ | exact conforms_decisionIs _ | exact conforms_compareIs _
        | exact conforms_primitiveValue _ | exact conforms_primitiveProfile _ _ | exact conforms_booleanViewA _
        | exact conforms_matchPattern _ | exact conforms_matchPatterns _ | exact conforms_slot _)
    | (split at denoted
       · simp only [Option.some.injEq] at denoted
         subst denoted
         first | exact conforms_primitiveValue _ | exact conforms_primitiveProfile _ _
       · cases denoted)
    | (split at denoted
       · simp only [Option.some.injEq] at denoted
         subst denoted
         exact conforms_state _
       · simp only [Option.some.injEq] at denoted
         subst denoted
         exact conforms_outcome (.error _)
       · cases denoted)

/-- The answer of a question term conforms to the sort of the question it is. -/
macro "conforms_by " h:ident : tactic =>
  `(tactic| (obtain ⟨q, termOf, denoted⟩ := answer_inv $h
             cases q <;> simp only [questionTerm, lookupQ, extendQ, lengthQ, countEqQ, reverseOntoQ, appendQ,
               oneValueQ, acceptsGuardQ, guardActiveQ, nthQ, recBindingsQ, sameDataQ, bothQ, matchQ, matchFieldsQ,
               erasePinsQ, erasePinsFieldsQ, applyAtQ, fetchQ, execQ, executeQ, startQ, finishQ, applyClosureQ,
               actorQ, returnQ, runQ, unwindQ, chooseClauseQ, executeVariableQ, finishConsQ, finishPrimitiveQ,
                   applyLambdaQ, applyRecursiveQ, returnApplyQ, returnLetQ, returnGatherQ, returnGuardQ,
                   returnGuardRequiredQ, returnMatchFailQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.applyQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerAddQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerSubtractQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerMultiplyQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerDivideQ,
               Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerRemainderQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerNegateQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.booleanOfQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.properListQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.closureArityQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareDataQ, sameAs,
               sameProfile, Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compared,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareProfile, node, Pattern.apply.injEq,
                   String.reduceEq, false_and,
               reduceCtorEq] at termOf <;>
               first
                 | exact absurd (applyHead_mem' termOf.1) (by decide)
                 | exact absurd (applyHead_mem' termOf.1.symm) (by decide)
                 | exact denote_conforms _ _ denoted))

set_option hygiene false in
/-- The question a question term is, from an answer to it, with `termOf` its term and `denoted` its answer. -/
macro "question_of " h:ident : tactic =>
  `(tactic| (obtain ⟨q, termOf, denoted⟩ := answer_inv $h
             cases q <;> simp only [questionTerm, lookupQ, extendQ, lengthQ, countEqQ, reverseOntoQ, appendQ,
               oneValueQ, acceptsGuardQ, guardActiveQ, nthQ, recBindingsQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.sameDataQ, bothQ, matchQ, matchFieldsQ,
               erasePinsQ, erasePinsFieldsQ, applyAtQ, fetchQ, execQ, executeQ, startQ, finishQ, applyClosureQ,
               actorQ, returnQ, runQ, unwindQ, chooseClauseQ, executeVariableQ, finishConsQ, finishPrimitiveQ,
                   applyLambdaQ, applyRecursiveQ, returnApplyQ, returnLetQ, returnGatherQ, returnGuardQ,
                   returnGuardRequiredQ, returnMatchFailQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.applyQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerAddQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerSubtractQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerMultiplyQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerDivideQ,
               Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerRemainderQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.integerNegateQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.booleanOfQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.properListQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.closureArityQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareDataQ,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.sameAs,
               Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.sameProfile,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compared,
                   Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareProfile, node, Pattern.apply.injEq,
                   String.reduceEq, false_and,
               reduceCtorEq] at termOf <;>
             try first
               | exact absurd (applyHead_mem' termOf.1) (by decide)
               | exact absurd (applyHead_mem' termOf.1.symm) (by decide)))

theorem answer_lookup_conforms {e n a : Pattern} (answered : answer (lookupQ e n) = some a) :
    Conforms values .lookup a := by
  conforms_by answered

theorem extend_conforms {e vs a : Pattern} (h : answer (extendQ e vs) = some a) :
    Conforms values .environment a := by
  conforms_by h

theorem countEq_conforms {m n a : Pattern} (h : answer (countEqQ m n) = some a) : Conforms values .decision a := by
  conforms_by h

theorem append_conforms {xs ys a : Pattern} (h : answer (appendQ xs ys) = some a) : Conforms values .values a := by
  conforms_by h

theorem guardActive_conforms {k a : Pattern} (h : answer (guardActiveQ k) = some a) : Conforms values .decision a := by
  conforms_by h

theorem recBindings_conforms {g defs st c a : Pattern} (h : answer (recBindingsQ g defs st c) = some a) :
    Conforms values .values a := by
  conforms_by h

theorem sameData_conforms {v w a : Pattern} (h : answer (sameDataQ v w) = some a) : Conforms values .sameJ a := by
  conforms_by h

theorem match_conforms {p v env a : Pattern} (h : answer (matchQ p v env) = some a) : Conforms values .matched a := by
  conforms_by h

theorem unwind_conforms {f k a : Pattern} (h : answer (unwindQ f k) = some a) : Conforms values .state a := by
  conforms_by h

theorem length_conforms {vs a : Pattern} (h : answer (lengthQ vs) = some a) : Conforms values .count a := by
  conforms_by h

theorem reverseOnto_conforms {xs acc a : Pattern} (h : answer (reverseOntoQ xs acc) = some a) :
    Conforms values .values a := by
  conforms_by h

theorem oneValue_conforms_answer {vs a : Pattern} (h : answer (oneValueQ vs) = some a) : Conforms values .single a := by
  conforms_by h

theorem nth_conforms {defs n a : Pattern} (h : answer (nthQ defs n) = some a) : Conforms values .definition a := by
  conforms_by h

theorem lex_conforms {x y a : Pattern} (h : answer (node "R16Lex" [x, y]) = some a) : Conforms values .orderJ a := by
  conforms_by h

theorem both_conforms {x y a : Pattern} (h : answer (bothQ x y) = some a) : Conforms values .matched a := by
  conforms_by h

theorem matchFields_conforms {ps vs env a : Pattern} (h : answer (matchFieldsQ ps vs env) = some a) :
    Conforms values .matched a := by
  conforms_by h

theorem applyAt_conforms {op : Primitive} {args a : Pattern} (h : answer (applyAtQ op args) = some a) :
    Conforms values .primitiveJ a := by
  conforms_by h

theorem erasePins_conforms {p a : Pattern} (h : answer (erasePinsQ p) = some a) : Conforms values .pattern a := by
  conforms_by h

theorem erasePinsFields_conforms {ps a : Pattern} (h : answer (erasePinsFieldsQ ps) = some a) :
    Conforms values .patterns a := by
  conforms_by h

theorem chooseClause_conforms {args cs env k a : Pattern} (h : answer (chooseClauseQ args cs env k) = some a) :
    Conforms values .state a := by
  conforms_by h

/-- One premise asked of a question the step relation answers as the denotation does. -/
theorem asked_one {step : Pattern → Pattern → Prop} {p : Premise machine Pattern} {σ : List Pattern}
    (agrees : Agrees step (p.ask σ)) : AskedWithin answer (Agrees step) [p] (σ.map some) :=
  ⟨fun q asked => by
    rw [Premise.question?_map_some] at asked
    cases asked
    exact agrees, trivial⟩

end Mettapedia.Languages.Erlang.MachineJudgments
