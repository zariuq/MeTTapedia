module

public import Mettapedia.Languages.Erlang.MachinePrimitives

/-!
# The machine's steps as dispatch groups

A step of the machine (`MachineState.step?`) is the question `ErRun(arena, state)`, answered by the next state or the
internal error the step reaches. The program is data: its arena, a radix-16 trie of its instructions. The groups
follow `Machine.lean` function by function:

* `ErRun`: by the kind of state: evaluate an instruction, return values, or choose a clause (a request or a halted
  state has no step, and no arm);
* `ErExec`: fetch the instruction at a reference (`ErFetch`, answered by the arena's fetch rules) and execute it;
* `ErExecute`: one arm per instruction; a variable is found or unbound (`ErExecuteVariable`);
* `ErStart` and `ErFinish`: evaluating the arguments of a build, left to right, and finishing it (a cons cell by
  `ErFinishCons`, a primitive by `ErFinishPrimitive`);
* `ErApplyClosure`: one arm per kind of function value, `badfun` for every value that is not a closure; a lambda
  (`ErApplyLambda`) or a recursive definition (`ErApplyRecursive`) checks the arity, then fetches its code;
* `ErActor`: an actor request, `effectful_guard` inside a guard, `badarg` otherwise;
* `ErReturn`: one arm per frame kind; where the values decide, the frame's own question (`ErReturnApply`,
  `ErReturnLet`, `ErReturnGather`, `ErReturnGuard`, `ErReturnGuardRequired`, `ErReturnMatchFail`).

`ErRun`, `ErExecute`, `ErStart`, `ErFinish`, `ErApplyClosure` and `ErReturn` are exclusive: their arms' shapes are
apart, so they lower to two rules an arm. A constructor that needs a verdict goes to a second level of its own, the
step question restricted to that constructor, whose arms are tried in order.

The evaluation order is the machine's profile: the function before its arguments, arguments and fields left to right.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.MachineJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding
open Mettapedia.GSLT.LanguageDef.ModuleFormat.Radix16Arithmetic (node)
open Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives (decision primitiveIs primitiveValue primitiveProfile
  applyQ)

/-- A single-value vector of a term. -/
def oneValueTerm (v : Pattern) : Pattern := node "ErValuesCons" [v, node "ErValuesNil"]

/-- An internal error, as the answer of a step. -/
def invalidTerm (diagnosticTerm : Pattern) : Pattern := node "ErInvalid" [diagnosticTerm]

/-! ## Exec and Execute -/

def execFound : MArm :=
  ⟨"ExecFound", .con "ErExec" (Shape.holes 4),
    [⟨[0, 1], fun xs => fetchQ (read xs 0) (read xs 1), .slot, .con "ErSlotCode" [.hole]⟩,
      ⟨[0, 1, 4, 2, 3], fun xs => executeQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4), .state, .hole⟩],
    fun σ => bound σ 5⟩

def execMissing : MArm :=
  ⟨"ExecMissing", .con "ErExec" (Shape.holes 4),
    [⟨[0, 1], fun xs => fetchQ (read xs 0) (read xs 1), .slot, .con "ErSlotEmpty" []⟩],
    fun σ => invalidTerm (node "ErMissingCode" [bound σ 1])⟩

/-- **Evaluating the instruction at a reference** (`evaluateInstruction`). -/
def execGroup : Group machine String := ⟨"ErExec", [execFound, execMissing]⟩

/-- An instruction's shape in the execute question. -/
def executing (held : Shape String) : Shape String := .con "ErExecute" [.hole, .hole, held, .hole, .hole]

def executeLiteral : MArm :=
  ⟨"ExecuteLiteral", executing (.con "ErILiteral" [.hole]), [],
    fun σ => node "ErReturned" [oneValueTerm (bound σ 2), bound σ 4]⟩

/-- A variable: the second level (`ErExecuteVariable`) looks it up. -/
def executeVariable : MArm :=
  ⟨"ExecuteVariable", executing (.con "ErIVariable" [.hole]),
    [⟨[0, 1, 2, 3, 4], fun xs => executeVariableQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4), .state,
      .hole⟩],
    fun σ => bound σ 5⟩

def executeLambda : MArm :=
  ⟨"ExecuteLambda", executing (.con "ErILambda" [.hole, .hole]), [],
    fun σ => node "ErReturned"
      [oneValueTerm (node "ErClosure" [bound σ 2, node "ErLambdaFunction" [bound σ 1], bound σ 4]), bound σ 5]⟩

def executeApply : MArm :=
  ⟨"ExecuteApply", executing (.con "ErIApply" [.hole, .hole]), [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 4, node "ErKApply" [bound σ 3, bound σ 4, bound σ 5]]⟩

def executeLet : MArm :=
  ⟨"ExecuteLet", executing (.con "ErILet" [.hole, .hole, .hole]), [],
    fun σ => node "ErEvaluate" [bound σ 3, bound σ 5, node "ErKLet" [bound σ 2, bound σ 4, bound σ 5, bound σ 6]]⟩

def executeLetRec : MArm :=
  ⟨"ExecuteLetRec", executing (.con "ErILetRec" [.hole, .hole]),
    [⟨[1, 2, 4], fun xs => recBindingsQ (read xs 0) (read xs 1) (count 0) (read xs 2), .values, .hole⟩,
      ⟨[4, 6], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 3, bound σ 7, bound σ 5]⟩

def executeSequence : MArm :=
  ⟨"ExecuteSequence", executing (.con "ErISequence" [.hole, .hole]), [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 4, node "ErKSequence" [bound σ 3, bound σ 4, bound σ 5]]⟩

/-- A build's arguments start, the build's kind given. -/
def executeBuild (label held : String) (kind : Pattern) : MArm :=
  ⟨label, executing (.con held [.hole]),
    [⟨[0, 2, 3, 4], fun xs => startQ (read xs 0) kind (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 5⟩

def executeCons : MArm :=
  ⟨"ExecuteCons", executing (.con "ErICons" [.hole, .hole]),
    [⟨[0, 2, 3, 4, 5], fun xs => startQ (read xs 0) (node "ErBuildCons")
      (node "ErCodesCons" [read xs 1, node "ErCodesCons" [read xs 2, node "ErCodesNil"]]) (read xs 3) (read xs 4),
      .state, .hole⟩],
    fun σ => bound σ 6⟩

/-- An operator's build: a primitive or an actor operation. -/
def executeOperator (label held buildLabel : String) : MArm :=
  ⟨label, executing (.con held [.hole, .hole]),
    [⟨[0, 2, 3, 4, 5], fun xs => startQ (read xs 0) (node buildLabel [read xs 1]) (read xs 2) (read xs 3) (read xs 4),
      .state, .hole⟩],
    fun σ => bound σ 6⟩

def executeCase : MArm :=
  ⟨"ExecuteCase", executing (.con "ErICase" [.hole, .hole]), [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 4, node "ErKCase" [bound σ 3, bound σ 4, bound σ 5]]⟩

def executeMatchFail : MArm :=
  ⟨"ExecuteMatchFail", executing (.con "ErIMatchFail" [.hole]), [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 3, node "ErKMatchFail" [bound σ 4]]⟩

/-- **Executing an instruction** (`execute`): exclusive on the instruction. -/
def executeGroup : Group machine String :=
  ⟨"ErExecute", [executeLiteral, executeVariable, executeLambda, executeApply, executeLet, executeLetRec,
    executeSequence, executeBuild "ExecuteValues" "ErIValues" (node "ErBuildValues"),
    executeBuild "ExecuteTuple" "ErITuple" (node "ErBuildTuple"), executeCons, executeCase,
    executeOperator "ExecutePrimitive" "ErIPrimitive" "ErBuildPrimitive",
    executeOperator "ExecuteActor" "ErIActor" "ErBuildActor", executeMatchFail]⟩

def variableFound : MArm :=
  ⟨"VariableFound", .con "ErExecuteVariable" (Shape.holes 5),
    [⟨[3, 2], fun xs => lookupQ (read xs 0) (read xs 1), .lookup, .con "ErFound" [.hole]⟩],
    fun σ => node "ErReturned" [oneValueTerm (bound σ 5), bound σ 4]⟩

def variableUnbound : MArm :=
  ⟨"VariableUnbound", .con "ErExecuteVariable" (Shape.holes 5),
    [⟨[3, 2], fun xs => lookupQ (read xs 0) (read xs 1), .lookup, .con "ErMissing" []⟩],
    fun σ => invalidTerm (node "ErUnboundVariable" [bound σ 2])⟩

/-- **Executing a variable**: found in the environment, or unbound. -/
def executeVariableGroup : Group machine String := ⟨"ErExecuteVariable", [variableFound, variableUnbound]⟩

/-! ## Start and Finish -/

def startNone : MArm :=
  ⟨"StartNone", .con "ErStart" [.hole, .hole, .con "ErCodesNil" [], .hole, .hole],
    [⟨[0, 1, 3], fun xs => finishQ (read xs 0) (read xs 1) (node "ErValuesNil") (read xs 2), .state, .hole⟩],
    fun σ => bound σ 4⟩

def startSome : MArm :=
  ⟨"StartSome", .con "ErStart" [.hole, .hole, .con "ErCodesCons" [.hole, .hole], .hole, .hole], [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 4,
      node "ErKGather" [bound σ 1, bound σ 3, bound σ 4, node "ErValuesNil", bound σ 5]]⟩

/-- **Starting the arguments of a build** (`startArguments`), left to right: exclusive on the arguments. -/
def startGroup : Group machine String := ⟨"ErStart", [startNone, startSome]⟩

/-- A build's kind in the finish question. -/
def finishing (kind vs : Shape String) : Shape String := .con "ErFinish" [.hole, kind, vs, .hole]

def finishValues : MArm :=
  ⟨"FinishValues", finishing (.con "ErBuildValues" []) .hole, [], fun σ => node "ErReturned" [bound σ 1, bound σ 2]⟩

def finishTuple : MArm :=
  ⟨"FinishTuple", finishing (.con "ErBuildTuple" []) .hole, [],
    fun σ => node "ErReturned" [oneValueTerm (node "ErTuple" [bound σ 1]), bound σ 2]⟩

/-- A cons cell: the second level (`ErFinishCons`) checks that there are two values. -/
def finishCons : MArm :=
  ⟨"FinishCons", finishing (.con "ErBuildCons" []) .hole,
    [⟨[0, 1, 2], fun xs => finishConsQ (read xs 0) (read xs 1) (read xs 2), .state, .hole⟩], fun σ => bound σ 3⟩

def finishApply : MArm :=
  ⟨"FinishApply", finishing (.con "ErBuildApply" [.hole]) .hole,
    [⟨[0, 1, 2, 3], fun xs => applyClosureQ (read xs 0) (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 4⟩

/-- A primitive: the second level (`ErFinishPrimitive`) applies it. -/
def finishPrimitive : MArm :=
  ⟨"FinishPrimitive", finishing (.con "ErBuildPrimitive" [.hole]) .hole,
    [⟨[0, 1, 2, 3], fun xs => finishPrimitiveQ (read xs 0) (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 4⟩

def finishActor : MArm :=
  ⟨"FinishActor", finishing (.con "ErBuildActor" [.hole]) .hole,
    [⟨[1, 2, 3], fun xs => actorQ (read xs 0) (read xs 1) (read xs 2), .state, .hole⟩],
    fun σ => bound σ 4⟩

/-- **Finishing a build** (`finishBuild`): exclusive on the build. -/
def finishGroup : Group machine String :=
  ⟨"ErFinish", [finishValues, finishTuple, finishCons, finishApply, finishPrimitive, finishActor]⟩

def finishConsPair : MArm :=
  ⟨"FinishConsPair",
    .con "ErFinishCons" [.hole, .con "ErValuesCons" [.hole, .con "ErValuesCons" [.hole, .con "ErValuesNil" []]], .hole],
    [], fun σ => node "ErReturned" [oneValueTerm (node "ErCons" [bound σ 1, bound σ 2]), bound σ 3]⟩

def finishConsArity : MArm :=
  ⟨"FinishConsArity", .con "ErFinishCons" (Shape.holes 3), [⟨[1], fun xs => lengthQ (read xs 0), .count, .hole⟩],
    fun σ => invalidTerm (node "ErReturnArity" [count 2, bound σ 3])⟩

/-- **Finishing a cons cell**: two values, or an internal error. -/
def finishConsGroup : Group machine String := ⟨"ErFinishCons", [finishConsPair, finishConsArity]⟩

def finishPrimitiveValue : MArm :=
  ⟨"FinishPrimitiveValue", .con "ErFinishPrimitive" (Shape.holes 4),
    [⟨[1, 2], fun xs => node "ErApplyPrimitive" [read xs 0, read xs 1], .primitiveJ,
      .con "ErPrimitiveIs" [.con "ErPrimitiveValue" [.hole]]⟩],
    fun σ => node "ErReturned" [oneValueTerm (bound σ 4), bound σ 3]⟩

def finishPrimitiveFault : MArm :=
  ⟨"FinishPrimitiveFault", .con "ErFinishPrimitive" (Shape.holes 4),
    [⟨[1, 2], fun xs => node "ErApplyPrimitive" [read xs 0, read xs 1], .primitiveJ,
      .con "ErPrimitiveIs" [.con "ErPrimitiveFault" [.hole]]⟩,
      ⟨[4, 3], fun xs => unwindQ (read xs 0) (read xs 1), .state, .hole⟩],
    fun σ => bound σ 5⟩

def finishPrimitiveProfile : MArm :=
  ⟨"FinishPrimitiveProfile", .con "ErFinishPrimitive" (Shape.holes 4),
    [⟨[1, 2], fun xs => node "ErApplyPrimitive" [read xs 0, read xs 1], .primitiveJ,
      .con "ErPrimitiveIs" [.con "ErPrimitiveProfileRequired" [.hole, .hole]]⟩],
    fun σ => invalidTerm (node "ErComparisonProfileRequired" [bound σ 4, bound σ 5])⟩

/-- **Finishing a primitive application**: its value, its fault, or the profile it requires. -/
def finishPrimitiveGroup : Group machine String :=
  ⟨"ErFinishPrimitive", [finishPrimitiveValue, finishPrimitiveFault, finishPrimitiveProfile]⟩

/-! ## ApplyClosure -/

/-- A closure's shape in the apply question. -/
def applyingClosure (reference : Shape String) : Shape String :=
  .con "ErApplyClosure" [.hole, .con "ErClosure" [.hole, reference, .hole], .hole, .hole]

/-- The arity of the closure, at `arity`, is the length of the arguments, at `arguments`; the length binds at
`length`. -/
def arityPremises (arity arguments length : Nat) (verdict : String) : List (Premise machine Pattern) :=
  [⟨[arguments], fun xs => lengthQ (read xs 0), .count, .hole⟩,
    ⟨[arity, length], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con verdict []⟩]

def applyToLambda : MArm :=
  ⟨"ApplyToLambda", applyingClosure (.con "ErLambdaFunction" [.hole]),
    [⟨[0, 1, 2, 3, 4, 5], fun xs => applyLambdaQ (read xs 0) (read xs 1) (read xs 2) (read xs 3)
        (read xs 4) (read xs 5),
      .state, .hole⟩],
    fun σ => bound σ 6⟩

def applyToRecursive : MArm :=
  ⟨"ApplyToRecursive", applyingClosure (.con "ErRecursiveFunction" [.hole, .hole]),
    [⟨[0, 1, 2, 3, 4, 5, 6], fun xs => applyRecursiveQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4)
      (read xs 5) (read xs 6), .state, .hole⟩],
    fun σ => bound σ 7⟩

/-! `badfun`: one arm per head of a value that is not a closure. -/

def applyBadFunAtom : MArm :=
  ⟨"ApplyBadFunAtom", .con "ErApplyClosure" [.hole, .con "ErAtom" (Shape.holes 1), .hole, .hole],
    [⟨[1, 3], fun xs => unwindQ (node "ErBadfun" [node "ErAtom" [read xs 0]]) (read xs 1), .state, .hole⟩],
    fun σ => bound σ 4⟩

def applyBadFunInteger : MArm :=
  ⟨"ApplyBadFunInteger", .con "ErApplyClosure" [.hole, .con "ErInteger" (Shape.holes 2), .hole, .hole],
    [⟨[1, 2, 4], fun xs => unwindQ (node "ErBadfun" [node "ErInteger" [read xs 0, read xs 1]]) (read xs 2),
        .state, .hole⟩],
    fun σ => bound σ 5⟩

def applyBadFunPid : MArm :=
  ⟨"ApplyBadFunPid", .con "ErApplyClosure" [.hole, .con "ErPid" (Shape.holes 1), .hole, .hole],
    [⟨[1, 3], fun xs => unwindQ (node "ErBadfun" [node "ErPid" [read xs 0]]) (read xs 1), .state, .hole⟩],
    fun σ => bound σ 4⟩

def applyBadFunNil : MArm :=
  ⟨"ApplyBadFunNil", .con "ErApplyClosure" [.hole, .con "ErNil" [], .hole, .hole],
    [⟨[2], fun xs => unwindQ (node "ErBadfun" [node "ErNil"]) (read xs 0), .state, .hole⟩],
    fun σ => bound σ 3⟩

def applyBadFunCons : MArm :=
  ⟨"ApplyBadFunCons", .con "ErApplyClosure" [.hole, .con "ErCons" (Shape.holes 2), .hole, .hole],
    [⟨[1, 2, 4], fun xs => unwindQ (node "ErBadfun" [node "ErCons" [read xs 0, read xs 1]]) (read xs 2),
        .state, .hole⟩],
    fun σ => bound σ 5⟩

def applyBadFunTuple : MArm :=
  ⟨"ApplyBadFunTuple", .con "ErApplyClosure" [.hole, .con "ErTuple" (Shape.holes 1), .hole, .hole],
    [⟨[1, 3], fun xs => unwindQ (node "ErBadfun" [node "ErTuple" [read xs 0]]) (read xs 1), .state, .hole⟩],
    fun σ => bound σ 4⟩

/-- **Applying a function value** (`applyClosure`): exclusive on the value. -/
def applyClosureGroup : Group machine String :=
  ⟨"ErApplyClosure", [applyToLambda, applyToRecursive, applyBadFunAtom, applyBadFunInteger, applyBadFunPid,
    applyBadFunNil, applyBadFunCons, applyBadFunTuple]⟩

def applyLambda : MArm :=
  ⟨"ApplyLambda", .con "ErApplyLambda" (Shape.holes 6),
    arityPremises 1 4 6 "ErYes" ++
      [⟨[0, 2], fun xs => fetchQ (read xs 0) (read xs 1), .slot, .con "ErSlotCode" [.con "ErILambda" [.hole, .hole]]⟩,
        ⟨[7, 1], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con "ErYes" []⟩,
        ⟨[3, 4], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 8, bound σ 9, bound σ 5]⟩

def applyLambdaArity : MArm :=
  ⟨"ApplyLambdaArity", .con "ErApplyLambda" (Shape.holes 6),
    arityPremises 1 4 6 "ErYes" ++
      [⟨[0, 2], fun xs => fetchQ (read xs 0) (read xs 1), .slot, .con "ErSlotCode" [.con "ErILambda" [.hole, .hole]]⟩,
        ⟨[7, 1], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con "ErNo" []⟩],
    fun σ => invalidTerm (node "ErReturnArity" [bound σ 7, bound σ 1])⟩

def applyLambdaMissing : MArm :=
  ⟨"ApplyLambdaMissing", .con "ErApplyLambda" (Shape.holes 6), arityPremises 1 4 6 "ErYes",
    fun σ => invalidTerm (node "ErMissingCode" [bound σ 2])⟩

def applyLambdaBadArity : MArm :=
  ⟨"ApplyLambdaBadArity", .con "ErApplyLambda" (Shape.holes 6),
    arityPremises 1 4 6 "ErNo" ++
      [⟨[1, 2, 3, 4, 5], fun xs => unwindQ (node "ErBadarity" [node "ErClosure" [read xs 0,
        node "ErLambdaFunction" [read xs 1], read xs 2], read xs 3]) (read xs 4), .state, .hole⟩],
    fun σ => bound σ 7⟩

/-- **Applying a lambda closure**: the arity, then the lambda at its code. -/
def applyLambdaGroup : Group machine String :=
  ⟨"ErApplyLambda", [applyLambda, applyLambdaArity, applyLambdaMissing, applyLambdaBadArity]⟩

def applyRecursive : MArm :=
  ⟨"ApplyRecursive", .con "ErApplyRecursive" (Shape.holes 7),
    arityPremises 1 5 7 "ErYes" ++
      [⟨[0, 2], fun xs => fetchQ (read xs 0) (read xs 1), .slot, .con "ErSlotCode" [.con "ErILetRec" [.hole, .hole]]⟩,
        ⟨[8, 3], fun xs => nthQ (read xs 0) (read xs 1), .definition, .con "ErDefinition" [.hole, .hole]⟩,
        ⟨[10, 1], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con "ErYes" []⟩,
        ⟨[2, 8, 4], fun xs => recBindingsQ (read xs 0) (read xs 1) (count 0) (read xs 2), .values, .hole⟩,
        ⟨[4, 12], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩,
        ⟨[13, 5], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 11, bound σ 14, bound σ 6]⟩

def applyRecursiveInvalid : MArm :=
  ⟨"ApplyRecursiveInvalid", .con "ErApplyRecursive" (Shape.holes 7), arityPremises 1 5 7 "ErYes",
    fun σ => invalidTerm (node "ErInvalidRecursiveGroup" [bound σ 2, bound σ 3])⟩

def applyRecursiveBadArity : MArm :=
  ⟨"ApplyRecursiveBadArity", .con "ErApplyRecursive" (Shape.holes 7),
    arityPremises 1 5 7 "ErNo" ++
      [⟨[1, 2, 3, 4, 5, 6], fun xs => unwindQ (node "ErBadarity" [node "ErClosure" [read xs 0,
        node "ErRecursiveFunction" [read xs 1, read xs 2], read xs 3], read xs 4]) (read xs 5), .state, .hole⟩],
    fun σ => bound σ 8⟩

/-- **Applying a closure of a recursive definition**: the arity, then the definition in its group. -/
def applyRecursiveGroup : Group machine String :=
  ⟨"ErApplyRecursive", [applyRecursive, applyRecursiveInvalid, applyRecursiveBadArity]⟩

/-! ## Actor requests -/

/-- An operation's shape in the actor question. -/
def requesting (op : String) (vs : Shape String) : Shape String := .con "ErActor" [.con op [], vs, .hole]

/-- Raising `badarg`, the continuation at `frames`. -/
def raiseBadarg (frames : Nat) : Premise machine Pattern :=
  ⟨[frames], fun xs => unwindQ (node "ErBadarg") (read xs 0), .state, .hole⟩

def actorSelf : MArm :=
  ⟨"ActorSelf", requesting "ErSelf" (.con "ErValuesNil" []), [], fun σ => node "ErRequest" [node "ErRSelf", bound σ 0]⟩

def actorSelfBadarg : MArm :=
  ⟨"ActorSelfBadarg", requesting "ErSelf" .hole, [raiseBadarg 1], fun σ => bound σ 2⟩

def actorEffectful : MArm :=
  ⟨"ActorEffectful", .con "ErActor" (Shape.holes 3),
    [⟨[2], fun xs => guardActiveQ (read xs 0), .decision, .con "ErYes" []⟩],
    fun _ => invalidTerm (node "ErEffectfulGuard")⟩

def actorSpawn : MArm :=
  ⟨"ActorSpawn", requesting "ErSpawn"
      (.con "ErValuesCons" [.con "ErClosure" [.con "ErZero" [], .hole, .hole], .con "ErValuesNil" []]), [],
    fun σ => node "ErRequest" [node "ErRSpawn" [node "ErClosure" [node "ErZero", bound σ 0, bound σ 1]], bound σ 2]⟩

def actorSend : MArm :=
  ⟨"ActorSend", requesting "ErSend"
      (.con "ErValuesCons" [.con "ErPid" [.hole], .con "ErValuesCons" [.hole, .con "ErValuesNil" []]]), [],
    fun σ => node "ErRequest" [node "ErRSend" [node "ErPid" [bound σ 0], bound σ 1], bound σ 2]⟩

/-- A request without arguments. -/
def actorPlain (label op request : String) : MArm :=
  ⟨label, requesting op (.con "ErValuesNil" []), [], fun σ => node "ErRequest" [node request, bound σ 0]⟩

def actorBadarg : MArm := ⟨"ActorBadarg", .con "ErActor" (Shape.holes 3), [raiseBadarg 2], fun σ => bound σ 3⟩

/-- **An actor request** (`actorRequest`). -/
def actorGroup : Group machine String :=
  ⟨"ErActor", [actorSelf, actorSelfBadarg, actorEffectful, actorSpawn, actorSend,
    actorPlain "ActorPeek" "ErPeekMessage" "ErRPeek", actorPlain "ActorNext" "ErNextMessage" "ErRNext",
    actorPlain "ActorRemove" "ErRemoveMessage" "ErRRemove", actorPlain "ActorWait" "ErWaitInfinity" "ErRWait",
    actorBadarg]⟩

/-! ## Return -/

/-- A frame's shape in the return question. -/
def returning (frame : Shape String) : Shape String := .con "ErReturn" [.hole, .hole, frame]

/-- A frame's fields in its own return question, after the arena and the values. -/
def returningTo (question : String) (fields : List (Shape String)) : Shape String :=
  .con question (.hole :: .hole :: fields)

/-- One value, at `vs`, bound at `bound`. -/
def oneOf (vs : Nat) (verdict : Shape String) : Premise machine Pattern :=
  ⟨[vs], fun xs => oneValueQ (read xs 0), .single, verdict⟩

def returnDone : MArm :=
  ⟨"ReturnDone", returning (.con "ErKDone" []), [], fun σ => node "ErDone" [bound σ 1]⟩

def returnApply : MArm :=
  ⟨"ReturnApply", returningTo "ErReturnApply" (Shape.holes 3),
    [oneOf 1 (.con "ErOne" [.hole]),
      ⟨[0, 5, 2, 3, 4], fun xs => startQ (read xs 0) (node "ErBuildApply" [read xs 1]) (read xs 2) (read xs 3)
        (read xs 4), .state, .hole⟩],
    fun σ => bound σ 6⟩

/-- Not one value, after a frame with `holes` holes. -/
def returnNotOne (label frame : String) (holes : Nat) : MArm :=
  ⟨label, returningTo frame (Shape.holes holes), [oneOf 1 (.con "ErNotOne" [.hole])],
    fun σ => invalidTerm (node "ErReturnArity" [count 1, bound σ (holes + 2)])⟩

def returnLet : MArm :=
  ⟨"ReturnLet", returningTo "ErReturnLet" (Shape.holes 4),
    [⟨[1], fun xs => lengthQ (read xs 0), .count, .hole⟩,
      ⟨[6, 2], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con "ErYes" []⟩,
      ⟨[4, 1], fun xs => extendQ (read xs 0) (read xs 1), .environment, .hole⟩],
    fun σ => node "ErEvaluate" [bound σ 3, bound σ 7, bound σ 5]⟩

def returnLetArity : MArm :=
  ⟨"ReturnLetArity", returningTo "ErReturnLet" (Shape.holes 4),
    [⟨[1], fun xs => lengthQ (read xs 0), .count, .hole⟩,
      ⟨[6, 2], fun xs => countEqQ (read xs 0) (read xs 1), .decision, .con "ErNo" []⟩],
    fun σ => invalidTerm (node "ErReturnArity" [bound σ 2, bound σ 6])⟩

def returnSequence : MArm :=
  ⟨"ReturnSequence", returning (.con "ErKSequence" (Shape.holes 3)), [],
    fun σ => node "ErEvaluate" [bound σ 2, bound σ 3, bound σ 4]⟩

def returnGatherLast : MArm :=
  ⟨"ReturnGatherLast", returningTo "ErReturnGather" [.hole, .con "ErCodesNil" [], .hole, .hole, .hole],
    [oneOf 1 (.con "ErOne" [.hole]),
      ⟨[6, 4], fun xs => reverseOntoQ (node "ErValuesCons" [read xs 0, read xs 1]) (node "ErValuesNil"), .values,
        .hole⟩,
      ⟨[0, 2, 7, 5], fun xs => finishQ (read xs 0) (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 8⟩

def returnGatherMore : MArm :=
  ⟨"ReturnGatherMore", returningTo "ErReturnGather" [.hole, .con "ErCodesCons" [.hole, .hole], .hole, .hole, .hole],
    [oneOf 1 (.con "ErOne" [.hole])],
    fun σ => node "ErEvaluate" [bound σ 3, bound σ 5,
      node "ErKGather" [bound σ 2, bound σ 4, bound σ 5, node "ErValuesCons" [bound σ 8, bound σ 6], bound σ 7]]⟩

def returnCase : MArm :=
  ⟨"ReturnCase", returning (.con "ErKCase" (Shape.holes 3)), [],
    fun σ => node "ErChoose" [bound σ 1, bound σ 2, bound σ 3, bound σ 4]⟩

def returnGuard : MArm :=
  ⟨"ReturnGuard", returningTo "ErReturnGuard" (Shape.holes 6),
    [⟨[1], fun xs => acceptsGuardQ (read xs 0), .decision, .con "ErYes" []⟩],
    fun σ => node "ErEvaluate" [bound σ 4, bound σ 5, bound σ 7]⟩

def returnGuardFailed : MArm :=
  ⟨"ReturnGuardFailed", returningTo "ErReturnGuard" (Shape.holes 6),
    [⟨[1], fun xs => acceptsGuardQ (read xs 0), .decision, .con "ErNo" []⟩],
    fun σ => node "ErChoose" [bound σ 2, bound σ 3, bound σ 6, bound σ 7]⟩

def returnGuardRequired : MArm :=
  ⟨"ReturnGuardRequired", returningTo "ErReturnGuardRequired" (Shape.holes 5),
    [⟨[1], fun xs => acceptsGuardQ (read xs 0), .decision, .con "ErYes" []⟩], fun σ => invalidTerm (bound σ 2)⟩

def returnGuardRequiredFailed : MArm :=
  ⟨"ReturnGuardRequiredFailed", returningTo "ErReturnGuardRequired" (Shape.holes 5),
    [⟨[1], fun xs => acceptsGuardQ (read xs 0), .decision, .con "ErNo" []⟩],
    fun σ => node "ErChoose" [bound σ 3, bound σ 4, bound σ 5, bound σ 6]⟩

def returnMatchFail : MArm :=
  ⟨"ReturnMatchFail", returningTo "ErReturnMatchFail" [.hole],
    [oneOf 1 (.con "ErOne" [.hole]),
      ⟨[3, 2], fun xs => unwindQ (node "ErMatchFail" [read xs 0]) (read xs 1), .state, .hole⟩],
    fun σ => bound σ 4⟩

/-! A frame whose values decide goes to its own return question. -/

def returnToApply : MArm :=
  ⟨"ReturnToApply", returning (.con "ErKApply" (Shape.holes 3)),
    [⟨[0, 1, 2, 3, 4], fun xs => returnApplyQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4), .state,
        .hole⟩], fun σ => bound σ 5⟩

def returnToLet : MArm :=
  ⟨"ReturnToLet", returning (.con "ErKLet" (Shape.holes 4)),
    [⟨[0, 1, 2, 3, 4, 5], fun xs => returnLetQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4) (read xs 5),
        .state, .hole⟩], fun σ => bound σ 6⟩

def returnToGather : MArm :=
  ⟨"ReturnToGather", returning (.con "ErKGather" (Shape.holes 5)),
    [⟨[0, 1, 2, 3, 4, 5, 6], fun xs => returnGatherQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4)
        (read xs 5) (read xs 6), .state, .hole⟩], fun σ => bound σ 7⟩

def returnToGuard : MArm :=
  ⟨"ReturnToGuard", returning (.con "ErKGuard" (Shape.holes 6)),
    [⟨[0, 1, 2, 3, 4, 5, 6, 7], fun xs => returnGuardQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4)
        (read xs 5) (read xs 6) (read xs 7), .state, .hole⟩], fun σ => bound σ 8⟩

def returnToGuardRequired : MArm :=
  ⟨"ReturnToGuardRequired", returning (.con "ErKGuardRequired" (Shape.holes 5)),
    [⟨[0, 1, 2, 3, 4, 5, 6], fun xs => returnGuardRequiredQ (read xs 0) (read xs 1) (read xs 2) (read xs 3) (read xs 4)
        (read xs 5) (read xs 6), .state, .hole⟩], fun σ => bound σ 7⟩

def returnToMatchFail : MArm :=
  ⟨"ReturnToMatchFail", returning (.con "ErKMatchFail" (Shape.holes 1)),
    [⟨[0, 1, 2], fun xs => returnMatchFailQ (read xs 0) (read xs 1) (read xs 2), .state, .hole⟩], fun σ => bound σ 3⟩

/-- **Returning values to a continuation** (`returnValues`): exclusive on the frame. -/
def returnGroup : Group machine String :=
  ⟨"ErReturn", [returnDone, returnToApply, returnToLet, returnSequence, returnToGather, returnCase, returnToGuard,
    returnToGuardRequired, returnToMatchFail]⟩

/-- **Returning to an application frame**: one value, the function. -/
def returnApplyGroup : Group machine String :=
  ⟨"ErReturnApply", [returnApply, returnNotOne "ReturnApplyArity" "ErReturnApply" 3]⟩

/-- **Returning to a `let` frame**: as many values as variables. -/
def returnLetGroup : Group machine String := ⟨"ErReturnLet", [returnLet, returnLetArity]⟩

/-- **Returning to a gather frame**: one value, then the last argument or the next. -/
def returnGatherGroup : Group machine String :=
  ⟨"ErReturnGather", [returnGatherLast, returnGatherMore, returnNotOne "ReturnGatherArity" "ErReturnGather" 5]⟩

/-- **Returning to a guard frame**: the guard accepts, or the next clause. -/
def returnGuardGroup : Group machine String := ⟨"ErReturnGuard", [returnGuard, returnGuardFailed]⟩

/-- **Returning to a guard frame whose clause requires a profile**: the profile is required, or the next clause. -/
def returnGuardRequiredGroup : Group machine String :=
  ⟨"ErReturnGuardRequired", [returnGuardRequired, returnGuardRequiredFailed]⟩

/-- **Returning to a `match_fail` frame**: one value, the reason. -/
def returnMatchFailGroup : Group machine String :=
  ⟨"ErReturnMatchFail", [returnMatchFail, returnNotOne "ReturnMatchFailArity" "ErReturnMatchFail" 1]⟩

/-! ## A step -/

def runEvaluate : MArm :=
  ⟨"RunEvaluate", .con "ErRun" [.hole, .con "ErEvaluate" (Shape.holes 3)],
    [⟨[0, 1, 2, 3], fun xs => execQ (read xs 0) (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 4⟩

def runReturned : MArm :=
  ⟨"RunReturned", .con "ErRun" [.hole, .con "ErReturned" (Shape.holes 2)],
    [⟨[0, 1, 2], fun xs => returnQ (read xs 0) (read xs 1) (read xs 2), .state, .hole⟩], fun σ => bound σ 3⟩

def runChoose : MArm :=
  ⟨"RunChoose", .con "ErRun" [.hole, .con "ErChoose" (Shape.holes 4)],
    [⟨[1, 2, 3, 4], fun xs => chooseClauseQ (read xs 0) (read xs 1) (read xs 2) (read xs 3), .state, .hole⟩],
    fun σ => bound σ 5⟩

/-- **A step of the machine** (`MachineState.step?`): exclusive on the state; a request or a halted state has no
step. -/
def runGroup : Group machine String := ⟨"ErRun", [runEvaluate, runReturned, runChoose]⟩

/-! ## Answers of the step questions -/

theorem answer_fetch (cs : Array Instruction) (r : Code) :
    answer (fetchQ (codeArena cs) (TermEncoding.code r)) = some (slot cs[r]?) := answer_question (.fetchAt cs r)
theorem answer_exec (cs : Array Instruction) (r : Code) (env : Environment) (k : Continuation) :
    answer (execQ (codeArena cs) (TermEncoding.code r) (TermEncoding.environment env) (continuation k)) =
      some (outcome (evaluateInstruction ⟨cs, 0⟩ r env k)) := answer_question (.exec cs r env k)
theorem answer_execute (cs : Array Instruction) (r : Code) (held : Instruction) (env : Environment)
    (k : Continuation) :
    answer (executeQ (codeArena cs) (TermEncoding.code r) (instruction held) (TermEncoding.environment env)
      (continuation k)) = some (outcome (execute ⟨cs, 0⟩ r held env k)) := answer_question (.execute cs r held env k)
theorem answer_start (cs : Array Instruction) (kind : Build) (args : List Code) (env : Environment)
    (k : Continuation) :
    answer (startQ (codeArena cs) (build kind) (codes args) (TermEncoding.environment env) (continuation k)) =
      some (outcome (startArguments ⟨cs, 0⟩ kind args env k)) := answer_question (.start cs kind args env k)
theorem answer_finish (cs : Array Instruction) (kind : Build) (vs : List Value) (k : Continuation) :
    answer (finishQ (codeArena cs) (build kind) (TermEncoding.values vs) (continuation k)) =
      some (outcome (finishBuild ⟨cs, 0⟩ kind vs k)) := answer_question (.finish cs kind vs k)
theorem answer_applyClosure (cs : Array Instruction) (f : Value) (vs : List Value) (k : Continuation) :
    answer (applyClosureQ (codeArena cs) (value f) (TermEncoding.values vs) (continuation k)) =
      some (outcome (Erlang.applyClosure ⟨cs, 0⟩ f vs k)) := answer_question (.applyClosure cs f vs k)
theorem answer_actor (op : ActorOperation) (vs : List Value) (k : Continuation) :
    answer (actorQ (actorOperation op) (TermEncoding.values vs) (continuation k)) =
      some (outcome (actorRequest op vs k)) := answer_question (.actor op vs k)
theorem answer_return (cs : Array Instruction) (vs : List Value) (k : Continuation) :
    answer (returnQ (codeArena cs) (TermEncoding.values vs) (continuation k)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs k)) := answer_question (.returnTo cs vs k)

theorem answer_executeVariable (cs : Array Instruction) (r : Code) (index : Nat) (env : Environment)
    (k : Continuation) :
    answer (executeVariableQ (codeArena cs) (TermEncoding.code r) (count index) (TermEncoding.environment env)
      (continuation k)) = some (outcome (execute ⟨cs, 0⟩ r (.variable index) env k)) :=
  answer_question (.executeVariable cs r index env k)
theorem answer_finishCons (cs : Array Instruction) (vs : List Value) (k : Continuation) :
    answer (finishConsQ (codeArena cs) (TermEncoding.values vs) (continuation k)) =
      some (outcome (finishBuild ⟨cs, 0⟩ .cons vs k)) := answer_question (.finishCons cs vs k)
theorem answer_finishPrimitive (cs : Array Instruction) (op : Primitive) (vs : List Value) (k : Continuation) :
    answer (finishPrimitiveQ (codeArena cs) (primitive op) (TermEncoding.values vs) (continuation k)) =
      some (outcome (finishBuild ⟨cs, 0⟩ (.primitive op) vs k)) := answer_question (.finishPrimitive cs op vs k)
theorem answer_applyLambda (cs : Array Instruction) (arity : Nat) (c : Code) (captured : Environment)
    (vs : List Value) (k : Continuation) :
    answer (applyLambdaQ (codeArena cs) (count arity) (TermEncoding.code c) (TermEncoding.environment captured)
      (TermEncoding.values vs) (continuation k)) =
      some (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.lambda c) captured) vs k)) :=
  answer_question (.applyLambda cs arity c captured vs k)
theorem answer_applyRecursive (cs : Array Instruction) (arity : Nat) (group : Code) (slotIndex : Nat)
    (captured : Environment) (vs : List Value) (k : Continuation) :
    answer (applyRecursiveQ (codeArena cs) (count arity) (TermEncoding.code group) (count slotIndex)
      (TermEncoding.environment captured) (TermEncoding.values vs) (continuation k)) =
      some (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.recursive group slotIndex) captured) vs k)) :=
  answer_question (.applyRecursive cs arity group slotIndex captured vs k)
theorem answer_returnApply (cs : Array Instruction) (vs : List Value) (arguments : List Code) (env : Environment)
    (rest : Continuation) :
    answer (returnApplyQ (codeArena cs) (TermEncoding.values vs) (codes arguments) (TermEncoding.environment env)
      (continuation rest)) = some (outcome (returnValues ⟨cs, 0⟩ vs (.applyFunction arguments env :: rest))) :=
  answer_question (.returnApply cs vs arguments env rest)
theorem answer_returnLet (cs : Array Instruction) (vs : List Value) (arity : Nat) (body : Code) (env : Environment)
    (rest : Continuation) :
    answer (returnLetQ (codeArena cs) (TermEncoding.values vs) (count arity) (TermEncoding.code body)
      (TermEncoding.environment env) (continuation rest)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs (.letValues arity body env :: rest))) :=
  answer_question (.returnLet cs vs arity body env rest)
theorem answer_returnGather (cs : Array Instruction) (vs : List Value) (kind : Build) (remaining : List Code)
    (env : Environment) (collected : List Value) (rest : Continuation) :
    answer (returnGatherQ (codeArena cs) (TermEncoding.values vs) (build kind) (codes remaining)
      (TermEncoding.environment env) (TermEncoding.values collected) (continuation rest)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs (.gather kind remaining env collected :: rest))) :=
  answer_question (.returnGather cs vs kind remaining env collected rest)
theorem answer_returnGuard (cs : Array Instruction) (vs arguments : List Value) (remaining : List Clause)
    (body : Code) (boundEnv outer : Environment) (rest : Continuation) :
    answer (returnGuardQ (codeArena cs) (TermEncoding.values vs) (TermEncoding.values arguments) (clauses remaining)
      (TermEncoding.code body) (TermEncoding.environment boundEnv) (TermEncoding.environment outer)
      (continuation rest)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs (.guardResult arguments remaining body boundEnv outer :: rest))) :=
  answer_question (.returnGuard cs vs arguments remaining body boundEnv outer rest)
theorem answer_returnGuardRequired (cs : Array Instruction) (vs : List Value) (required : InternalError)
    (arguments : List Value) (remaining : List Clause) (outer : Environment) (rest : Continuation) :
    answer (returnGuardRequiredQ (codeArena cs) (TermEncoding.values vs) (diagnostic required)
      (TermEncoding.values arguments) (clauses remaining) (TermEncoding.environment outer) (continuation rest)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs (.guardRequired required arguments remaining outer :: rest))) :=
  answer_question (.returnGuardRequired cs vs required arguments remaining outer rest)
theorem answer_returnMatchFail (cs : Array Instruction) (vs : List Value) (rest : Continuation) :
    answer (returnMatchFailQ (codeArena cs) (TermEncoding.values vs) (continuation rest)) =
      some (outcome (returnValues ⟨cs, 0⟩ vs (.matchFail :: rest))) := answer_question (.returnMatchFail cs vs rest)

/-- The internal errors of a primitive are that the identity profile is required. -/
theorem eval_error {op : Primitive} {args : List Value} {e : InternalError} (failed : op.eval args = .error e) :
    ∃ l r, e = .comparisonProfileRequired l r := by
  cases op <;> rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;>
    simp [Primitive.eval] at failed
  all_goals (repeat' (split at failed)) <;> (try simp at failed)
  all_goals first
    | exact sameData_error x y e failed
    | exact Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangPrimitives.compareData_profile x y e failed

/-! ## The step groups dispatch as the machine -/

/-- Fire the first arm whose shape fits, with its run, leaving the result to show. -/
macro "fire_open " ran:term:max : tactic =>
  `(tactic| (skip_arms
             refine Eq.trans (firstMatch_fire (V := terms) answer rfl $ran) ?_))

/-- Fire the first arm whose shape fits, with its run. -/
macro "fire_with " ran:term:max : tactic => `(tactic| (fire_open $ran; rfl))

/-- Pass the first arm whose shape fits, its premises failing. -/
macro "pass_with " ran:term:max : tactic =>
  `(tactic| (skip_arms
             refine Eq.trans (firstMatch_pass (V := terms) answer rfl $ran) ?_))

theorem exec_dispatches (cs : Array Instruction) (r : Code) (env : Environment) (k : Continuation) : ∃ label,
    firstMatch answer execGroup.arms (execQ (codeArena cs) (TermEncoding.code r) (TermEncoding.environment env)
      (continuation k)) = .dispatched label (outcome (evaluateInstruction ⟨cs, 0⟩ r env k)) := by
  show ∃ label, firstMatch answer [execFound, execMissing] _ = _
  have fetched := answer_fetch cs r
  cases found : cs[r]? with
  | none =>
      rw [found] at fetched
      have missing : evaluateInstruction ⟨cs, 0⟩ r env k = .error (.missingCode r) := by
        simp [evaluateInstruction, Program.instruction?, found]; rfl
      rw [missing]
      exact ⟨_, by
        pass_with (run_misfit (V := terms) answer fetched rfl)
        fire_with (Eq.trans (run_fit (V := terms) answer fetched rfl) (run_nil (V := terms) answer _))⟩
  | some held =>
      rw [found] at fetched
      have present : evaluateInstruction ⟨cs, 0⟩ r env k = execute ⟨cs, 0⟩ r held env k := by
        simp [evaluateInstruction, Program.instruction?, found]
      rw [present]
      exact ⟨_, by
        fire_with (Eq.trans (run_fit (V := terms) answer fetched rfl)
          (run_one (answer_execute cs r held env k) rfl))⟩

theorem execute_dispatches (cs : Array Instruction) (r : Code) (held : Instruction) (env : Environment)
    (k : Continuation) : ∃ label,
    firstMatch answer executeGroup.arms (executeQ (codeArena cs) (TermEncoding.code r) (instruction held)
      (TermEncoding.environment env) (continuation k)) = .dispatched label
          (outcome (execute ⟨cs, 0⟩ r held env k)) := by
  show ∃ label, firstMatch answer [executeLiteral, executeVariable, executeLambda, executeApply, executeLet,
    executeLetRec, executeSequence, executeBuild "ExecuteValues" "ErIValues" (node "ErBuildValues"),
    executeBuild "ExecuteTuple" "ErITuple" (node "ErBuildTuple"), executeCons, executeCase,
    executeOperator "ExecutePrimitive" "ErIPrimitive" "ErBuildPrimitive",
    executeOperator "ExecuteActor" "ErIActor" "ErBuildActor", executeMatchFail] _ = _
  cases held with
  | «variable» index => exact ⟨_, by fire_with (run_one (answer_executeVariable cs r index env k) rfl)⟩
  | letRecursive definitions body =>
      exact ⟨_, by
        fire_with (Eq.trans (run_hole (answer_recBindings r definitions 0 env) rfl)
          (run_one (answer_extend env (recBindingsFrom r definitions 0 env)) rfl))⟩
  | values fields => exact ⟨_, by fire_with (run_one (answer_start cs .values fields env k) rfl)⟩
  | tuple fields => exact ⟨_, by fire_with (run_one (answer_start cs .tuple fields env k) rfl)⟩
  | cons first second => exact ⟨_, by fire_with (run_one (answer_start cs .cons [first, second] env k) rfl)⟩
  | primitive operator arguments =>
      exact ⟨_, by fire_with (run_one (answer_start cs (.primitive operator) arguments env k) rfl)⟩
  | actor operation arguments =>
      exact ⟨_, by fire_with (run_one (answer_start cs (.actor operation) arguments env k) rfl)⟩
  | _ => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩

theorem executeVariable_dispatches (cs : Array Instruction) (r : Code) (index : Nat) (env : Environment)
    (k : Continuation) : ∃ label,
    firstMatch answer executeVariableGroup.arms (executeVariableQ (codeArena cs) (TermEncoding.code r) (count index)
      (TermEncoding.environment env) (continuation k)) =
      .dispatched label (outcome (execute ⟨cs, 0⟩ r (.variable index) env k)) := by
  show ∃ label, firstMatch answer [variableFound, variableUnbound] _ = _
  have looked := answer_lookup env index
  cases found : env[index]? with
  | none =>
      rw [found] at looked
      exact ⟨_, by
        pass_with (run_misfit (V := terms) answer looked rfl)
        fire_open (Eq.trans (run_fit (V := terms) answer looked rfl) (run_nil (V := terms) answer _))
        simp only [execute, found]; rfl⟩
  | some v =>
      rw [found] at looked
      exact ⟨_, by
        fire_open (Eq.trans (run_fit (V := terms) answer looked rfl) (run_nil (V := terms) answer _))
        simp only [execute, found]; rfl⟩

theorem start_dispatches (cs : Array Instruction) (kind : Build) (args : List Code) (env : Environment)
    (k : Continuation) : ∃ label,
    firstMatch answer startGroup.arms (startQ (codeArena cs) (build kind) (codes args) (TermEncoding.environment env)
      (continuation k)) = .dispatched label (outcome (startArguments ⟨cs, 0⟩ kind args env k)) := by
  show ∃ label, firstMatch answer [startNone, startSome] _ = _
  cases args with
  | nil => exact ⟨_, by fire_with (run_one (answer_finish cs kind [] k) rfl)⟩
  | cons first rest => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩

theorem finish_dispatches (cs : Array Instruction) (kind : Build) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer finishGroup.arms (finishQ (codeArena cs) (build kind) (TermEncoding.values vs) (continuation k)) =
      .dispatched label (outcome (finishBuild ⟨cs, 0⟩ kind vs k)) := by
  show ∃ label, firstMatch answer [finishValues, finishTuple, finishCons, finishApply, finishPrimitive, finishActor]
    _ = _
  cases kind with
  | values => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
  | tuple => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
  | cons => exact ⟨_, by fire_with (run_one (answer_finishCons cs vs k) rfl)⟩
  | apply f => exact ⟨_, by fire_with (run_one (answer_applyClosure cs f vs k) rfl)⟩
  | primitive op => exact ⟨_, by fire_with (run_one (answer_finishPrimitive cs op vs k) rfl)⟩
  | actor op => exact ⟨_, by fire_with (run_one (answer_actor op vs k) rfl)⟩

theorem finishCons_dispatches (cs : Array Instruction) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer finishConsGroup.arms (finishConsQ (codeArena cs) (TermEncoding.values vs) (continuation k)) =
      .dispatched label (outcome (finishBuild ⟨cs, 0⟩ .cons vs k)) := by
  show ∃ label, firstMatch answer [finishConsPair, finishConsArity] _ = _
  rcases vs with _ | ⟨h, _ | ⟨t, _ | ⟨u, rest⟩⟩⟩
  · exact ⟨_, by fire_with (Eq.trans (run_hole (answer_length []) rfl) (run_nil (V := terms) answer _))⟩
  · exact ⟨_, by fire_with (Eq.trans (run_hole (answer_length [h]) rfl) (run_nil (V := terms) answer _))⟩
  · exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
  · exact ⟨_, by
      fire_with (Eq.trans (run_hole (answer_length (h :: t :: u :: rest)) rfl) (run_nil (V := terms) answer _))⟩

theorem finishPrimitive_dispatches (cs : Array Instruction) (op : Primitive) (vs : List Value) (k : Continuation) :
    ∃ label, firstMatch answer finishPrimitiveGroup.arms (finishPrimitiveQ (codeArena cs) (primitive op)
      (TermEncoding.values vs) (continuation k)) = .dispatched label
          (outcome (finishBuild ⟨cs, 0⟩ (.primitive op) vs k)) := by
  show ∃ label, firstMatch answer [finishPrimitiveValue, finishPrimitiveFault, finishPrimitiveProfile] _ = _
  have applied := answer_apply op vs
  rcases evaluated : op.eval vs with e | (f | v)
  · obtain ⟨l, r, rfl⟩ := eval_error evaluated
    rw [evaluated] at applied
    exact ⟨_, by
      pass_with (run_misfit (V := terms) answer applied rfl)
      pass_with (run_misfit (V := terms) answer applied rfl)
      fire_open (Eq.trans (run_fit (V := terms) answer applied rfl) (run_nil (V := terms) answer _))
      simp only [finishBuild, evaluated]; rfl⟩
  · rw [evaluated] at applied
    exact ⟨_, by
      pass_with (run_misfit (V := terms) answer applied rfl)
      fire_open (Eq.trans (run_fit (V := terms) answer applied rfl) (run_one (answer_unwind f k) rfl))
      simp only [finishBuild, evaluated]; rfl⟩
  · rw [evaluated] at applied
    exact ⟨_, by
      fire_open (Eq.trans (run_fit (V := terms) answer applied rfl) (run_nil (V := terms) answer _))
      simp only [finishBuild, evaluated]; rfl⟩

theorem countEq_yes {i j : Nat} (same : i = j) : answer (countEqQ (count i) (count j)) = some (decision true) := by
  rw [answer_countEq, decide_eq_true same]

theorem countEq_no {i j : Nat} (differ : i ≠ j) : answer (countEqQ (count i) (count j)) = some (decision false) := by
  rw [answer_countEq, decide_eq_false differ]

theorem applyClosure_dispatches (cs : Array Instruction) (f : Value) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer applyClosureGroup.arms (applyClosureQ (codeArena cs) (value f) (TermEncoding.values vs)
      (continuation k)) = .dispatched label (outcome (Erlang.applyClosure ⟨cs, 0⟩ f vs k)) := by
  show ∃ label, firstMatch answer [applyToLambda, applyToRecursive, applyBadFunAtom, applyBadFunInteger, applyBadFunPid,
    applyBadFunNil, applyBadFunCons, applyBadFunTuple] _ = _
  cases f with
  | closure arity reference captured =>
      cases reference with
      | lambda c => exact ⟨_, by fire_with (run_one (answer_applyLambda cs arity c captured vs k) rfl)⟩
      | recursive group slotIndex =>
          exact ⟨_, by fire_with (run_one (answer_applyRecursive cs arity group slotIndex captured vs k) rfl)⟩
  | literal datum =>
      cases datum with
      | atom name => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.literal (.atom name))) k) rfl)⟩
      | integer i => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.literal (.integer i))) k) rfl)⟩
      | nil => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.literal .nil)) k) rfl)⟩
  | pid identity => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.pid identity)) k) rfl)⟩
  | tuple fields => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.tuple fields)) k) rfl)⟩
  | cons head tail => exact ⟨_, by fire_with (run_one (answer_unwind (.badfun (.cons head tail)) k) rfl)⟩

theorem applyLambda_dispatches (cs : Array Instruction) (arity : Nat) (c : Code) (captured : Environment)
    (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer applyLambdaGroup.arms (applyLambdaQ (codeArena cs) (count arity) (TermEncoding.code c)
      (TermEncoding.environment captured) (TermEncoding.values vs) (continuation k)) =
      .dispatched label (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.lambda c) captured) vs k)) := by
  show ∃ label, firstMatch answer [applyLambda, applyLambdaArity, applyLambdaMissing, applyLambdaBadArity] _ = _
  by_cases matched : arity = vs.length
  · have yes := countEq_yes matched
    have fetched := answer_fetch cs c
    cases found : cs[c]? with
    | some held =>
        rw [found] at fetched
        cases held with
        | lambda expected body =>
            by_cases same : expected = arity
            · exact ⟨_, by
                fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                  (Eq.trans (run_fit (V := terms) answer fetched rfl) (Eq.trans (run_yes (countEq_yes same) rfl)
                    (run_one (answer_extend captured vs) rfl)))))
                refine congrArg (Resolution.dispatched _) ?_
                simp [Erlang.applyClosure, matched, Program.instruction?, found, same]; rfl⟩
            · have same' : ¬ expected = vs.length := matched ▸ same
              exact ⟨_, by
                pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                  (Eq.trans (run_fit (V := terms) answer fetched rfl) (run_no (countEq_no same) rfl))))
                fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                  (Eq.trans (run_fit (V := terms) answer fetched rfl) (Eq.trans
                    (run_fit (V := terms) answer (countEq_no same) rfl) (run_nil (V := terms) answer _)))))
                refine congrArg (Resolution.dispatched _) ?_
                simp [Erlang.applyClosure, matched, Program.instruction?, found, same']; rfl⟩
        | _ =>
            exact ⟨_, by
              pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                (run_misfit (V := terms) answer fetched rfl)))
              pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                (run_misfit (V := terms) answer fetched rfl)))
              fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                (run_nil (V := terms) answer _)))
              refine congrArg (Resolution.dispatched _) ?_
              simp [Erlang.applyClosure, matched, Program.instruction?, found]; rfl⟩
    | none =>
        rw [found] at fetched
        exact ⟨_, by
          pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
            (run_misfit (V := terms) answer fetched rfl)))
          pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
            (run_misfit (V := terms) answer fetched rfl)))
          fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
            (run_nil (V := terms) answer _)))
          refine congrArg (Resolution.dispatched _) ?_
          simp [Erlang.applyClosure, matched, Program.instruction?, found]; rfl⟩
  · have no := countEq_no matched
    have result : outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.lambda c) captured) vs k) =
        state (raiseFault (.badarity (.closure arity (.lambda c) captured) vs) k) := by
      simp [Erlang.applyClosure, matched]; rfl
    rw [result]
    exact ⟨_, by
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no no rfl))
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no no rfl))
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no no rfl))
      fire_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_fit (V := terms) answer no rfl)
        (run_one (answer_unwind (.badarity (.closure arity (.lambda c) captured) vs) k) rfl)))⟩

theorem applyRecursive_dispatches (cs : Array Instruction) (arity : Nat) (group : Code) (slotIndex : Nat)
    (captured : Environment) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer applyRecursiveGroup.arms (applyRecursiveQ (codeArena cs) (count arity) (TermEncoding.code group)
      (count slotIndex) (TermEncoding.environment captured) (TermEncoding.values vs) (continuation k)) =
      .dispatched label
        (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.recursive group slotIndex) captured) vs k)) := by
  show ∃ label, firstMatch answer [applyRecursive, applyRecursiveInvalid, applyRecursiveBadArity] _ = _
  by_cases matched : arity = vs.length
  · have yes := countEq_yes matched
    have fetched := answer_fetch cs group
    cases found : cs[group]? with
    | some held =>
        rw [found] at fetched
        cases held with
        | letRecursive definitions body =>
            have nth := answer_nth definitions slotIndex
            cases definition : definitions[slotIndex]? with
            | some d =>
                rw [definition] at nth
                by_cases same : d.arity = arity
                · exact ⟨_, by
                    fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                      (Eq.trans (run_fit (V := terms) answer fetched rfl)
                        (Eq.trans (run_fit (V := terms) answer nth rfl) (Eq.trans (run_yes (countEq_yes same) rfl)
                          (Eq.trans (run_hole (answer_recBindings group definitions 0 captured) rfl)
                            (Eq.trans (run_hole (answer_extend captured
                              (recBindingsFrom group definitions 0 captured)) rfl)
                              (run_one (answer_extend (extend captured
                                (recBindingsFrom group definitions 0 captured)) vs) rfl))))))))
                    refine congrArg (Resolution.dispatched _) ?_
                    simp [Erlang.applyClosure, matched, Program.instruction?, found, definition, same]; rfl⟩
                · have same' : ¬ d.arity = vs.length := matched ▸ same
                  exact ⟨_, by
                    pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                      (Eq.trans (run_fit (V := terms) answer fetched rfl)
                        (Eq.trans (run_fit (V := terms) answer nth rfl) (run_no (countEq_no same) rfl)))))
                    fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                      (run_nil (V := terms) answer _)))
                    refine congrArg (Resolution.dispatched _) ?_
                    simp [Erlang.applyClosure, matched, Program.instruction?, found, definition, same']
                    rfl⟩
            | none =>
                rw [definition] at nth
                exact ⟨_, by
                  pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                    (Eq.trans (run_fit (V := terms) answer fetched rfl) (run_misfit (V := terms) answer nth rfl))))
                  fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                    (run_nil (V := terms) answer _)))
                  refine congrArg (Resolution.dispatched _) ?_
                  simp [Erlang.applyClosure, matched, Program.instruction?, found, definition]
                  rfl⟩
        | _ =>
            exact ⟨_, by
              pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                (run_misfit (V := terms) answer fetched rfl)))
              fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
                (run_nil (V := terms) answer _)))
              refine congrArg (Resolution.dispatched _) ?_
              simp [Erlang.applyClosure, matched, Program.instruction?, found]
              rfl⟩
    | none =>
        rw [found] at fetched
        exact ⟨_, by
          pass_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
            (run_misfit (V := terms) answer fetched rfl)))
          fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes yes rfl)
            (run_nil (V := terms) answer _)))
          refine congrArg (Resolution.dispatched _) ?_
          simp [Erlang.applyClosure, matched, Program.instruction?, found]
          rfl⟩
  · have no := countEq_no matched
    have result : outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.recursive group slotIndex) captured) vs k) =
        state (raiseFault (.badarity (.closure arity (.recursive group slotIndex) captured) vs) k) := by
      simp [Erlang.applyClosure, matched]; rfl
    rw [result]
    exact ⟨_, by
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no no rfl))
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no no rfl))
      fire_with (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_fit (V := terms) answer no rfl)
        (run_one (answer_unwind (.badarity (.closure arity (.recursive group slotIndex) captured) vs) k) rfl)))⟩

theorem guardActive_yes {k : Continuation} (active : guardActive k = true) :
    answer (guardActiveQ (continuation k)) = some (decision true) := by
  rw [answer_guardActive, active]

theorem guardActive_no {k : Continuation} (inactive : guardActive k = false) :
    answer (guardActiveQ (continuation k)) = some (decision false) := by
  rw [answer_guardActive, inactive]

set_option maxRecDepth 100000 in
theorem actor_dispatches (op : ActorOperation) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer actorGroup.arms (actorQ (actorOperation op) (TermEncoding.values vs) (continuation k)) =
      .dispatched label (outcome (actorRequest op vs k)) := by
  show ∃ label, firstMatch answer [actorSelf, actorSelfBadarg, actorEffectful, actorSpawn, actorSend,
    actorPlain "ActorPeek" "ErPeekMessage" "ErRPeek", actorPlain "ActorNext" "ErNextMessage" "ErRNext",
    actorPlain "ActorRemove" "ErRemoveMessage" "ErRRemove", actorPlain "ActorWait" "ErWaitInfinity" "ErRWait",
    actorBadarg] _ = _
  cases op
  case self =>
    have same : (ActorOperation.self != ActorOperation.self) = false := rfl
    cases vs with
    | nil =>
        exact ⟨_, by
          fire_open (run_nil (V := terms) answer _)
          refine congrArg (Resolution.dispatched _) ?_
          simp [actorRequest, same]; rfl⟩
    | cons x rest =>
        exact ⟨_, by
          fire_open (run_one (answer_unwind .badarg k) rfl)
          refine congrArg (Resolution.dispatched _) ?_
          simp [actorRequest, same]; rfl⟩
  all_goals
    cases active : guardActive k
    case true =>
      exact ⟨_, by
        fire_open (Eq.trans (run_fit (V := terms) answer (guardActive_yes active) rfl) (run_nil (V := terms) answer _))
        refine congrArg (Resolution.dispatched _) ?_
        simp [actorRequest, active]; rfl⟩
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    all_goals (try rcases x with ((a | i | _) | p | xs | ⟨h, t⟩ | ⟨n, f, e⟩))
    all_goals (try cases n)
    all_goals
      first
        | exact ⟨_, by
            pass_with (run_no (guardActive_no active) rfl)
            fire_open (run_nil (V := terms) answer _)
            refine congrArg (Resolution.dispatched _) ?_
            simp [actorRequest, active]; rfl⟩
        | exact ⟨_, by
            pass_with (run_no (guardActive_no active) rfl)
            fire_open (run_one (answer_unwind .badarg k) rfl)
            refine congrArg (Resolution.dispatched _) ?_
            simp [actorRequest, active]; rfl⟩

theorem oneValue_one (v : Value) : answer (oneValueQ (TermEncoding.values [v])) = some (node "ErOne" [value v]) :=
  answer_oneValue [v]

theorem return_dispatches (cs : Array Instruction) (vs : List Value) (k : Continuation) : ∃ label,
    firstMatch answer returnGroup.arms (returnQ (codeArena cs) (TermEncoding.values vs) (continuation k)) =
      .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs k)) := by
  show ∃ label, firstMatch answer [returnDone, returnToApply, returnToLet, returnSequence, returnToGather, returnCase,
    returnToGuard, returnToGuardRequired, returnToMatchFail] _ = _
  cases k with
  | nil => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
  | cons frame rest =>
      cases frame with
      | applyFunction arguments env =>
          exact ⟨_, by fire_with (run_one (answer_returnApply cs vs arguments env rest) rfl)⟩
      | letValues arity body env => exact ⟨_, by fire_with (run_one (answer_returnLet cs vs arity body env rest) rfl)⟩
      | sequence second env => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
      | gather kind remaining env collected =>
          exact ⟨_, by fire_with (run_one (answer_returnGather cs vs kind remaining env collected rest) rfl)⟩
      | caseArgument alternatives env => exact ⟨_, by fire_with (run_nil (V := terms) answer _)⟩
      | guardResult arguments remaining body boundEnv outer =>
          exact ⟨_, by
            fire_with (run_one (answer_returnGuard cs vs arguments remaining body boundEnv outer rest) rfl)⟩
      | guardRequired required arguments remaining outer =>
          exact ⟨_, by
            fire_with (run_one (answer_returnGuardRequired cs vs required arguments remaining outer rest) rfl)⟩
      | matchFail => exact ⟨_, by fire_with (run_one (answer_returnMatchFail cs vs rest) rfl)⟩

theorem returnApply_dispatches (cs : Array Instruction) (vs : List Value) (arguments : List Code) (env : Environment)
    (rest : Continuation) : ∃ label,
    firstMatch answer returnApplyGroup.arms (returnApplyQ (codeArena cs) (TermEncoding.values vs) (codes arguments)
      (TermEncoding.environment env) (continuation rest)) =
      .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs (.applyFunction arguments env :: rest))) := by
  show ∃ label, firstMatch answer [returnApply, returnNotOne "ReturnApplyArity" "ErReturnApply" 3] _ = _
  rcases vs with _ | ⟨v, _ | ⟨w, more⟩⟩
  · exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue []) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue []) rfl) (run_nil (V := terms) answer _))⟩
  · exact ⟨_, by
      fire_open (Eq.trans (run_fit (V := terms) answer (oneValue_one v) rfl)
        (run_one (answer_start cs (.apply v) arguments env rest) rfl))
      rfl⟩
  · exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
        (run_nil (V := terms) answer _))⟩

theorem returnLet_dispatches (cs : Array Instruction) (vs : List Value) (arity : Nat) (body : Code)
    (env : Environment) (rest : Continuation) : ∃ label,
    firstMatch answer returnLetGroup.arms (returnLetQ (codeArena cs) (TermEncoding.values vs) (count arity)
      (TermEncoding.code body) (TermEncoding.environment env) (continuation rest)) =
      .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs (.letValues arity body env :: rest))) := by
  show ∃ label, firstMatch answer [returnLet, returnLetArity] _ = _
  by_cases same : vs.length = arity
  · exact ⟨_, by
      fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans (run_yes (countEq_yes same) rfl)
        (run_one (answer_extend env vs) rfl)))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, same]; rfl⟩
  · exact ⟨_, by
      pass_with (Eq.trans (run_hole (answer_length vs) rfl) (run_no (countEq_no same) rfl))
      fire_open (Eq.trans (run_hole (answer_length vs) rfl) (Eq.trans
        (run_fit (V := terms) answer (countEq_no same) rfl) (run_nil (V := terms) answer _)))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, same]; rfl⟩

theorem returnGather_dispatches (cs : Array Instruction) (vs : List Value) (kind : Build) (remaining : List Code)
    (env : Environment) (collected : List Value) (rest : Continuation) : ∃ label,
    firstMatch answer returnGatherGroup.arms (returnGatherQ (codeArena cs) (TermEncoding.values vs) (build kind)
      (codes remaining) (TermEncoding.environment env) (TermEncoding.values collected) (continuation rest)) =
      .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs (.gather kind remaining env collected :: rest))) := by
  show ∃ label, firstMatch answer [returnGatherLast, returnGatherMore,
    returnNotOne "ReturnGatherArity" "ErReturnGather" 5] _ = _
  rcases vs with _ | ⟨v, _ | ⟨w, more⟩⟩
  · cases remaining <;> exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue []) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue []) rfl) (run_nil (V := terms) answer _))⟩
  · cases remaining with
    | nil =>
        have reversed : answer (reverseOntoQ (TermEncoding.values (v :: collected)) (TermEncoding.values [])) =
            some (TermEncoding.values (v :: collected).reverse) := by
          rw [answer_reverseOnto, List.append_nil]
        exact ⟨_, by
          fire_open (Eq.trans (run_fit (V := terms) answer (oneValue_one v) rfl) (Eq.trans
            (run_hole reversed rfl) (run_one (answer_finish cs kind (v :: collected).reverse rest) rfl)))
          rfl⟩
    | cons next more => exact ⟨_, by fire_with (Eq.trans (run_fit (V := terms) answer (oneValue_one v) rfl)
        (run_nil (V := terms) answer _))⟩
  · cases remaining <;> exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
        (run_nil (V := terms) answer _))⟩

theorem returnGuard_dispatches (cs : Array Instruction) (vs arguments : List Value) (remaining : List Clause)
    (body : Code) (boundEnv outer : Environment) (rest : Continuation) : ∃ label,
    firstMatch answer returnGuardGroup.arms (returnGuardQ (codeArena cs) (TermEncoding.values vs)
      (TermEncoding.values arguments) (clauses remaining) (TermEncoding.code body) (TermEncoding.environment boundEnv)
      (TermEncoding.environment outer) (continuation rest)) =
      .dispatched label
        (outcome (returnValues ⟨cs, 0⟩ vs (.guardResult arguments remaining body boundEnv outer :: rest))) := by
  show ∃ label, firstMatch answer [returnGuard, returnGuardFailed] _ = _
  have accepts := answer_acceptsGuard vs
  cases accepted : acceptsGuard vs
  · rw [accepted] at accepts
    exact ⟨_, by
      pass_with (run_no accepts rfl)
      fire_open (Eq.trans (run_fit (V := terms) answer accepts rfl) (run_nil (V := terms) answer _))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, accepted]; rfl⟩
  · rw [accepted] at accepts
    exact ⟨_, by
      fire_open (Eq.trans (run_yes accepts rfl) (run_nil (V := terms) answer _))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, accepted]; rfl⟩

theorem returnGuardRequired_dispatches (cs : Array Instruction) (vs : List Value) (required : InternalError)
    (arguments : List Value) (remaining : List Clause) (outer : Environment) (rest : Continuation) : ∃ label,
    firstMatch answer returnGuardRequiredGroup.arms (returnGuardRequiredQ (codeArena cs) (TermEncoding.values vs)
      (diagnostic required) (TermEncoding.values arguments) (clauses remaining) (TermEncoding.environment outer)
      (continuation rest)) =
      .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs
          (.guardRequired required arguments remaining outer :: rest))) := by
  show ∃ label, firstMatch answer [returnGuardRequired, returnGuardRequiredFailed] _ = _
  have accepts := answer_acceptsGuard vs
  cases accepted : acceptsGuard vs
  · rw [accepted] at accepts
    exact ⟨_, by
      pass_with (run_no accepts rfl)
      fire_open (Eq.trans (run_fit (V := terms) answer accepts rfl) (run_nil (V := terms) answer _))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, accepted]; rfl⟩
  · rw [accepted] at accepts
    exact ⟨_, by
      fire_open (Eq.trans (run_yes accepts rfl) (run_nil (V := terms) answer _))
      refine congrArg (Resolution.dispatched _) ?_
      simp [returnValues, accepted]; rfl⟩

theorem returnMatchFail_dispatches (cs : Array Instruction) (vs : List Value) (rest : Continuation) : ∃ label,
    firstMatch answer returnMatchFailGroup.arms (returnMatchFailQ (codeArena cs) (TermEncoding.values vs)
      (continuation rest)) = .dispatched label (outcome (returnValues ⟨cs, 0⟩ vs (.matchFail :: rest))) := by
  show ∃ label, firstMatch answer [returnMatchFail, returnNotOne "ReturnMatchFailArity" "ErReturnMatchFail" 1] _ = _
  rcases vs with _ | ⟨v, _ | ⟨w, more⟩⟩
  · exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue []) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue []) rfl) (run_nil (V := terms) answer _))⟩
  · exact ⟨_, by
      fire_open (Eq.trans (run_fit (V := terms) answer (oneValue_one v) rfl)
        (run_one (answer_unwind (.matchFail v) rest) rfl))
      rfl⟩
  · exact ⟨_, by
      pass_with (run_misfit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
      fire_with (Eq.trans (run_fit (V := terms) answer (answer_oneValue (v :: w :: more)) rfl)
        (run_nil (V := terms) answer _))⟩

/-- **A step dispatches as the machine** where the machine steps. -/
theorem run_dispatches (cs : Array Instruction) (current : MachineState) (a : Pattern)
    (answered : denote (.run cs current) = some a) : ∃ label,
    firstMatch answer runGroup.arms (runQ (codeArena cs) (state current)) = .dispatched label a := by
  show ∃ label, firstMatch answer [runEvaluate, runReturned, runChoose] _ = _
  cases current with
  | evaluate r env k =>
      have : a = outcome (evaluateInstruction ⟨cs, 0⟩ r env k) := by
        simp only [denote, MachineState.step?] at answered
        cases h : evaluateInstruction ⟨cs, 0⟩ r env k <;> simp_all [bind, Except.bind, pure, Except.pure] <;>
          (subst answered; rfl)
      subst this
      exact ⟨_, by fire_with (run_one (answer_exec cs r env k) rfl)⟩
  | returned vs k =>
      have : a = outcome (returnValues ⟨cs, 0⟩ vs k) := by
        simp only [denote, MachineState.step?] at answered
        cases h : returnValues ⟨cs, 0⟩ vs k <;> simp_all [bind, Except.bind, pure, Except.pure] <;>
          (subst answered; rfl)
      subst this
      exact ⟨_, by fire_with (run_one (answer_return cs vs k) rfl)⟩
  | choose arguments alternatives env k =>
      have : a = outcome (chooseClause arguments alternatives env k) := by
        simp only [denote, MachineState.step?] at answered
        cases h : chooseClause arguments alternatives env k <;> simp_all [bind, Except.bind, pure, Except.pure] <;>
          (subst answered; rfl)
      subst this
      exact ⟨_, by fire_with (run_one (answer_chooseClause arguments alternatives env k) rfl)⟩
  | request operation k => simp [denote, MachineState.step?] at answered
  | halted result => simp [denote, MachineState.step?] at answered

/-! ## The step groups are sound -/

theorem fetch_conforms {x y a : Pattern} (h : answer (fetchQ x y) = some a) : Conforms values .slot a := by
  conforms_by h
theorem exec_conforms {w x y z a : Pattern} (h : answer (execQ w x y z) = some a) : Conforms values .state a := by
  conforms_by h
theorem execute_conforms {v w x y z a : Pattern} (h : answer (executeQ v w x y z) = some a) :
    Conforms values .state a := by conforms_by h
theorem start_conforms {v w x y z a : Pattern} (h : answer (startQ v w x y z) = some a) :
    Conforms values .state a := by conforms_by h
theorem finish_conforms {w x y z a : Pattern} (h : answer (finishQ w x y z) = some a) : Conforms values .state a := by
  conforms_by h
theorem applyClosure_conforms {w x y z a : Pattern} (h : answer (applyClosureQ w x y z) = some a) :
    Conforms values .state a := by conforms_by h
theorem actor_conforms {x y z a : Pattern} (h : answer (actorQ x y z) = some a) : Conforms values .state a := by
  conforms_by h
theorem return_conforms {x y z a : Pattern} (h : answer (returnQ x y z) = some a) : Conforms values .state a := by
  conforms_by h
theorem oneValue_conforms {x a : Pattern} (h : answer (oneValueQ x) = some a) : Conforms values .single a := by
  conforms_by h
theorem acceptsGuard_conforms {x a : Pattern} (h : answer (acceptsGuardQ x) = some a) : Conforms values
    .decision a := by
  conforms_by h
theorem applyPrimitive_conforms {x y a : Pattern} (h : answer (node "ErApplyPrimitive" [x, y]) = some a) :
    Conforms values .primitiveJ a := by conforms_by h
theorem executeVariable_conforms {p q r s t a : Pattern} (h : answer (executeVariableQ p q r s t) = some a) :
    Conforms values .state a := by conforms_by h
theorem finishCons_conforms {p q r a : Pattern} (h : answer (finishConsQ p q r) = some a) :
    Conforms values .state a := by conforms_by h
theorem finishPrimitive_conforms {p q r s a : Pattern} (h : answer (finishPrimitiveQ p q r s) = some a) :
    Conforms values .state a := by conforms_by h
theorem applyLambda_conforms {p q r s t u a : Pattern} (h : answer (applyLambdaQ p q r s t u) = some a) :
    Conforms values .state a := by conforms_by h
theorem applyRecursive_conforms {p q r s t u v a : Pattern} (h : answer (applyRecursiveQ p q r s t u v) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnApply_conforms {p q r s t a : Pattern} (h : answer (returnApplyQ p q r s t) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnLet_conforms {p q r s t u a : Pattern} (h : answer (returnLetQ p q r s t u) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnGather_conforms {p q r s t u v a : Pattern} (h : answer (returnGatherQ p q r s t u v) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnGuard_conforms {p q r s t u v w a : Pattern} (h : answer (returnGuardQ p q r s t u v w) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnGuardRequired_conforms {p q r s t u v a : Pattern}
    (h : answer (returnGuardRequiredQ p q r s t u v) = some a) :
    Conforms values .state a := by conforms_by h
theorem returnMatchFail_conforms {p q r a : Pattern} (h : answer (returnMatchFailQ p q r) = some a) :
    Conforms values .state a := by conforms_by h

/-- Every premise of the step groups asks a question whose answers conform. -/
macro "step_premise" : tactic =>
  `(tactic| first
    | exact ⟨by sorted, fun xs a answered => fetch_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => exec_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => execute_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => start_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => finish_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => applyClosure_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => actor_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => return_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => oneValue_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => acceptsGuard_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => applyPrimitive_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => executeVariable_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => finishCons_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => finishPrimitive_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => applyLambda_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => applyRecursive_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnApply_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnLet_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnGather_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnGuard_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnGuardRequired_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => returnMatchFail_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => answer_lookup_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => recBindings_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => extend_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => length_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => countEq_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => nth_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => reverseOnto_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => unwind_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => guardActive_conforms answered⟩
    | exact ⟨by sorted, fun xs a answered => chooseClause_conforms answered⟩)

/-- The arms and premises of the step groups, unfolded. -/
macro "step_arms" : tactic =>
  `(tactic| simp only [execGroup, executeGroup, executeVariableGroup, startGroup, finishGroup, finishConsGroup,
      finishPrimitiveGroup, applyClosureGroup, applyLambdaGroup, applyRecursiveGroup, actorGroup, returnGroup,
      returnApplyGroup, returnLetGroup, returnGatherGroup, returnGuardGroup, returnGuardRequiredGroup,
      returnMatchFailGroup, runGroup,
    execFound, execMissing, executeLiteral, executeVariable,
    variableFound, variableUnbound, executeLambda, executeApply, executeLet, executeLetRec,
        executeSequence, executeBuild,
    executeCons, executeCase, executeOperator, executeMatchFail, startNone, startSome, finishValues, finishTuple,
    finishCons, finishConsPair, finishConsArity, finishApply, finishPrimitive, finishPrimitiveValue,
        finishPrimitiveFault,
    finishPrimitiveProfile, finishActor, applyToLambda, applyToRecursive, applyBadFunAtom, applyBadFunInteger,
    applyBadFunPid, applyBadFunNil, applyBadFunCons, applyBadFunTuple, applyLambda, applyLambdaArity,
        applyLambdaMissing,
    applyLambdaBadArity, applyRecursive, applyRecursiveInvalid, applyRecursiveBadArity, arityPremises, actorSelf,
    actorSelfBadarg, actorEffectful, actorSpawn, actorSend, actorPlain, actorBadarg, raiseBadarg, returnDone,
    returnToApply, returnToLet, returnToGather, returnToGuard, returnToGuardRequired, returnToMatchFail, returnApply,
    returnNotOne, returnLet, returnLetArity, returnSequence, returnGatherLast, returnGatherMore,
        returnCase, returnGuard,
    returnGuardFailed, returnGuardRequired, returnGuardRequiredFailed, returnMatchFail, oneOf, runEvaluate, runReturned,
    runChoose, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at *)

set_option hygiene false in
/-- A group of the step groups is sound. -/
macro "step_group_sound" : tactic =>
  `(tactic| (intro arm armMember
             step_arms
             rcases armMember with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl <;>
             refine ⟨.inr ⟨_, rfl, by sorted⟩, fun p premise => ?_⟩ <;>
             step_arms <;>
             rcases premise with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
             step_premise))

set_option maxRecDepth 100000 in
theorem exec_sound : ∀ arm ∈ execGroup.arms, arm.Sound machineValues answer "ErExec" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem execute_sound : ∀ arm ∈ executeGroup.arms, arm.Sound machineValues answer "ErExecute" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem executeVariable_sound : ∀ arm ∈ executeVariableGroup.arms,
    arm.Sound machineValues answer "ErExecuteVariable" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem start_sound : ∀ arm ∈ startGroup.arms, arm.Sound machineValues answer "ErStart" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem finish_sound : ∀ arm ∈ finishGroup.arms, arm.Sound machineValues answer "ErFinish" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem finishCons_sound : ∀ arm ∈ finishConsGroup.arms, arm.Sound machineValues answer "ErFinishCons" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem finishPrimitive_sound : ∀ arm ∈ finishPrimitiveGroup.arms,
    arm.Sound machineValues answer "ErFinishPrimitive" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem applyClosure_sound : ∀ arm ∈ applyClosureGroup.arms, arm.Sound machineValues answer "ErApplyClosure" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem applyLambda_sound : ∀ arm ∈ applyLambdaGroup.arms, arm.Sound machineValues answer "ErApplyLambda" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem applyRecursive_sound : ∀ arm ∈ applyRecursiveGroup.arms, arm.Sound machineValues answer "ErApplyRecursive" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem actor_sound : ∀ arm ∈ actorGroup.arms, arm.Sound machineValues answer "ErActor" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem return_sound : ∀ arm ∈ returnGroup.arms, arm.Sound machineValues answer "ErReturn" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnApply_sound : ∀ arm ∈ returnApplyGroup.arms, arm.Sound machineValues answer "ErReturnApply" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnLet_sound : ∀ arm ∈ returnLetGroup.arms, arm.Sound machineValues answer "ErReturnLet" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnGather_sound : ∀ arm ∈ returnGatherGroup.arms, arm.Sound machineValues answer "ErReturnGather" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnGuard_sound : ∀ arm ∈ returnGuardGroup.arms, arm.Sound machineValues answer "ErReturnGuard" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnGuardRequired_sound : ∀ arm ∈ returnGuardRequiredGroup.arms,
    arm.Sound machineValues answer "ErReturnGuardRequired" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem returnMatchFail_sound : ∀ arm ∈ returnMatchFailGroup.arms,
    arm.Sound machineValues answer "ErReturnMatchFail" := by
  step_group_sound
set_option maxRecDepth 100000 in
theorem run_sound : ∀ arm ∈ runGroup.arms, arm.Sound machineValues answer "ErRun" := by
  step_group_sound

/-! The first levels are exclusive: their arms' shapes are apart. -/

theorem executeGroup_exclusive : Exclusive executeGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide
theorem startGroup_exclusive : Exclusive startGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide
theorem finishGroup_exclusive : Exclusive finishGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide
theorem applyClosureGroup_exclusive : Exclusive applyClosureGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide
theorem returnGroup_exclusive : Exclusive returnGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide
theorem runGroup_exclusive : Exclusive runGroup.arms := by
  have : Inhabited terms.Term := ⟨(missing : Pattern)⟩
  decide

/-! ## The step groups are complete -/

/-- **A step relation closed under the machine's groups.** The arena's fetch is external: the step relation answers
the fetch of every program's code, slot by slot (`ErFetch`). The code is data, never part of the rules. -/
structure StepClosed (step : Pattern → Pattern → Prop) : Prop extends ClauseClosed step, PrimitiveClosed step where
  length : lengthGroup.Closed machineValues step
  countEq : countEqGroup.Closed machineValues step
  reverseOnto : reverseOntoGroup.Closed machineValues step
  oneValue : oneValueGroup.Closed machineValues step
  acceptsGuard : acceptsGuardGroup.Closed machineValues step
  guardActive : guardActiveGroup.Closed machineValues step
  nth : nthGroup.Closed machineValues step
  recBindings : recBindingsGroup.Closed machineValues step
  exec : execGroup.Closed machineValues step
  execute : executeGroup.ExclusiveClosed machineValues step
  executeVariable : executeVariableGroup.Closed machineValues step
  start : startGroup.ExclusiveClosed machineValues step
  finish : finishGroup.ExclusiveClosed machineValues step
  finishCons : finishConsGroup.Closed machineValues step
  finishPrimitive : finishPrimitiveGroup.Closed machineValues step
  applyClosure : applyClosureGroup.ExclusiveClosed machineValues step
  applyLambda : applyLambdaGroup.Closed machineValues step
  applyRecursive : applyRecursiveGroup.Closed machineValues step
  actor : actorGroup.Closed machineValues step
  returnTo : returnGroup.ExclusiveClosed machineValues step
  returnApply : returnApplyGroup.Closed machineValues step
  returnLet : returnLetGroup.Closed machineValues step
  returnGather : returnGatherGroup.Closed machineValues step
  returnGuard : returnGuardGroup.Closed machineValues step
  returnGuardRequired : returnGuardRequiredGroup.Closed machineValues step
  returnMatchFail : returnMatchFailGroup.Closed machineValues step
  run : runGroup.ExclusiveClosed machineValues step
  fetch : ∀ (cs : Array Instruction) (r : Code), step (fetchQ (codeArena cs) (TermEncoding.code r)) (slot cs[r]?)

section StepComplete

variable {step : Pattern → Pattern → Prop}

set_option hygiene false in
/-- A question family agrees on every term: `question_of`, then the family's equations. -/
macro "agrees_all_by " t:term : tactic =>
  `(tactic| (intro a answered
             question_of answered
             simp only [true_and, List.cons.injEq, and_true] at termOf
             repeat' (first | (obtain ⟨rfl, termOf⟩ := termOf) | (subst termOf))
             simp only [denote, Option.some.injEq] at denoted
             subst denoted
             exact $t))

theorem fetch_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (fetchQ x y) := by
  agrees_all_by closed.fetch _ _
theorem lookup_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (lookupQ x y) := by
  agrees_all_by lookup_complete closed.lookup _ _
theorem recBindings_agrees_all (closed : StepClosed step) (w x y z : Pattern) :
    Agrees step (recBindingsQ w x y z) := by
  agrees_all_by recBindings_complete closed.recBindings _ _ _ _
theorem length_agrees_all (closed : StepClosed step) (x : Pattern) : Agrees step (lengthQ x) := by
  agrees_all_by length_complete closed.length _
theorem countEq_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (countEqQ x y) := by
  agrees_all_by countEq_complete closed.countEq _ _
theorem nth_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (nthQ x y) := by
  agrees_all_by nth_complete closed.nth _ _
theorem guardActive_agrees_all (closed : StepClosed step) (x : Pattern) : Agrees step (guardActiveQ x) := by
  agrees_all_by guardActive_complete closed.guardActive _
theorem oneValue_agrees_all (closed : StepClosed step) (x : Pattern) : Agrees step (oneValueQ x) := by
  agrees_all_by oneValue_complete closed.oneValue closed.length _
theorem acceptsGuard_agrees_all (closed : StepClosed step) (x : Pattern) : Agrees step (acceptsGuardQ x) := by
  agrees_all_by acceptsGuard_complete closed.acceptsGuard (lex_step closed.rules) _
theorem reverseOnto_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (reverseOntoQ x y) := by
  agrees_all_by reverseOnto_complete closed.reverseOnto _ _
theorem unwind_agrees_all (closed : StepClosed step) (x y : Pattern) : Agrees step (unwindQ x y) := by
  agrees_all_by unwind_complete closed.unwind _ _
theorem applyPrimitive_agrees_all (closed : StepClosed step) (x y : Pattern) :
    Agrees step (node "ErApplyPrimitive" [x, y]) := by
  agrees_all_by primitive_complete closed.toPrimitiveClosed _ _
theorem chooseClause_agrees_all (closed : StepClosed step) (w x y z : Pattern) :
    Agrees step (chooseClauseQ w x y z) := by
  agrees_all_by chooseClause_complete closed.toClauseClosed _ _ _ _

set_option hygiene false in
/-- Every question a step premise asks agrees with the step relation, whatever its terms. -/
macro "step_agrees" : tactic =>
  `(tactic| first
    | exact fetch_agrees_all closed _ _
    | exact lookup_agrees_all closed _ _
    | exact recBindings_agrees_all closed _ _ _ _
    | exact extend_agrees_all closed.extend _ _
    | exact length_agrees_all closed _
    | exact countEq_agrees_all closed _ _
    | exact nth_agrees_all closed _ _
    | exact guardActive_agrees_all closed _
    | exact oneValue_agrees_all closed _
    | exact acceptsGuard_agrees_all closed _
    | exact reverseOnto_agrees_all closed _ _
    | exact unwind_agrees_all closed _ _
    | exact applyPrimitive_agrees_all closed _ _
    | exact chooseClause_agrees_all closed _ _ _ _
    | exact actor_agrees_all closed _ _ _
    | exact applyLambda_agrees_all closed _ _ _ _ _ _
    | exact applyRecursive_agrees_all closed _ _ _ _ _ _ _
    | exact applyClosure_agrees_all closed _ _ _ _
    | exact finishCons_agrees_all closed _ _ _
    | exact finishPrimitive_agrees_all closed _ _ _ _
    | exact finish_agrees_all closed _ _ _ _
    | exact start_agrees_all closed _ _ _ _ _
    | exact executeVariable_agrees_all closed _ _ _ _ _
    | exact execute_agrees_all closed _ _ _ _ _
    | exact exec_agrees_all closed _ _ _ _
    | exact returnApply_agrees_all closed _ _ _ _ _
    | exact returnLet_agrees_all closed _ _ _ _ _ _
    | exact returnGather_agrees_all closed _ _ _ _ _ _ _
    | exact returnGuard_agrees_all closed _ _ _ _ _ _ _ _
    | exact returnGuardRequired_agrees_all closed _ _ _ _ _ _ _
    | exact returnMatchFail_agrees_all closed _ _ _
    | exact return_agrees_all closed _ _ _)

set_option hygiene false in
/-- Every arm of a step group asks only questions that agree. -/
macro "step_within" : tactic =>
  `(tactic| (intro arm member σ _
             step_arms
             rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl <;>
             refine AskedWithin.of_forall (fun p premise xs => ?_) _ <;>
             step_arms <;>
             rcases premise with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
             step_agrees))

set_option maxRecDepth 100000 in
theorem actor_complete (closed : StepClosed step) (op : ActorOperation) (vs : List Value) (k : Continuation) :
    step (actorQ (actorOperation op) (TermEncoding.values vs) (continuation k)) (outcome (actorRequest op vs k)) := by
  obtain ⟨label, fired⟩ := actor_dispatches op vs k
  refine Group.derives (g := actorGroup) closed.actor (ts :=
      [actorOperation op, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_actorOperation op) (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil)))
    actor_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem actor_agrees_all (closed : StepClosed step) (t1 t2 t3 : Pattern) :
    Agrees step (actorQ t1 t2 t3) := by
  agrees_all_by actor_complete closed _ _ _

set_option maxRecDepth 100000 in
theorem applyLambda_complete (closed : StepClosed step) (cs : Array Instruction) (arity : Nat) (c : Code)
    (captured : Environment) (vs : List Value) (k : Continuation) :
    step (applyLambdaQ (codeArena cs) (count arity) (TermEncoding.code c) (TermEncoding.environment captured)
        (TermEncoding.values vs) (continuation k)) (outcome
        (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.lambda c) captured) vs k)) := by
  obtain ⟨label, fired⟩ := applyLambda_dispatches cs arity c captured vs k
  refine Group.derives (g := applyLambdaGroup) closed.applyLambda
      (ts := [codeArena cs, count arity, TermEncoding.code c, TermEncoding.environment captured, TermEncoding.values vs,
      continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_count arity)
        (.cons (conforms_code c) (.cons (conforms_environment captured)
        (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil))))))
    applyLambda_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem applyLambda_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 : Pattern) :
    Agrees step (applyLambdaQ t1 t2 t3 t4 t5 t6) := by
  agrees_all_by applyLambda_complete closed _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem applyRecursive_complete (closed : StepClosed step) (cs : Array Instruction) (arity : Nat) (group : Code)
    (slotIndex : Nat) (captured : Environment) (vs : List Value) (k : Continuation) :
    step (applyRecursiveQ (codeArena cs) (count arity) (TermEncoding.code group) (count slotIndex)
        (TermEncoding.environment captured) (TermEncoding.values vs) (continuation k))
        (outcome (Erlang.applyClosure ⟨cs, 0⟩ (.closure arity (.recursive group slotIndex) captured) vs k)) := by
  obtain ⟨label, fired⟩ := applyRecursive_dispatches cs arity group slotIndex captured vs k
  refine Group.derives (g := applyRecursiveGroup) closed.applyRecursive
      (ts := [codeArena cs, count arity, TermEncoding.code group, count slotIndex, TermEncoding.environment captured,
      TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_count arity)
        (.cons (conforms_code group) (.cons (conforms_count slotIndex)
        (.cons (conforms_environment captured) (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil)))))))
    applyRecursive_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem applyRecursive_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 t7 : Pattern) :
    Agrees step (applyRecursiveQ t1 t2 t3 t4 t5 t6 t7) := by
  agrees_all_by applyRecursive_complete closed _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem applyClosure_complete (closed : StepClosed step) (cs : Array Instruction) (f : Value) (vs : List Value)
    (k : Continuation) :
    step (applyClosureQ (codeArena cs) (value f) (TermEncoding.values vs) (continuation k))
        (outcome (Erlang.applyClosure ⟨cs, 0⟩ f vs k)) := by
  obtain ⟨label, fired⟩ := applyClosure_dispatches cs f vs k
  refine Group.derives_exclusive (g := applyClosureGroup) applyClosureGroup_exclusive closed.applyClosure
      (ts := [codeArena cs, value f, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_value f)
        (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil))))
    applyClosure_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem applyClosure_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 : Pattern) :
    Agrees step (applyClosureQ t1 t2 t3 t4) := by
  agrees_all_by applyClosure_complete closed _ _ _ _

set_option maxRecDepth 100000 in
theorem finishCons_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value) (k : Continuation) :
    step (finishConsQ (codeArena cs) (TermEncoding.values vs) (continuation k))
        (outcome (finishBuild ⟨cs, 0⟩ .cons vs k)) := by
  obtain ⟨label, fired⟩ := finishCons_dispatches cs vs k
  refine Group.derives (g := finishConsGroup) closed.finishCons
      (ts := [codeArena cs, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil)))
    finishCons_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem finishCons_agrees_all (closed : StepClosed step) (t1 t2 t3 : Pattern) :
    Agrees step (finishConsQ t1 t2 t3) := by
  agrees_all_by finishCons_complete closed _ _ _

set_option maxRecDepth 100000 in
theorem finishPrimitive_complete (closed : StepClosed step) (cs : Array Instruction) (op : Primitive) (vs : List Value)
    (k : Continuation) :
    step (finishPrimitiveQ (codeArena cs) (primitive op) (TermEncoding.values vs) (continuation k))
        (outcome (finishBuild ⟨cs, 0⟩ (.primitive op) vs k)) := by
  obtain ⟨label, fired⟩ := finishPrimitive_dispatches cs op vs k
  refine Group.derives (g := finishPrimitiveGroup) closed.finishPrimitive
      (ts := [codeArena cs, primitive op, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_primitive op)
        (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil))))
    finishPrimitive_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem finishPrimitive_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 : Pattern) :
    Agrees step (finishPrimitiveQ t1 t2 t3 t4) := by
  agrees_all_by finishPrimitive_complete closed _ _ _ _

set_option maxRecDepth 100000 in
theorem finish_complete (closed : StepClosed step) (cs : Array Instruction) (kind : Build) (vs : List Value)
    (k : Continuation) :
    step (finishQ (codeArena cs) (build kind) (TermEncoding.values vs) (continuation k))
        (outcome (finishBuild ⟨cs, 0⟩ kind vs k)) := by
  obtain ⟨label, fired⟩ := finish_dispatches cs kind vs k
  refine Group.derives_exclusive (g := finishGroup) finishGroup_exclusive closed.finish
      (ts := [codeArena cs, build kind, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_build kind)
        (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil))))
    finish_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem finish_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 : Pattern) :
    Agrees step (finishQ t1 t2 t3 t4) := by
  agrees_all_by finish_complete closed _ _ _ _

set_option maxRecDepth 100000 in
theorem start_complete (closed : StepClosed step) (cs : Array Instruction) (kind : Build) (args : List Code)
    (env : Environment) (k : Continuation) :
    step (startQ (codeArena cs) (build kind) (codes args) (TermEncoding.environment env) (continuation k))
        (outcome (startArguments ⟨cs, 0⟩ kind args env k)) := by
  obtain ⟨label, fired⟩ := start_dispatches cs kind args env k
  refine Group.derives_exclusive (g := startGroup) startGroup_exclusive closed.start
      (ts := [codeArena cs, build kind, codes args, TermEncoding.environment env, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_build kind)
        (.cons (conforms_codes args) (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil)))))
    start_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem start_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 : Pattern) :
    Agrees step (startQ t1 t2 t3 t4 t5) := by
  agrees_all_by start_complete closed _ _ _ _ _

set_option maxRecDepth 100000 in
theorem executeVariable_complete (closed : StepClosed step) (cs : Array Instruction) (r : Code) (index : Nat)
    (env : Environment) (k : Continuation) :
    step (executeVariableQ (codeArena cs) (TermEncoding.code r) (count index) (TermEncoding.environment env)
        (continuation k)) (outcome (execute ⟨cs, 0⟩ r (.variable index) env k)) := by
  obtain ⟨label, fired⟩ := executeVariable_dispatches cs r index env k
  refine Group.derives (g := executeVariableGroup) closed.executeVariable
      (ts := [codeArena cs, TermEncoding.code r, count index, TermEncoding.environment env, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_code r)
        (.cons (conforms_count index) (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil)))))
    executeVariable_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem executeVariable_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 : Pattern) :
    Agrees step (executeVariableQ t1 t2 t3 t4 t5) := by
  agrees_all_by executeVariable_complete closed _ _ _ _ _

set_option maxRecDepth 100000 in
theorem execute_complete (closed : StepClosed step) (cs : Array Instruction) (r : Code) (held : Instruction)
    (env : Environment) (k : Continuation) :
    step (executeQ (codeArena cs) (TermEncoding.code r) (instruction held) (TermEncoding.environment env)
        (continuation k)) (outcome (execute ⟨cs, 0⟩ r held env k)) := by
  obtain ⟨label, fired⟩ := execute_dispatches cs r held env k
  refine Group.derives_exclusive (g := executeGroup) executeGroup_exclusive closed.execute
      (ts := [codeArena cs, TermEncoding.code r, instruction held, TermEncoding.environment env, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_code r)
        (.cons (conforms_instruction held) (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil)))))
    execute_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem execute_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 : Pattern) :
    Agrees step (executeQ t1 t2 t3 t4 t5) := by
  agrees_all_by execute_complete closed _ _ _ _ _

set_option maxRecDepth 100000 in
theorem exec_complete (closed : StepClosed step) (cs : Array Instruction) (r : Code) (env : Environment)
    (k : Continuation) :
    step (execQ (codeArena cs) (TermEncoding.code r) (TermEncoding.environment env) (continuation k))
        (outcome (evaluateInstruction ⟨cs, 0⟩ r env k)) := by
  obtain ⟨label, fired⟩ := exec_dispatches cs r env k
  refine Group.derives (g := execGroup) closed.exec (ts :=
      [codeArena cs, TermEncoding.code r, TermEncoding.environment env, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_code r)
        (.cons (conforms_environment env) (.cons (conforms_continuation k) .nil))))
    exec_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem exec_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 : Pattern) :
    Agrees step (execQ t1 t2 t3 t4) := by
  agrees_all_by exec_complete closed _ _ _ _

set_option maxRecDepth 100000 in
theorem returnApply_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value)
    (arguments : List Code) (env : Environment) (rest : Continuation) :
    step (returnApplyQ (codeArena cs) (TermEncoding.values vs) (codes arguments) (TermEncoding.environment env)
        (continuation rest)) (outcome (returnValues ⟨cs, 0⟩ vs (.applyFunction arguments env :: rest))) := by
  obtain ⟨label, fired⟩ := returnApply_dispatches cs vs arguments env rest
  refine Group.derives (g := returnApplyGroup) closed.returnApply
      (ts := [codeArena cs, TermEncoding.values vs, codes arguments, TermEncoding.environment env, continuation rest])
      rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs)
        (.cons (conforms_codes arguments) (.cons (conforms_environment env)
        (.cons (conforms_continuation rest) .nil)))))
    returnApply_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnApply_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 : Pattern) :
    Agrees step (returnApplyQ t1 t2 t3 t4 t5) := by
  agrees_all_by returnApply_complete closed _ _ _ _ _

set_option maxRecDepth 100000 in
theorem returnLet_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value) (arity : Nat)
    (body : Code) (env : Environment) (rest : Continuation) :
    step (returnLetQ (codeArena cs) (TermEncoding.values vs) (count arity) (TermEncoding.code body)
        (TermEncoding.environment env) (continuation rest))
        (outcome (returnValues ⟨cs, 0⟩ vs (.letValues arity body env :: rest))) := by
  obtain ⟨label, fired⟩ := returnLet_dispatches cs vs arity body env rest
  refine Group.derives (g := returnLetGroup) closed.returnLet
      (ts := [codeArena cs, TermEncoding.values vs, count arity, TermEncoding.code body, TermEncoding.environment env,
      continuation rest]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs)
        (.cons (conforms_count arity) (.cons (conforms_code body)
        (.cons (conforms_environment env) (.cons (conforms_continuation rest) .nil))))))
    returnLet_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnLet_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 : Pattern) :
    Agrees step (returnLetQ t1 t2 t3 t4 t5 t6) := by
  agrees_all_by returnLet_complete closed _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem returnGather_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value) (kind : Build)
    (remaining : List Code) (env : Environment) (collected : List Value) (rest : Continuation) :
    step (returnGatherQ (codeArena cs) (TermEncoding.values vs) (build kind) (codes remaining)
        (TermEncoding.environment env) (TermEncoding.values collected) (continuation rest))
        (outcome (returnValues ⟨cs, 0⟩ vs (.gather kind remaining env collected :: rest))) := by
  obtain ⟨label, fired⟩ := returnGather_dispatches cs vs kind remaining env collected rest
  refine Group.derives (g := returnGatherGroup) closed.returnGather
      (ts := [codeArena cs, TermEncoding.values vs, build kind, codes remaining, TermEncoding.environment env,
      TermEncoding.values collected, continuation rest]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs)
        (.cons (conforms_build kind) (.cons (conforms_codes remaining)
        (.cons (conforms_environment env) (.cons (conforms_values collected)
        (.cons (conforms_continuation rest) .nil)))))))
    returnGather_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnGather_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 t7 : Pattern) :
    Agrees step (returnGatherQ t1 t2 t3 t4 t5 t6 t7) := by
  agrees_all_by returnGather_complete closed _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem returnGuard_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value)
    (arguments : List Value) (remaining : List Clause) (body : Code) (boundEnv : Environment) (outer : Environment)
    (rest : Continuation) :
    step (returnGuardQ (codeArena cs) (TermEncoding.values vs) (TermEncoding.values arguments) (clauses remaining)
        (TermEncoding.code body) (TermEncoding.environment boundEnv) (TermEncoding.environment outer)
        (continuation rest)) (outcome (returnValues ⟨cs, 0⟩ vs
        (.guardResult arguments remaining body boundEnv outer :: rest))) := by
  obtain ⟨label, fired⟩ := returnGuard_dispatches cs vs arguments remaining body boundEnv outer rest
  refine Group.derives (g := returnGuardGroup) closed.returnGuard
      (ts := [codeArena cs, TermEncoding.values vs, TermEncoding.values arguments, clauses remaining,
      TermEncoding.code body, TermEncoding.environment boundEnv, TermEncoding.environment outer, continuation rest]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs)
        (.cons (conforms_values arguments) (.cons (conforms_clauses remaining)
        (.cons (conforms_code body) (.cons (conforms_environment boundEnv)
        (.cons (conforms_environment outer) (.cons (conforms_continuation rest) .nil))))))))
    returnGuard_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnGuard_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 t7 t8 : Pattern) :
    Agrees step (returnGuardQ t1 t2 t3 t4 t5 t6 t7 t8) := by
  agrees_all_by returnGuard_complete closed _ _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem returnGuardRequired_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value)
    (required : InternalError) (arguments : List Value) (remaining : List Clause) (outer : Environment)
    (rest : Continuation) :
    step (returnGuardRequiredQ (codeArena cs) (TermEncoding.values vs) (diagnostic required)
        (TermEncoding.values arguments) (clauses remaining) (TermEncoding.environment outer) (continuation rest))
        (outcome (returnValues ⟨cs, 0⟩ vs (.guardRequired required arguments remaining outer :: rest))) := by
  obtain ⟨label, fired⟩ := returnGuardRequired_dispatches cs vs required arguments remaining outer rest
  refine Group.derives (g := returnGuardRequiredGroup) closed.returnGuardRequired
      (ts := [codeArena cs, TermEncoding.values vs, diagnostic required, TermEncoding.values arguments,
      clauses remaining, TermEncoding.environment outer, continuation rest]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs)
        (.cons (conforms_diagnostic required) (.cons (conforms_values arguments)
        (.cons (conforms_clauses remaining) (.cons (conforms_environment outer)
        (.cons (conforms_continuation rest) .nil)))))))
    returnGuardRequired_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnGuardRequired_agrees_all (closed : StepClosed step) (t1 t2 t3 t4 t5 t6 t7 : Pattern) :
    Agrees step (returnGuardRequiredQ t1 t2 t3 t4 t5 t6 t7) := by
  agrees_all_by returnGuardRequired_complete closed _ _ _ _ _ _ _

set_option maxRecDepth 100000 in
theorem returnMatchFail_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value)
    (rest : Continuation) :
    step (returnMatchFailQ (codeArena cs) (TermEncoding.values vs) (continuation rest))
        (outcome (returnValues ⟨cs, 0⟩ vs (.matchFail :: rest))) := by
  obtain ⟨label, fired⟩ := returnMatchFail_dispatches cs vs rest
  refine Group.derives (g := returnMatchFailGroup) closed.returnMatchFail
      (ts := [codeArena cs, TermEncoding.values vs, continuation rest]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs) (.cons (conforms_continuation rest) .nil)))
    returnMatchFail_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem returnMatchFail_agrees_all (closed : StepClosed step) (t1 t2 t3 : Pattern) :
    Agrees step (returnMatchFailQ t1 t2 t3) := by
  agrees_all_by returnMatchFail_complete closed _ _ _

set_option maxRecDepth 100000 in
theorem return_complete (closed : StepClosed step) (cs : Array Instruction) (vs : List Value) (k : Continuation) :
    step (returnQ (codeArena cs) (TermEncoding.values vs) (continuation k)) (outcome (returnValues ⟨cs, 0⟩ vs k)) := by
  obtain ⟨label, fired⟩ := return_dispatches cs vs k
  refine Group.derives_exclusive (g := returnGroup) returnGroup_exclusive closed.returnTo
      (ts := [codeArena cs, TermEncoding.values vs, continuation k]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_values vs) (.cons (conforms_continuation k) .nil)))
    return_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

theorem return_agrees_all (closed : StepClosed step) (t1 t2 t3 : Pattern) :
    Agrees step (returnQ t1 t2 t3) := by
  agrees_all_by return_complete closed _ _ _

set_option maxRecDepth 100000 in
/-- **The step rules answer every step of the machine.** -/
theorem run_complete (closed : StepClosed step) (cs : Array Instruction) (current : MachineState) (a : Pattern)
    (answered : denote (.run cs current) = some a) : step (runQ (codeArena cs) (state current)) a := by
  obtain ⟨label, fired⟩ := run_dispatches cs current a answered
  refine Group.derives_exclusive (g := runGroup) runGroup_exclusive closed.run (ts := [codeArena cs, state current]) rfl
    (.cons (conforms_codeArena cs) (.cons (conforms_state current) .nil))
    run_sound (P := Agrees step) ?_ (fun q a agrees answered => agrees a answered) fired
  step_within

end StepComplete

/-! ## One rule set for all programs -/

/-- A step reads only the program's code: the entry is where a run begins (`begin`), never part of a step. -/
theorem step?_code (p : Program) (current : MachineState) : current.step? p = current.step? ⟨p.code, 0⟩ := by
  cases current <;> rfl

theorem denote_run_next {p : Program} {current next : MachineState} (stepped : current.step? p = .ok (some next)) :
    denote (.run p.code current) = some (state next) := by
  simp only [denote]
  rw [← step?_code, stepped]

theorem denote_run_invalid {p : Program} {current : MachineState} {e : InternalError}
    (stepped : current.step? p = .error e) : denote (.run p.code current) = some (invalid e) := by
  simp only [denote]
  rw [← step?_code, stepped]

/-- **The step group is exact, for every program.** Under the specification's answers, the exclusive rules of
`ErRun` decide one outcome on a program's state, the machine's step: the next state, or the internal error the step
reaches. -/
theorem run_exact (p : Program) (current : MachineState) (a : Pattern)
    (answered : denote (.run p.code current) = some a) :
    ∃ label, ∀ r, ExclusiveLowered machineValues (graph answer) runGroup.arms
      (runQ (codeArena p.code) (state current)) r ↔ r = .dispatched label a := by
  obtain ⟨label, fired⟩ := run_dispatches p.code current a answered
  obtain ⟨arm, member, fitted⟩ := firstMatch_fitting_of_dispatched fired
  refine ⟨label, fun r => ?_⟩
  rw [exclusiveLowered_iff machineValues answer runGroup_exclusive run_sound member fitted, fired]
  constructor
  · rintro ⟨rfl, -⟩
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- **A stopped state has no step rule**: on a request or a halted state no arm of `ErRun` fits. -/
theorem step_stopped (p : Program) {current : MachineState} (stopped : current.step? p = .ok none) :
    firstMatch answer runGroup.arms (runQ (codeArena p.code) (state current)) = .exhausted := by
  cases current with
  | evaluate r env k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | returned vs k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | choose arguments alternatives env k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | request operation k =>
      refine Eq.trans (firstMatch_skip (V := terms) answer rfl) ?_
      refine Eq.trans (firstMatch_skip (V := terms) answer rfl) ?_
      exact Eq.trans (firstMatch_skip (V := terms) answer rfl) rfl
  | halted result =>
      cases result <;>
      · refine Eq.trans (firstMatch_skip (V := terms) answer rfl) ?_
        refine Eq.trans (firstMatch_skip (V := terms) answer rfl) ?_
        exact Eq.trans (firstMatch_skip (V := terms) answer rfl) rfl

section StepTheorem

variable {step : Pattern → Pattern → Prop}

/-- **The step rules derive every step of every program**: one rule set, the program its arena. -/
theorem step_next (closed : StepClosed step) (p : Program) {current next : MachineState}
    (stepped : current.step? p = .ok (some next)) : step (runQ (codeArena p.code) (state current)) (state next) :=
  run_complete closed p.code current _ (denote_run_next stepped)

/-- **The step rules derive every internal error a step reaches.** -/
theorem step_invalid (closed : StepClosed step) (p : Program) {current : MachineState} {e : InternalError}
    (stepped : current.step? p = .error e) : step (runQ (codeArena p.code) (state current)) (invalid e) :=
  run_complete closed p.code current _ (denote_run_invalid stepped)

end StepTheorem


/-- On a request or a halted state no arm of `ErRun` fits. -/
theorem stopped_unfit (p : Program) {current : MachineState} (stopped : current.step? p = .ok none) :
    ∀ arm ∈ runGroup.arms, arm.shape.binds (runQ (codeArena p.code) (state current)) = none := by
  intro arm member
  simp only [runGroup, List.mem_cons, List.not_mem_nil, or_false] at member
  cases current with
  | evaluate r env k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | returned vs k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | choose arguments alternatives env k =>
      simp only [MachineState.step?, bind, Except.bind] at stopped
      split at stopped <;> simp [pure, Except.pure] at stopped
  | request operation k => rcases member with rfl | rfl | rfl <;> rfl
  | halted result => cases result <;> rcases member with rfl | rfl | rfl <;> rfl

/-- **No rule steps a stopped state**: the exclusive rules of `ErRun` derive nothing on a request or a halted
state. -/
theorem stopped_underived (p : Program) {current : MachineState} (stopped : current.step? p = .ok none)
    (r : Resolution String Pattern) :
    ¬ ExclusiveLowered machineValues (graph answer) runGroup.arms (runQ (codeArena p.code) (state current)) r := by
  intro lowered
  have unfit := stopped_unfit p stopped
  generalize runQ (codeArena p.code) (state current) = t at lowered unfit
  match lowered with
  | .fire member bound _ => simp [unfit _ member] at bound
  | .reject member bound _ => simp [unfit _ member] at bound

/-! ## Rule counts

The step groups have 81 arms: 11 hand off to a second level, and 70 are leaves, against the 65 outcomes of
`Machine.lean`'s step functions (`evaluateInstruction` 2, `execute` 15, `startArguments` 2, `finishBuild` 9,
`applyClosure` 9, `actorRequest` 9, `returnValues` 16, `MachineState.step?` 3). The three ways a recursive closure is
invalid are one arm, and so are the missing and the non-lambda code of a lambda closure; `self` with arguments is an
arm of its own; `badarity` is an arm per kind of closure, and `badfun` an arm per head of a value that is not a
closure.

An exclusive group lowers to two rules an arm; a second level lowers by first match (`loweredRuleCount`), the
complements of its premises' answer shapes included. In all 292 rules; lowered by first match throughout, the step
groups needed 656. -/

theorem stepGroups_arms : ([execGroup, executeGroup, executeVariableGroup, startGroup, finishGroup, finishConsGroup,
    finishPrimitiveGroup, applyClosureGroup, applyLambdaGroup, applyRecursiveGroup, actorGroup, returnGroup,
    returnApplyGroup, returnLetGroup, returnGatherGroup, returnGuardGroup, returnGuardRequiredGroup,
    returnMatchFailGroup, runGroup].map fun g => g.arms.length).sum = 81 := rfl

theorem executeGroup_exclusiveRules : 2 * executeGroup.arms.length = 28 := rfl
theorem startGroup_exclusiveRules : 2 * startGroup.arms.length = 4 := rfl
theorem finishGroup_exclusiveRules : 2 * finishGroup.arms.length = 12 := rfl
theorem applyClosureGroup_exclusiveRules : 2 * applyClosureGroup.arms.length = 16 := rfl
theorem returnGroup_exclusiveRules : 2 * returnGroup.arms.length = 18 := rfl
theorem runGroup_exclusiveRules : 2 * runGroup.arms.length = 6 := rfl
set_option maxRecDepth 100000 in
theorem execGroup_ruleCount : loweredRuleCount machineValues execGroup.arms = 5 := by decide
set_option maxRecDepth 100000 in
theorem executeVariableGroup_ruleCount : loweredRuleCount machineValues executeVariableGroup.arms = 5 := by decide
set_option maxRecDepth 100000 in
theorem finishConsGroup_ruleCount : loweredRuleCount machineValues finishConsGroup.arms = 6 := by decide
set_option maxRecDepth 100000 in
theorem finishPrimitiveGroup_ruleCount : loweredRuleCount machineValues finishPrimitiveGroup.arms = 13 := by decide
set_option maxRecDepth 100000 in
theorem applyLambdaGroup_ruleCount : loweredRuleCount machineValues applyLambdaGroup.arms = 39 := by decide
set_option maxRecDepth 100000 in
theorem applyRecursiveGroup_ruleCount : loweredRuleCount machineValues applyRecursiveGroup.arms = 23 := by decide
set_option maxRecDepth 100000 in
theorem actorGroup_ruleCount : loweredRuleCount machineValues actorGroup.arms = 83 := by decide
set_option maxRecDepth 100000 in
theorem returnApplyGroup_ruleCount : loweredRuleCount machineValues returnApplyGroup.arms = 5 := by decide
set_option maxRecDepth 100000 in
theorem returnLetGroup_ruleCount : loweredRuleCount machineValues returnLetGroup.arms = 5 := by decide
set_option maxRecDepth 100000 in
theorem returnGatherGroup_ruleCount : loweredRuleCount machineValues returnGatherGroup.arms = 9 := by decide
set_option maxRecDepth 100000 in
theorem returnGuardGroup_ruleCount : loweredRuleCount machineValues returnGuardGroup.arms = 5 := by decide
set_option maxRecDepth 100000 in
theorem returnGuardRequiredGroup_ruleCount : loweredRuleCount machineValues returnGuardRequiredGroup.arms
    = 5 := by decide
set_option maxRecDepth 100000 in
theorem returnMatchFailGroup_ruleCount : loweredRuleCount machineValues returnMatchFailGroup.arms = 5 := by decide
