module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal
public import MeTTailCore.Crypto.SHA256

/-!
# HE Runtime Contract

Rust-facing behavioral contract for HE MeTTa operations, derived from the
executable-independent `HE.Spec` relations.

## What This Is

For each HE op that Rust may execute, this artifact exports:
1. **Entry classification** — head, lane, arity, argument roles
2. **Input shape** — argument types, scope/binding expectations
3. **Behavioral contract** — result shapes, error cases, determinism
4. **Semantic authority** — which Lean functions are the source of truth
5. **Conformance fixtures** — positive and negative examples

## What This Is Not

- NOT a serialization of the evaluator internals
- NOT a replacement for the contract pipeline (scope contract, native profile)
- NOT derived from the deprecated Datalog/Ascent layer

## Source of Truth

- `Spec/Eval/Minimal.lean` — state-free minimal-instruction semantics
- `Space.lean` — queryEquations, getAtomTypes, simpleMatch
- `Matching.lean` — matchAtoms, mergeBindings
- `TypeCheck.lean` — typeCast, checkIfFunctionTypeIsApplicable
- `HELanguageDef.lean` — explicit MettaCall rewrites for interface ops like `match`
- `HEPremises.lean` — computable premise relations for rewrite-lane interface ops
- `Types.lean` — Bindings, ResultSet, legacy structural serialization
-/


@[expose] public section

namespace Mettapedia.Languages.MeTTa.HE.RuntimeContract

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE

/-! ## Contract Schema -/

/-- Whether an operation may produce multiple results. -/
inductive Determinism where
  | deterministic
  | nondeterministic
  | branchingTwoWay
deriving Repr, DecidableEq

/-- How bindings flow through an operation. -/
inductive BindingsFlow where
  /-- Output bindings = input bindings (no binding changes). -/
  | passthrough
  /-- Output bindings are merged from match/unification result + input. -/
  | mergeFromMatch
  /-- Output bindings are the endpoint of the selected nested execution. -/
  | fromNested
  /-- Output bindings gain a new variable assignment. -/
  | assignVariable
  /-- Output bindings come from each collected result (restored by superpose-bind). -/
  | restoreFromCollapse
  /-- No binding change, but the collected expression carries opaque bindings. -/
  | encodeBindings
deriving Repr, DecidableEq

/-- A single conformance fixture: concrete input → expected output. -/
structure ConformanceFixture where
  /-- specification-readable label. -/
  label : String
  /-- Whether this is a positive (expected behavior) or negative (error/edge) case. -/
  positive : Bool
  /-- The instruction atom. -/
  instructionAtom : String
  /-- Input bindings (as assignment list). -/
  inputBindings : List (String × String)
  /-- Expected result atom(s). -/
  expectedResults : List String
  /-- Expected output bindings (as assignment list), if deterministic. -/
  expectedBindings : Option (List (String × String))
deriving Repr

/-- Runtime contract for a single HE operation. -/
structure OpRuntimeContract where
  /-- Operation head name. -/
  head : String
  /-- Number of arguments (excluding head). -/
  arity : Nat
  /-- Argument role descriptions (positional). -/
  argRoles : List String
  /-- Which formal constructor(s) or rewrite rule(s) define this op. -/
  specConstructors : List String
  /-- Which computable Lean functions are the semantic authority. -/
  semanticAuthority : List String
  /-- Result determinism. -/
  determinism : Determinism
  /-- How bindings flow through this operation. -/
  bindingsFlow : BindingsFlow
  /-- Possible result shapes. -/
  resultCases : List String
  /-- Possible error conditions. -/
  errorCases : List String
  /-- Whether this operation mutates the space. -/
  mutatesSpace : Bool
  /-- Conformance fixtures. -/
  fixtures : List ConformanceFixture
deriving Repr

/-- The full HE runtime contract artifact. -/
structure HERuntimeContractArtifact where
  dialect : String
  schemaVersion : Nat
  contracts : List OpRuntimeContract
deriving Repr

/-! ## Vertical Slice: match, unify, chain, case -/

def matchContract : OpRuntimeContract where
  head := "match"
  arity := 3
  argRoles := ["space-ref", "pattern", "template"]
  specConstructors :=
    [ "MC_Match"
    , "MC_Match_Empty"
    ]
  semanticAuthority :=
    [ "parseMatchCallArgs"  -- parse `(match <space> <pattern> <template>)`
    , "spacePatternQuery"   -- iterate space matches, one result per match
    , "Bindings.apply"      -- template substitution
    ]
  determinism := .nondeterministic
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "match succeeds: template with pattern variables substituted, one result per match"
    , "no match: internal Empty sentinel, reported as no user-visible results"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "match: simple equation lookup"
        positive := true
        instructionAtom := "(match &self (= a $x) $x)"
        inputBindings := []
        expectedResults := ["b"]
        expectedBindings := some [("x", "b")]
      }
    , { label := "match: no equation → no results"
        positive := true
        instructionAtom := "(match &self (= z $x) $x)"
        inputBindings := []
        expectedResults := []
        expectedBindings := none
      }
    , { label := "match: multiple results (nondeterministic)"
        positive := true
        instructionAtom := "(match &self (= color $x) $x)"
        inputBindings := []
        expectedResults := ["red", "green"]
        expectedBindings := none
      }
    ]

def unifyContract : OpRuntimeContract where
  head := "unify"
  arity := 4
  argRoles := ["target-atom", "pattern", "success-body", "failure-body"]
  specConstructors :=
    [ "Spec.Eval.Minimal.CoreStepRel.unifySuccess"
    , "Spec.Eval.Minimal.CoreStepRel.unifyNoMatch"
    ]
  semanticAuthority :=
    [ "Matching.matchAtoms"
    , "Matching.mergeBindings"
    , "Bindings.hasLoop"
    , "Bindings.apply"
    ]
  determinism := .branchingTwoWay
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "match succeeds: merged bindings applied to success-body"
    , "match fails: failure-body with original input bindings"
    ]
  errorCases :=
    [ "variable loop in merged bindings: candidate refused; if none survive, use failure-body"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "unify: match succeeds, binds variable"
        positive := true
        instructionAtom := "(unify (A B) ($x $y) (found $x $y) (not-found))"
        inputBindings := []
        expectedResults := ["(found A B)"]
        expectedBindings := some [("x", "A"), ("y", "B")]
      }
    , { label := "unify: no match, returns else branch"
        positive := true
        instructionAtom := "(unify (A B) (C D) success failure)"
        inputBindings := []
        expectedResults := ["failure"]
        expectedBindings := some []
      }
    , { label := "unify: cyclic candidate refused, returns else branch"
        positive := false
        instructionAtom := "(unify $x (f $x) success failure)"
        inputBindings := []
        expectedResults := ["failure"]
        expectedBindings := some []
      }
    ]

def chainContract : OpRuntimeContract where
  head := "chain"
  arity := 3
  argRoles := ["minimal source", "local variable", "minimal continuation template"]
  specConstructors :=
    [ "Spec.Eval.Minimal.CoreStepRel.chain"
    ]
  semanticAuthority :=
    [ "Spec.Eval.Minimal.CoreRunRel"
    , "Spec.Type.Presentation.BindingTheory.BindingMaterializationRel"
    , "Spec.Eval.Minimal.substituteName"
    ]
  determinism := .nondeterministic
  bindingsFlow := .fromNested
  resultCases :=
    [ "each source result: materialize under its output bindings, substitute the local variable and run the minimal template"
    , "source binding refinements are retained; the local binder is not exported"
    , "Empty and NotReducible source sentinels are also substituted into the template"
    , "only final Empty output is omitted at the observation boundary"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "chain: eval result substituted into template"
        positive := true
        instructionAtom := "(chain x $v (tag $v))"
        inputBindings := []
        expectedResults := ["(tag x)"]
        expectedBindings := some []
      }
    , { label := "chain: Empty source is substituted into the continuation"
        positive := true
        instructionAtom := "(chain Empty $v (tag $v))"
        inputBindings := []
        expectedResults := ["(tag Empty)"]
        expectedBindings := some []
      }
    ]

/-- Authored ordered branching. `switch` calls the standard library's
`switch-minimal`, whose Atom result demand keeps the selected output raw.
The outer `switch` uses its own ordinary return demand. Neither name is an
embedded primitive; equation lookup and the library's function, chain and
unify instructions determine execution. -/
def switchContract : OpRuntimeContract where
  head := "switch"
  arity := 2
  argRoles := ["scrutinee under the declared input demand", "branches ((pattern template) ...)"]
  specConstructors :=
    [ "Spec.Eval.CallRel.equation"
    , "Spec.Eval.Minimal.CoreStepRel.functionReturn"
    , "Spec.Eval.Minimal.CoreStepRel.unifySuccess"
    , "Spec.Eval.Minimal.CoreStepRel.unifyNoMatch"
    ]
  semanticAuthority :=
    [ "authored stdlib switch, switch-minimal and switch-internal equations"
    , "Spec.Eval.Minimal.CoreInvocationRel"
    , "Spec.Eval.Steps.UnifyCandidateRel"
    , "Spec.Eval.CallReturnRel"
    ]
  determinism := .nondeterministic
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "first surviving branch: materialize its template with the reached bindings"
    , "switch-minimal: its Atom result demand holds the selected output"
    , "switch: its ordinary return demand may interpret the selected output again"
    , "no matching branch: internal Empty sentinel, reported as no user-visible results"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "switch: first match wins"
        positive := true
        instructionAtom := "(switch a ((a ok) (b bad)))"
        inputBindings := []
        expectedResults := ["ok"]
        expectedBindings := some []
      }
    , { label := "switch: variable pattern binds into template"
        positive := true
        instructionAtom := "(switch z (($x (tag $x))))"
        inputBindings := []
        expectedResults := ["(tag z)"]
        expectedBindings := some [("x", "z")]
      }
    , { label := "switch: no match → no results"
        positive := false
        instructionAtom := "(switch z ((a ok) (b bad)))"
        inputBindings := []
        expectedResults := []
        expectedBindings := none
      }
    , { label := "switch-minimal: selected Atom result"
        positive := true
        instructionAtom := "(switch-minimal a ((a ok)))"
        inputBindings := []
        expectedResults := ["ok"]
        expectedBindings := some []
      }
    ]

/-- `case` — evaluates scrutinee, then delegates to switch.
    This is NOT a separate pattern-matching primitive. It compiles to:
    1. Evaluate scrutinee via metta(scrutinee, %Undefined%)
    2. Feed the result into switch(result, branches)
    The matching semantics are entirely in switch. -/
def caseContract : OpRuntimeContract where
  head := "case"
  arity := 2
  argRoles := ["scrutinee (to be evaluated)", "branches ((pattern template) ...)"]
  specConstructors :=
    [ "MC_Case_Start (evaluates scrutinee, then delegates to switch)"
    ]
  semanticAuthority :=
    [ "metta"                -- evaluates scrutinee
    , "switchContract"       -- delegates matching to switch
    ]
  determinism := .nondeterministic
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "scrutinee evaluates, then matching branch selected (via switch semantics)"
    , "no matching branch: internal Empty sentinel, reported as no user-visible results"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "case: evaluates scrutinee then matches"
        positive := true
        instructionAtom := "(case a ((a ok) (b bad)))"
        inputBindings := []
        expectedResults := ["ok"]
        expectedBindings := some []
      }
    , { label := "case: no match → no results"
        positive := false
        instructionAtom := "(case z ((a ok) (b bad)))"
        inputBindings := []
        expectedResults := []
        expectedBindings := none
      }
    ]

/-- `collapse-bind` — □ modality: collect ALL evaluation results with bindings.
    Evaluates atom, returns one expression containing all
    `(<result> <opaque-bindings>)` pairs.  The exact order and multiplicity
    come from the selected evaluation-enumeration profile; they are not
    reconstructed from the individual-result relation. -/
def collapseBindContract : OpRuntimeContract where
  head := "collapse-bind"
  arity := 1
  argRoles := ["atom (to evaluate and collect all results)"]
  specConstructors :=
    [ "Spec.Eval.Minimal.CoreStepRel.collapseBind"
    ]
  semanticAuthority :=
    [ "Spec.Eval.Minimal.MinimalResultRel"
    , "Spec.Eval.Minimal.EvalEnumeration"
    , "Spec.Eval.Minimal.MinimalEnumerationLaws"
    , "Spec.Eval.Minimal.encodeResults"
    , "Spec.Eval.Minimal.Services.bindingPayload"
    ]
  determinism := .deterministic
  bindingsFlow := .encodeBindings
  resultCases :=
    [ "one or more results: expression of (<atom> <opaque-bindings>) pairs"
    , "no results: empty expression ()"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "collapse-bind: single result with bindings encoded"
        positive := true
        instructionAtom := "(collapse-bind x)"
        inputBindings := []
        expectedResults := ["((x {  }))"]
        expectedBindings := some []
      }
    , { label := "collapse-bind: empty eval → empty expression"
        positive := false
        instructionAtom := "(collapse-bind (eval (match &self (= z $w) $w)))"
        inputBindings := []
        expectedResults := ["()"]
        expectedBindings := some []
      }
    , { label := "collapse-bind: filters Empty branches"
        positive := true
        instructionAtom := "(collapse-bind (eval (superpose (a Empty b))))"
        inputBindings := []
        expectedResults := ["((b {  }) (a {  }))"]
        expectedBindings := some []
      }
    ]

/-- `superpose-bind` — ◇ modality: restore results from collapse-bind output.
    Takes an expression of `(<atom> <encoded-bindings>)` pairs and distributes
    each as a separate nondeterministic alternative, restoring the original bindings.
    Complement of collapse-bind. -/
def superposeBindContract : OpRuntimeContract where
  head := "superpose-bind"
  arity := 1
  argRoles := ["encoded-pairs (from collapse-bind output)"]
  specConstructors :=
    [ "Spec.Eval.Minimal.CoreStepRel.superposeBind"
    ]
  semanticAuthority :=
    [ "Spec.Eval.Minimal.encodeResults"
    , "Spec.Match.Merge.MergeRel"
    ]
  determinism := .nondeterministic
  bindingsFlow := .restoreFromCollapse
  resultCases :=
    [ "one result per encoded pair: original (atom, bindings) restored"
    , "empty input: no results"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "superpose-bind: restores one collapsed alternative"
        positive := true
        instructionAtom :=
          "(chain (collapse-bind x) $collapsed (superpose-bind $collapsed))"
        inputBindings := []
        expectedResults := ["x"]
        expectedBindings := some []
      }
    , { label := "superpose-bind: restores multiple collapsed alternatives"
        positive := true
        instructionAtom :=
          "(chain (collapse-bind (superpose (a b))) $collapsed (superpose-bind $collapsed))"
        inputBindings := []
        expectedResults := ["b", "a"]
        expectedBindings := none
      }
    , { label := "superpose-bind: empty input → no results"
        positive := false
        instructionAtom := "(superpose-bind ())"
        inputBindings := []
        expectedResults := []
        expectedBindings := none
      }
    ]

/-- `assert` — evaluate expression, check if result matches True.
    On success: return unit `()`. On failure: return explicit Error atom.
    Ref: MC_Assert_Start, MC_Assert_True, MC_Assert_NotTrue. -/
def assertContract : OpRuntimeContract where
  head := "assert"
  arity := 1
  argRoles := ["expression (to evaluate and check against True)"]
  specConstructors :=
    [ "MC_Assert_Start"
    , "MC_Assert_True"
    , "MC_Assert_NotTrue"
    ]
  semanticAuthority :=
    [ "metta"                   -- evaluates the expression
    , "Matching.matchAtoms"     -- matches result against True
    , "Matching.mergeBindings"  -- merges match bindings
    , "Bindings.hasLoop"        -- filters variable loops
    ]
  determinism := .branchingTwoWay
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "result matches True: return unit atom ()"
    , "result does not match True: return (Error (assert <expr>) (<result> not True))"
    ]
  errorCases :=
    [ "assertion failure: explicit Error atom with the failing result"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "assert: True → unit"
        positive := true
        instructionAtom := "(assert True)"
        inputBindings := []
        expectedResults := ["()"]
        expectedBindings := some []
      }
    , { label := "assert: False → Error"
        positive := false
        instructionAtom := "(assert False)"
        inputBindings := []
        expectedResults := ["(Error (assert False) (False not True))"]
        expectedBindings := some []
      }
    , { label := "assert: non-boolean → Error"
        positive := false
        instructionAtom := "(assert hello)"
        inputBindings := []
        expectedResults := ["(Error (assert hello) (hello not True))"]
        expectedBindings := some []
      }
    ]

/-- `eval` — one step of evaluation in current space.
    Ref: `Spec.Eval.Minimal.CoreStepRel.eval`, metta.md "makes one step of the evaluation". -/
def evalContract : OpRuntimeContract where
  head := "eval"
  arity := 1
  argRoles := ["atom (to evaluate one step)"]
  specConstructors := ["Spec.Eval.Minimal.CoreStepRel.eval"]
  semanticAuthority :=
    [ "Spec.Eval.Minimal.RawInvocationRel"
    , "Spec.Eval.Minimal.MinimalRunRel"
    , "Spec.Type.Presentation.BindingTheory.BindingMaterializationRel"
    , "Spec.Eval.NativeEmissionRel"
    , "Spec.Eval.GroundedDispatch.bindingMode"
    , "Spec.Eval.GroundedDispatch.valueProvenance"
    ]
  determinism := .nondeterministic
  bindingsFlow := .mergeFromMatch
  resultCases :=
    [ "materialize the requested atom under the incoming bindings before invocation"
    , "atom reduces: one or more result atoms with updated bindings"
    , "producer binding mode determines whether native emissions remain raw or are materialized after merge"
    , "equation emissions are materialized under their selected output bindings"
    , "ordinary native emission: emitted function completes before the raw result is returned"
    , "producer-completed native value: raw invocation retains the value without function execution"
    , "atom is irreducible: NotReducible"
    , "empty alternatives: internal Empty sentinel; final Empty output is omitted"
    ]
  errorCases :=
    [ "runtime failure: structured Error result"
    , "resource exhaustion: incomplete execution, not an unchanged semantic answer"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "eval: symbol is irreducible"
        positive := false
        instructionAtom := "(eval x)"
        inputBindings := []
        expectedResults := ["NotReducible"]
        expectedBindings := some []
      }
    , { label := "eval: expression with equation reduces"
        positive := true
        instructionAtom := "(eval (f a))"
        inputBindings := []
        expectedResults := ["b"]
        expectedBindings := none
      }
    ]

/-- `cons-atom` — construct an expression from head and tail.
    Pure structural operation, no evaluation, no binding changes. -/
def consAtomContract : OpRuntimeContract where
  head := "cons-atom"
  arity := 2
  argRoles := ["head (atom)", "tail (expression)"]
  specConstructors := ["Spec.Eval.Minimal.CoreStepRel.consAtom"]
  semanticAuthority := []
  determinism := .deterministic
  bindingsFlow := .passthrough
  resultCases :=
    [ "always succeeds: expression with head prepended to tail elements"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "cons-atom: prepend to list"
        positive := true
        instructionAtom := "(cons-atom a (b c))"
        inputBindings := []
        expectedResults := ["(a b c)"]
        expectedBindings := some []
      }
    , { label := "cons-atom: prepend to empty"
        positive := true
        instructionAtom := "(cons-atom a ())"
        inputBindings := []
        expectedResults := ["(a)"]
        expectedBindings := some []
      }
    ]

/-- `decons-atom` — deconstruct an expression into head and tail.
    Pure structural operation. Requires a non-empty expression. -/
def deconsAtomContract : OpRuntimeContract where
  head := "decons-atom"
  arity := 1
  argRoles := ["expression (non-empty, to deconstruct)"]
  specConstructors := ["Spec.Eval.Minimal.CoreStepRel.deconsAtom"]
  semanticAuthority := []
  determinism := .deterministic
  bindingsFlow := .passthrough
  resultCases :=
    [ "non-empty expression: returns (head tail) where tail is the remaining elements"
    ]
  errorCases :=
    [ "empty expression (): undefined (no MinimalStep constructor matches)"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "decons-atom: split expression"
        positive := true
        instructionAtom := "(decons-atom (a b c))"
        inputBindings := []
        expectedResults := ["(a (b c))"]
        expectedBindings := some []
      }
    , { label := "decons-atom: singleton"
        positive := true
        instructionAtom := "(decons-atom (a))"
        inputBindings := []
        expectedResults := ["(a ())"]
        expectedBindings := some []
      }
    ]

/-- `function` / `return` — evaluate body in a loop until `(return <atom>)`.
    `function` is the loop wrapper; `return` is the exit signal.
    A noninstruction terminal without `return` produces NoReturn. Minimal
    chain can carry internal Empty as a datum; only final returned Empty is
    removed at the observation boundary. -/
def functionContract : OpRuntimeContract where
  head := "function"
  arity := 1
  argRoles := ["body (to evaluate until return)"]
  specConstructors :=
    [ "Spec.Eval.Minimal.CoreStepRel.functionReturn"
    , "Spec.Eval.Minimal.CoreStepRel.functionNoReturn"
    ]
  semanticAuthority :=
    [ "Spec.Eval.Minimal.CoreFunctionBodyRel"
    , "Spec.Type.Presentation.BindingTheory.BindingMaterializationRel"
    , "Spec.Eval.Minimal.functionTerminalResult"
    ]
  determinism := .nondeterministic
  bindingsFlow := .fromNested
  resultCases :=
    [ "materialize every finished body result under its output bindings before classifying it"
    , "an exposed embedded instruction resumes under the saved function frame"
    , "a materialized (return <atom>) unwraps and returns <atom>"
    , "body does not produce (return ...): blame the saved caller, or the terminal at the outermost boundary"
    , "body returns Empty: no user-visible answer"
    ]
  errorCases :=
    [ "NoReturn: body reached a terminal form that is not (return <atom>)"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "function: return unwraps value"
        positive := true
        instructionAtom := "(function (return ok))"
        inputBindings := []
        expectedResults := ["ok"]
        expectedBindings := some []
      }
    , { label := "function: no return → NoReturn error"
        positive := false
        instructionAtom := "(function (stuck))"
        inputBindings := []
        expectedResults := ["(Error (stuck) NoReturn)"]
        expectedBindings := some []
      }
    ]

/-- `superpose` — nondeterministic branch over expression elements.
    Unlike superpose-bind, this does NOT encode/restore bindings.
    Each element of the input expression becomes a separate alternative. -/
def superposeContract : OpRuntimeContract where
  head := "superpose"
  arity := 1
  argRoles := ["expression (elements to branch over)"]
  specConstructors :=
    [ "MC_Superpose"
    , "MC_Superpose_Empty"
    ]
  semanticAuthority := []
  determinism := .nondeterministic
  bindingsFlow := .passthrough
  resultCases :=
    [ "non-empty expression: one result per element (nondeterministic)"
    , "empty expression (): internal Empty sentinel, reported as no user-visible results"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "superpose: branch over elements"
        positive := true
        instructionAtom := "(superpose (a b c))"
        inputBindings := []
        expectedResults := ["a", "b", "c"]
        expectedBindings := none
      }
    , { label := "superpose: empty → no results"
        positive := false
        instructionAtom := "(superpose ())"
        inputBindings := []
        expectedResults := []
        expectedBindings := none
      }
    ]

/-- `context-space` — return an opaque grounded handle for the current atomspace.
    No arguments, no side effects. -/
def contextSpaceContract : OpRuntimeContract where
  head := "context-space"
  arity := 0
  argRoles := []
  specConstructors := ["Spec.Eval.Minimal.CoreStepRel.contextSpace"]
  semanticAuthority := ["Spec.Eval.Minimal.Services.contextPayload"]
  determinism := .deterministic
  bindingsFlow := .passthrough
  resultCases :=
    [ "always succeeds: opaque grounded handle for the current space"
    ]
  errorCases := []
  mutatesSpace := false
  fixtures :=
    [ { label := "context-space: empty space"
        positive := true
        instructionAtom := "(context-space)"
        inputBindings := []
        expectedResults := ["&self"]
        expectedBindings := some []
      }
    ]

/-- `call-native` — call a foreign (Rust) function with arguments.
    Spec note (minimal-metta.md lines 372-376): call-native currently cannot
    return bindings, so output bindings are the input bindings.
    The native function is dispatched via GroundedDispatch.execute. -/
def callNativeContract : OpRuntimeContract where
  head := "call-native"
  arity := 3
  argRoles := ["op (executable grounded atom)", "args (expression of arguments)"]
  specConstructors := ["Spec.Eval.Minimal.CoreStepRel.callNative"]
  semanticAuthority :=
    [ "GroundedDispatch.isExecutable"
    , "GroundedDispatch.execute"
    ]
  determinism := .nondeterministic
  bindingsFlow := .passthrough
  resultCases :=
    [ "native call succeeds: result atom from native, input bindings preserved"
    , "runtime error: Error atom"
    , "no reduce: atom returned unchanged"
    ]
  errorCases :=
    [ "GroundedResult.runtimeError: explicit error from native function"
    , "GroundedResult.incorrectArgument: wrong argument types"
    ]
  mutatesSpace := false
  fixtures :=
    [ { label := "call-native: bindings are not modified (spec limitation)"
        positive := true
        instructionAtom := "(call-native + (1 2))"
        inputBindings := [("x", "preserved")]
        expectedResults := ["3"]
        expectedBindings := some [("x", "preserved")]
      }
    ]

/-! ## Artifact Assembly -/

def heRuntimeContractArtifact : HERuntimeContractArtifact where
  dialect := "he"
  schemaVersion := 1
  contracts :=
    [ -- Core matching
      matchContract
    , unifyContract
    , switchContract
    , caseContract
    -- Binding threading
    , chainContract
    , collapseBindContract
    , superposeBindContract
    -- Control
    , assertContract
    , functionContract
    , superposeContract
    -- Evaluation entry points
    , evalContract
    -- Structural ops
    , consAtomContract
    , deconsAtomContract
    -- Runtime infrastructure
    , contextSpaceContract
    , callNativeContract
    ]

/-! ## JSON Rendering -/

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else acc.push c) ""

def jsonStr (s : String) : String := s!"\"{jsonEscape s}\""
def jsonBool (b : Bool) : String := if b then "true" else "false"
def jsonNat (n : Nat) : String := s!"{n}"

def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonStr) ++ "]"

def determinismToString : Determinism → String
  | .deterministic => "deterministic"
  | .nondeterministic => "nondeterministic"
  | .branchingTwoWay => "branchingTwoWay"

def bindingsFlowToString : BindingsFlow → String
  | .passthrough => "passthrough"
  | .mergeFromMatch => "mergeFromMatch"
  | .fromNested => "fromNested"
  | .assignVariable => "assignVariable"
  | .restoreFromCollapse => "restoreFromCollapse"
  | .encodeBindings => "encodeBindings"

private def jsonOptStrList : Option (List (String × String)) → String
  | none => "null"
  | some pairs =>
    let entries := pairs.map fun (k, v) => s!"{jsonStr k}: {jsonStr v}"
    "{" ++ String.intercalate ", " entries ++ "}"

def renderFixture (f : ConformanceFixture) : String :=
  "      {"
    ++ s!" \"label\": {jsonStr f.label}"
    ++ s!", \"positive\": {jsonBool f.positive}"
    ++ s!", \"instructionAtom\": {jsonStr f.instructionAtom}"
    ++ s!", \"expectedResults\": {jsonStrList f.expectedResults}"
    ++ " }"

def renderContract (c : OpRuntimeContract) : String :=
  let fixtureLines := String.intercalate ",\n" (c.fixtures.map renderFixture)
  "    {\n"
    ++ s!"      \"head\": {jsonStr c.head},\n"
    ++ s!"      \"arity\": {jsonNat c.arity},\n"
    ++ s!"      \"argRoles\": {jsonStrList c.argRoles},\n"
    ++ s!"      \"specConstructors\": {jsonStrList c.specConstructors},\n"
    ++ s!"      \"semanticAuthority\": {jsonStrList c.semanticAuthority},\n"
    ++ s!"      \"determinism\": {jsonStr (determinismToString c.determinism)},\n"
    ++ s!"      \"bindingsFlow\": {jsonStr (bindingsFlowToString c.bindingsFlow)},\n"
    ++ s!"      \"resultCases\": {jsonStrList c.resultCases},\n"
    ++ s!"      \"errorCases\": {jsonStrList c.errorCases},\n"
    ++ s!"      \"mutatesSpace\": {jsonBool c.mutatesSpace},\n"
    ++ s!"      \"fixtures\": [\n{fixtureLines}\n      ]\n"
    ++ "    }"

def HERuntimeContractArtifact.renderJson (a : HERuntimeContractArtifact) : String :=
  let contractLines := String.intercalate ",\n" (a.contracts.map renderContract)
  "{\n"
    ++ s!"  \"dialect\": {jsonStr a.dialect},\n"
    ++ s!"  \"schemaVersion\": {jsonNat a.schemaVersion},\n"
    ++ s!"  \"contracts\": [\n{contractLines}\n  ]\n"
    ++ "}"

def HERuntimeContractArtifact.checksumString (a : HERuntimeContractArtifact) : String :=
  MeTTailCore.Crypto.SHA256.sha256Hex a.renderJson

/-! ## Export / Check -/

def exportHeRuntimeContract (outDir : System.FilePath) : IO UInt32 := do
  let artifact := heRuntimeContractArtifact
  let jsonPath := outDir / "he.runtime_contract.json"
  let checksumPath := outDir / "he.runtime_contract.checksum"
  IO.FS.createDirAll outDir
  IO.FS.writeFile jsonPath (artifact.renderJson ++ "\n")
  IO.FS.writeFile checksumPath (artifact.checksumString ++ "\n")
  IO.println s!"exported he runtime contract to {outDir}"
  pure 0

def checkHeRuntimeContract (outDir : System.FilePath) : IO UInt32 := do
  let artifact := heRuntimeContractArtifact
  let jsonPath := outDir / "he.runtime_contract.json"
  let checksumPath := outDir / "he.runtime_contract.checksum"
  try
    let jsonText ← IO.FS.readFile jsonPath
    let checksumText ← IO.FS.readFile checksumPath
    let jsonOk := jsonText.trimAscii.toString == artifact.renderJson.trimAscii.toString
    let checksumOk := checksumText.trimAscii.toString == artifact.checksumString.trimAscii.toString
    if jsonOk && checksumOk then
      IO.println s!"[ok] he runtime contract matches at {outDir}"
      pure 0
    else
      if !jsonOk then
        IO.println s!"[drift] he runtime contract json mismatch at {jsonPath}"
      if !checksumOk then
        IO.println s!"[drift] he runtime contract checksum mismatch at {checksumPath}"
      pure 3
  catch e =>
    IO.println s!"he runtime contract check failed: {e}"
    pure 2

section Canaries
#check @heRuntimeContractArtifact
#check @exportHeRuntimeContract
#check @checkHeRuntimeContract
end Canaries

end Mettapedia.Languages.MeTTa.HE.RuntimeContract
