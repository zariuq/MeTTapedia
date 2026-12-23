import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch

/-!
Set CETTA_ROOT to the CeTTa checkout and optionally CETTA_BIN to
the executable used for the comparison. Read the grammar trees,
run the decoded inferences as calls, and report the ordered
proof trees for the same finite assignment choices as the interpreter.
The companion CeTTa check also accepts saved output via --lean-output.
-/

set_option autoImplicit false

namespace CheckJudgmentExecution

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch
open Mettapedia.GSLT.Compilation.Correctness
open CheckJudgmentSources

open Mettapedia.Logic.TierZero.Adequacy.LeanLogicSearch
  (sourceRules callSignature Hints trees)
open Mettapedia.TypeTheory.JudgmentDerivation (Signature)
open Lean4Lean

variable {S : Signature.{0}} (label : ∀ j, S.Rule j → String)

mutual
def record : JudgmentCalls.Tree S → String
  | .node j r children => s!"({label j r}{records children})"
termination_by structural tree => tree

def records : List (JudgmentCalls.Tree S) → String
  | [] => ""
  | tree :: rest => " " ++ record tree ++ records rest
termination_by structural ts => ts
end

def fixtureLabel (rules : List Inference) :
    ∀ j, (InferenceSearch.source model leanDecls rules).Rule j → String
  | _, .inl pos => s!"assumption {pos.idx + 1}"
  | _, .inr ⟨index,_⟩ => s!"{index.val} {(rules.get index).name}"

/-- For the identity comparison the only external operation is the
well-formed level comparison 0 ≈ 0. Relate that operation to the actual
fixture at its declared position. Any other operation is a mismatch. -/
def coreLabel (levelIndex : Nat) :
    ∀ j, (callSignature VEnv.empty 0 sourceRules).Rule j → String
  | _, .inl pos => s!"assumption {pos.idx + 1}"
  | _, .inr ⟨.inl i,_⟩ => s!"{i.val} {(sourceRules.get i).name}"
  | _, .inr ⟨.inr .level,⟨(.zero,.zero),_⟩⟩ => s!"{levelIndex} LevelZero"
  | _, .inr ⟨.inr _,_⟩ => "unexpected environment call"

local instance : DecidablePred VEnv.empty.defeqs := fun _ => isFalse id

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Assign)

/-- The goal already supplies a direct base-sort operand of the
conclusion. Proposal lists for the remaining arguments retain their
usual order. All proposed instances still pass the ordinary checker. -/
def operands (extra : List VExpr) (columns : List (Pattern × LVal)) : List (String × TypeExpr) → List (Assign LVal)
  | [] => [fun _ => none]
  | (x,t) :: rest =>
    let tail := operands extra columns rest
    let values : List (Nat × LVal) := match t, columns.lookup (.fvar x) with
      | .base _, some v => [(0,v)]
      | .base "Expr", none => extra.map (fun v => (0,LVal.expr v)) ++ Examples.small t
      | _, _ => Examples.small t
    values.flatMap fun v => tail.map fun a y => if y = x then some v else a y

/-- When a relation returns its second argument, the first argument
can itself be a proposed intermediate of a composition. -/
def proposals (reuse : Bool) : InferenceSearch.Propose model leanDecls :=
  fun _ goal r =>
    let direct := r.conclusion.args.all fun | .fvar _ => true | _ => false
    let extra := match goal.concl.2.head? with
      | some (.expr v) => if reuse && direct then [v] else []
      | _ => []
    operands extra (r.conclusion.args.zip goal.concl.2) r.context

def coreProofs (levelIndex : Nat) (height := 3) (reuse := false) : List String :=
  let closed : Mettapedia.Logic.TierZero.Adequacy.LeanCore.EnvClosed VEnv.empty :=
    ⟨fun _ _ h => (nomatch h), fun _ h => False.elim h⟩
  let hints : Hints := { assignments := proposals reuse }
  (trees closed 0 hints height ⟨(0 : ℕ),[],Examples.identityGoal⟩).map
    (record (S := callSignature VEnv.empty 0 sourceRules) (coreLabel levelIndex))

def readBlock (root : System.FilePath) (file name : String) : IO Evidence := do
  let tree ← readTree root ("../../metta/gslt/module/" ++ file ++ ".module")
  let (_,blocks) ← IO.ofExcept (document tree)
  let some data := blocks.lookup name | throw (IO.userError s!"missing {file}.{name}")
  return data

def proofs (rules : List Inference) (goal : LJ) (height := 3) (reuse := false) : List String :=
  (answers leanDecls rules (proposals reuse) height
    ⟨(0 : ℕ),[],goal⟩).map
    (record (S := InferenceSearch.source model leanDecls rules) (fixtureLabel rules))

def execute : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let core ← readBlock root "LeanLogic" "Lean"
  let extra ← readBlock root "LeanLogicFixtures" "Environment"
  unless core.declarations = leanDecls ∧ core.inferences = leanRows do
    throw (IO.userError "different Lean base declarations")
  let rules := core.inferences ++ extra.inferences
  let trees := proofs rules Examples.identityGoal
  let [identity] := trees.eraseDups
    | throw (IO.userError s!"expected a unique ordered identity tree, found {trees.take 4}")
  let some levelIndex := rules.findIdx? (· == Examples.levelZero)
    | throw (IO.userError "missing LevelZero rule")
  unless (coreProofs levelIndex).eraseDups == [identity] do
    throw (IO.userError "the file command and the grammar-driven search returned different proof trees")
  IO.println s!"identity {identity}"
  -- At height four the assignment supply matters. Under this supply,
  -- both the parsed and the intrinsic rules must give the same trees.
  let fourth := (proofs rules Examples.identityGoal 4).eraseDups
  let nativeFourth := (coreProofs levelIndex 4).eraseDups
  unless fourth.length == 13 && nativeFourth.length == fourth.length &&
         fourth.all nativeFourth.contains do
    throw (IO.userError s!"different identity families at rank 4: {fourth} and {nativeFourth}")
  for tree in fourth do
    IO.println s!"identity4 {tree}"
  let combined := (proofs rules Examples.identityGoal 4 true).eraseDups
  let nativeCombined := (coreProofs levelIndex 4 true).eraseDups
  unless combined.length == 14 && nativeCombined.length == combined.length &&
         combined.all nativeCombined.contains && fourth.all combined.contains do
    throw (IO.userError "the intermediate returned by the one-input projection was lost")
  for tree in combined do
    IO.println s!"identity4_union {tree}"
  unless (proofs core.inferences Examples.identityGoal).isEmpty do
    throw (IO.userError "identity used an unavailable level fact")
  unless (proofs rules (lookupJ (.bvar 0) (.sort .zero))).isEmpty do
    throw (IO.userError "the local assumption escaped")
  unless (proofs rules (levelJ .zero (.succ .zero))).isEmpty do
    throw (IO.userError "derived a different level")

#eval execute

end CheckJudgmentExecution
