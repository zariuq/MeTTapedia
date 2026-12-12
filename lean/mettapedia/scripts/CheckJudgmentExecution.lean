import scripts.CheckJudgmentSources
import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch

/-!
Run after compiling scripts.CheckJudgmentSources, with CETTA_ROOT set
to the CeTTa checkout. Read the actual grammar trees, run the decoded
inferences as calls, and report the tree in source declaration order.
The companion CeTTa check reads this output with --lean-output.
-/

set_option autoImplicit false

namespace CheckJudgmentExecution

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalSearch
open Mettapedia.GSLT.Compilation.Correctness
open CheckJudgmentSources

abbrev Proof (rules : List Inference) :=
  JudgmentCalls.Tree (InferenceSearch.source model leanDecls rules)

mutual
def record (rules : List Inference) : Proof rules → String
  | .node _ (.inl pos) _ => s!"(assumption {pos.idx + 1})"
  | .node _ (.inr ⟨index,_⟩) children =>
      s!"({index.val} {(rules.get index).name}{records rules children})"
termination_by structural tree => tree

def records (rules : List Inference) : List (Proof rules) → String
  | [] => ""
  | tree :: rest => " " ++ record rules tree ++ records rules rest
termination_by structural ts => ts
end

def readBlock (root : System.FilePath) (file name : String) : IO Evidence := do
  let tree ← readTree root ("../../metta/gslt/module/" ++ file ++ ".module")
  let (_,blocks) ← IO.ofExcept (document tree)
  let some data := blocks.lookup name | throw (IO.userError s!"missing {file}.{name}")
  return data

def proofs (rules : List Inference) (goal : LJ) : List String :=
  (answers leanDecls rules (fun _ _ r => Examples.assignments r.context) 3
    ⟨(0 : ℕ),[],goal⟩).map (record rules)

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
  IO.println s!"identity {identity}"
  unless (proofs core.inferences Examples.identityGoal).isEmpty do
    throw (IO.userError "identity used an unavailable level fact")
  unless (proofs rules (lookupJ (.bvar 0) (.sort .zero))).isEmpty do
    throw (IO.userError "the local assumption escaped")
  unless (proofs rules (levelJ .zero (.succ .zero))).isEmpty do
    throw (IO.userError "derived a different level")

#eval execute

end CheckJudgmentExecution
