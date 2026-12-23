module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceReduction
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentReplay
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The judgments selected by the three written applications

The declarations and hypotheses displayed here are checked against
the grammar-driven decoder, including each separate proof block.
The replacement term action is then reduced on the whole block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax
open Judgments (Call Blocks)
open SignatureInterpretation
open ModuleGrammar
open CertifiedStages.Reduction

def T := TypeExpr.base "T"
def constant (name : String) := Pattern.apply name []
def mark (x : Pattern) : Call := ⟨"mark",[x]⟩
def fact (name op : String) : Judgments.Inference := ⟨name,[],[],mark (constant op)⟩

def binary (name conclusion : String) : Judgments.Inference :=
  let global := mark (.fvar "z")
  let localCall := mark (.fvar "h")
  Judgments.Inference.mk name [("z",T)] [.call global,.fresh "h" T
    [.assuming localCall [.assuming localCall [.call localCall]]],.call global]
    ⟨conclusion,[.fvar "z"]⟩

def startBlocks (x : String) : List Blocks :=
  [{declarations := [⟨"mark",[T],[],.ordinary⟩,⟨"valid",[T],[],.ordinary⟩]},
   {inferences := [fact "First" x,fact "Again" x,binary "Both" "valid"]}]

def more : List Blocks :=
  [{declarations := [⟨"accepted",[T],[],.ordinary⟩]}, {inferences := [binary "Apply" "accepted"]}]

def extra : List Blocks := [{inferences := [fact "Extra" "C"]}]

def old : GrammarRule where
  label := "A"
  params := []
  category := "T"
  syntaxPattern := [.terminal "a"]

def renamed : GrammarRule where
  label := "C"
  params := []
  category := "T"
  syntaxPattern := [.terminal "c"]

def plan := (buildReplacementPlan old renamed).get (by decide +kernel)

def changed : List Blocks := (startBlocks "A").map
  (Mettapedia.GSLT.LanguageDef.ModuleSource.Change.replaceTerm plan).statements

def chosen (name : String) := (Proofs.decode trees).map (choose (request name))

def language (name : String) := (chosen name).bind fun docs =>
  Entry.choose (Proofs.modules docs) .nominal

def selectAt (action : Owned.Action Blocks) (docs : Files Proofs.Authored) :
    Option (Entry × List Blocks) := do
  guard (docs.library.map Prod.fst).Nodup
  let e ← Entry.choose (Proofs.modules docs) .nominal
  let family ← (@Owned.select Blocks action _ docs.library docs.main e.value).toOption
  return (e,@Owned.Family.contents Blocks action family)

def selection (name : String) := (chosen name).bind (selectAt inferInstance)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem start_blocks : selection "Start" =
    (language "Start").map (fun e => (e,startBlocks "A")) := by
  unfold selection selectAt Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq 4,uses_eq 4]
  kernel_reflexivity

theorem change_blocks : changed = startBlocks "C" := by
  unfold changed Mettapedia.GSLT.LanguageDef.ModuleSource.Change.statements
    Mettapedia.GSLT.LanguageDef.ModuleSource.Change.inference
    Mettapedia.GSLT.LanguageDef.ModuleSource.Change.replaceTerm
  rw [move_eq 4,change_eq plan 2]
  kernel_reflexivity

theorem later_blocks : selection "Later" =
    (language "Later").map (fun e => (e,startBlocks "C" ++ more)) := by
  rw [← change_blocks]
  unfold selection selectAt Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq 4,uses_eq 4]
  kernel_reflexivity

theorem grown_blocks : selection "Grown" =
    (language "Grown").map (fun e => (e,startBlocks "C" ++ more ++ extra)) := by
  rw [← change_blocks]
  unfold selection selectAt Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq 4,uses_eq 4]
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
