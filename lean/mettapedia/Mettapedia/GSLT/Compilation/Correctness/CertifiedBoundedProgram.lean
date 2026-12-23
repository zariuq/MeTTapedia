module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceSteps
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Installing the bounded test and its judgment

A single parse owns the rule that consults the environment and
the inference that checks the transition it supports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open Judgments (Blocks)
open ModuleGrammar
open CertifiedStages.Reduction
open Example (selectAt select_data viewOf validate launch snapshot)

def T := TypeExpr.base "T"
def triple (x y t : Pattern) := Pattern.apply "Triple" [x,y,t]
def yes := Pattern.apply "Yes" []

def rule : RewriteRule :=
  ⟨"Ask",[("x",T)],[.relationQuery "known" [.fvar "x"]],.fvar "x",yes,none⟩

def row : Judgments.Inference :=
  ⟨"Accept",[("x",T),("y",T),("t",T)],
    [.proving (.holds .step) T T (triple (.fvar "x") (.fvar "y") (.fvar "t")) yes],
    ⟨"accepted",[.fvar "x",.fvar "y"]⟩⟩

def headers : List Judgments.Declaration :=
  [⟨"known",[T],[],.ordinary⟩,⟨"accepted",[T,T],[],.ordinary⟩]

def blocks : List Blocks := [{declarations := headers},{inferences := [row]}]

def language := (Proofs.decode trees).bind fun docs => Entry.choose (Proofs.modules docs) .nominal

def target := language.map fun e => (e,blocks)

theorem validated : (CertifiedStages.read none trees).map viewOf =
    ((Proofs.decode trees).bind (selectAt inferInstance)).bind validate := by
  unfold CertifiedStages.read assemble
  cases Proofs.decode trees with
  | none => rfl
  | some docs => exact select_data _

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem selected : (Proofs.decode trees).bind (selectAt inferInstance) = target := by
  unfold selectAt Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq 1,uses_eq 1]
  kernel_reflexivity

theorem data : (CertifiedStages.read none trees).map viewOf = target := by
  rw [validated,selected]
  unfold validate JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq 1,hypothesis_eq 1,convert_eq 1]
  kernel_reflexivity

def image := target.bind launch

theorem installed : image.isSome = true := by kernel_reflexivity

theorem rewrites : image.map (fun x => x.program.rewrites) = some [rule] := by kernel_reflexivity

end

theorem observed : entry.map snapshot = image := by
  rw [entry,Example.project none parsed,data]
  rfl

def stage : ModuleAt files none :=
  entry.get (by rw [← Option.isSome_map (f := snapshot),observed,installed])

theorem issued : (verify files none parse).head? = some stage := (Option.some_get _).symm

theorem exposed : image = some (snapshot stage) := by
  rw [← observed,entry,issued,Option.map_some]

theorem selected_blocks : stage.family.family.contents = blocks := by
  have observed := exposed
  unfold image target at observed
  obtain ⟨input,h,read⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp read
  exact congrArg Example.Snapshot.blocks eq.symm

theorem selected_rules : stage.definition.rewrites = [rule] := by
  have h := rewrites
  rw [exposed,Option.map_some,Option.some.injEq] at h
  exact h

def problem (env : Engine.RelationEnv) : Steps :=
  ⟨headers,[row],env,stage.definition,.presentation⟩

theorem problem_eq (env : Engine.RelationEnv) :
    selectedSteps stage env = problem env := by
  unfold selectedSteps FormationLaws.declarations ModuleGrammar.Proofs.Assembly.inferences
  rw [selected_blocks]
  rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
