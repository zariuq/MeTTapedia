module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTypedReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveTransport
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Installed source of the three typed rows
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open Judgments (Blocks)
open ModuleGrammar
open CertifiedStages.Reduction
open Example (selectAt select_data viewOf validate launch snapshot)

def T := TypeExpr.base "Nat"
def zero := Pattern.apply "Zero" []
def one := Pattern.apply "Succ" [zero]
def ask (x : Pattern) := Pattern.apply "Return" [x]

def rule : RewriteRule :=
  ⟨"Give",[("x",T)],[],ask (.fvar "x"),.fvar "x",none⟩

def row (label : String) (x : Pattern) : Judgments.Inference :=
  ⟨label,[],[.proving .path T T (ask x) x],⟨"mark",[x]⟩⟩

def headers : List Judgments.Declaration := [⟨"mark",[T],[],.ordinary⟩]
def rules := [row "First" zero,row "Next" one,row "Again" zero]
def blocks : List Blocks := [{declarations := headers},{inferences := rules}]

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

def setup : Steps := ⟨headers,rules,.empty,stage.definition,.presentation⟩

theorem setup_eq : selectedSteps stage .empty = setup := by
  unfold selectedSteps FormationLaws.declarations ModuleGrammar.Proofs.Assembly.inferences
  rw [selected_blocks]
  rfl

def chain (x : Pattern) : Paths.Chain ReferenceStep.Witness :=
  [((T,ask x),.rule 0 [("x",x)] [],(T,x))]

def offers : Paths.Mode.Offers .presentation := ([],[],[chain zero,chain one])
def catalog := install stage .empty .presentation offers

def record (slot path : Nat) (x : Pattern) : Record .presentation :=
  ⟨.rule slot [] [], [(([],slot,0,.path,0,(T,ask x),(T,x)),.path path (chain x))]⟩

def batch := [record 0 0 zero,record 1 1 one,record 2 0 zero]

def written : List (Row .presentation) :=
  [((⟨"mark",[zero]⟩,record 0 0 zero),0),((⟨"mark",[one]⟩,record 1 1 one),1),
   ((⟨"mark",[zero]⟩,record 2 0 zero),2)]

def materialize (s : Steps) : List (Row .presentation) :=
  (Catalog.mk {s with mode := .presentation} offers).rows batch

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem published : catalog.rows batch = written := by
  change materialize (selectedSteps stage .empty) = written
  rw [setup_eq]
  have observed : image.map (fun x =>
      materialize ⟨headers,rules,.empty,x.program,.presentation⟩) = some written := by
    kernel_reflexivity
  rw [exposed,Option.map_some,Option.some.injEq] at observed
  exact observed

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
