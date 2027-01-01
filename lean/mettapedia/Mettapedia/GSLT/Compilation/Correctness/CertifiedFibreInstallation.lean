module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedFibreReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveTransport
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The two installed bag judgments and their primitive sites
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open Judgments (Blocks)
open ModuleGrammar
open CertifiedStages.Reduction
open Example (selectAt select_data viewOf validate launch snapshot)

def T := TypeExpr.base "T"
def constant (k : String) := Pattern.apply k []
def A := constant "A"
def B := constant "B"
def C := constant "C"

def done := constant "Done"
def bag (x y : Pattern) := Pattern.apply "Bag" [.collection .hashBag [x,y] none]

def basis (label : String) (term other : Pattern) : Judgments.Inference :=
  ⟨label,[],[.proving .path T T term done],⟨"mark",[bag term other]⟩⟩

inductive Phase where
  | source | receiver
  deriving DecidableEq

namespace Phase

def title : Phase → String
  | .source => "Source"
  | .receiver => "Receiver"

def value : Phase → Nat → Pattern
  | .source,0 => A
  | .source,_ => B
  | .receiver,_ => C

def blocks (i : Phase) : List Blocks :=
  [{declarations := [⟨"mark",[T],[],.ordinary⟩]},
   {inferences := [basis "First" (i.value 0) (i.value 0),basis "Second" (i.value 1) (i.value 1),
     basis "Third" (i.value 0) (i.value 1),basis "Fourth" (i.value 1) (i.value 0)]}]

variable (i : Phase)

def docs := (Proofs.decode trees).map (choose (request i.title))
def language := i.docs.bind fun d => Entry.choose (Proofs.modules d) .nominal
def target := i.language.map fun e => (e,i.blocks)
def selected := CertifiedStages.read (request i.title) trees

theorem validated : i.selected.map viewOf =
    (i.docs.bind (selectAt inferInstance)).bind validate := by
  unfold selected CertifiedStages.read assemble docs
  cases Proofs.decode trees with
  | none => rfl
  | some d => exact select_data _

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem declarations : i.docs.bind (selectAt inferInstance) = i.target := by
  unfold selectAt Owned.instActionBlocks Lexical.statements Lexical.inference Lexical.occurrences
  rw [resolve_eq 1,uses_eq 1]
  cases i <;> kernel_reflexivity

theorem data : i.selected.map viewOf = i.target := by
  rw [validated,declarations]
  unfold validate JudgmentFormation.read JudgmentFormation.readAt
    JudgmentFormation.choose JudgmentFormation.options JudgmentFormation.determined JudgmentViews.alternatives
    JudgmentFormation.inference JudgmentFormation.written ParametricDeclarations.rule
  rw [view_eq 1,hypothesis_eq 1,convert_eq 1]
  cases i <;> kernel_reflexivity

def image := i.target.bind launch

theorem installed : i.image.isSome = true := by cases i <;> kernel_reflexivity

end

theorem observed : (entry i.title).map snapshot = i.image := by
  rw [entry,Example.project _ parsed]
  exact congrArg (·.bind launch) i.data

def stage : ModuleAt files (request i.title) :=
  (entry i.title).get (by rw [← Option.isSome_map (f := snapshot),observed,installed])

theorem issued : (verify files (request i.title) parse).head? = some i.stage := (Option.some_get _).symm

theorem exposed : i.image = some (snapshot i.stage) := by
  rw [← observed,entry,issued,Option.map_some]

theorem selected_blocks : i.stage.family.family.contents = i.blocks := by
  have observed := i.exposed
  unfold image target at observed
  obtain ⟨input,h,read⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp read
  exact congrArg Example.Snapshot.blocks eq.symm

def setup (l : LanguageDef.Source) : Steps :=
  ⟨i.blocks.flatMap Blocks.declarations,i.blocks.flatMap Blocks.inferences,.empty,l,.presentation⟩

theorem setup_eq : selectedSteps i.stage .empty = i.setup i.stage.definition := by
  unfold selectedSteps FormationLaws.declarations ModuleGrammar.Proofs.Assembly.inferences
  rw [selected_blocks]
  rfl

end Phase

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags
