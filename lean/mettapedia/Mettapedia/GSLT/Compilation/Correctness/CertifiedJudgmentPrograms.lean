module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentInstallation
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInference
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Operational images of the three attestation theories

The rewriting language and inference blocks in a snapshot come from a
single issuance. The original source and its application are retained
in the dependent module value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax
open Judgments (Blocks)
open ModuleGrammar
open AuthoredCompilation (declarations selections Declaration)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

structure Snapshot where
  blocks : List Blocks
  program : LanguageDef.Source

def Snapshot.family (s : Snapshot) : Family :=
  ⟨s.blocks.flatMap Blocks.declarations,s.blocks.flatMap Blocks.inferences,native .empty s.program []⟩

def launch (t : Data) : Option Snapshot :=
  let ctx := (t.2.flatMap Blocks.declarations).map fun d => LogicRelationDecl.mk d.name (d.inputs ++ d.outputs)
  let ds := (declarations (selections [.source ctx]) t.1).filter (fun d =>
    d.installation.receiver.relations == ctx)
  ds.head?.map fun d => ⟨t.2,d.language⟩

def snapshot {input : Files String} {q : Request} (a : ModuleAt input q) : Snapshot :=
  ⟨a.family.family.contents,a.definition⟩

theorem project {input : Files String} {p : Reader.Parse} (q : Request)
    {t : Files Atom} (hit : Notation.reader.fileTrees input p = some t) :
    (verify input q p).head?.map snapshot =
      ((CertifiedStages.read q t).map viewOf).bind launch := by
  unfold verify
  split <;> rename_i eq
  · rw [hit] at eq
    contradiction
  obtain rfl := Option.some.inj (hit.symm.trans eq)
  split <;> rename_i eq
  · rw [eq]; rfl
  · rename_i s
    conv_rhs => rw [eq,Option.map_some,Option.bind_some]
    rw [List.head?_map,Option.map_map]
    let display := fun d : Declaration => Snapshot.mk s.family.contents d.language
    change Option.map (display ∘ Subtype.val) (installs direct s).attach.head? =
      Option.map display (installs direct s).head?
    rw [← Option.map_map,← List.head?_map,List.attach_map_subtype_val]

inductive Phase where
  | start | later | grown
  deriving DecidableEq, Repr

namespace Phase

def title : Phase → String
  | .start => "Start"
  | .later => "Later"
  | .grown => "Grown"

def blocks : Phase → List Blocks
  | .start => startBlocks "A"
  | .later => startBlocks "C" ++ more
  | .grown => startBlocks "C" ++ more ++ extra

def image (i : Phase) := (shape i.title i.blocks).bind launch

theorem projected (i : Phase) : (entry i.title).map snapshot = i.image := by
  rw [entry,project _ parsed]
  change ((selected i.title).map viewOf).bind launch = _
  cases i with
  | start => exact congrArg (·.bind launch) start_valid
  | later => exact congrArg (·.bind launch) later_valid
  | grown => exact congrArg (·.bind launch) grown_valid

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem installed (i : Phase) : i.image.isSome = true := by
  cases i <;> kernel_reflexivity

end

def stage (i : Phase) : ModuleAt files (request i.title) :=
  (entry i.title).get (by rw [← Option.isSome_map (f := snapshot),projected,installed])

theorem issued (i : Phase) : entry i.title = some i.stage := (Option.some_get _).symm

theorem snapshot_eq (i : Phase) : i.image = some (snapshot i.stage) := by
  rw [← projected,issued,Option.map_some]

theorem blocks_eq (i : Phase) : i.stage.family.family.contents = i.blocks := by
  have observed := i.snapshot_eq
  unfold image shape at observed
  obtain ⟨data,seen,read⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp read
  exact (congrArg Snapshot.blocks same).symm

end Phase

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
