module

public import Mettapedia.Validation.GSLT.AuthoredMotion
public import Mettapedia.Validation.GSLT.FormationActions
public import Mettapedia.Validation.GSLT.DependentJudgments
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentRequests
public import Mettapedia.GSLT.Compilation.Correctness.FormationActionSearch
public import Mettapedia.GSLT.Compilation.Correctness.PureTypeExtension

/-!
# The three authored formation profiles

The selected application supplies the sort axioms and product triples.
The common rule language and its applications come from the input
modules. The partial extension permits polymorphic terms before the
full extension also admits operators over types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)

inductive Layer where
  | lf
  | polymorphic
  | coc
  deriving DecidableEq, Repr

namespace Layer

def name : Layer → String
  | .lf => "LF"
  | .polymorphic => "Polymorphic"
  | .coc => "CoC"

def profile : Layer → Profile
  | .lf => LanguageDef.LFProfile.standardLF
  | .polymorphic => {LanguageDef.LFProfile.standardLF with
      products := LanguageDef.LFProfile.standardLF.products ++ [Dedukti.kindTypeType]}
  | .coc => Dedukti.constructions

def select (p : Layer) (files : Files Atom) : Decode (Files Atom) := do
  return ⟨files.library,← AuthoredMotion.selectEntry files.main "CoC" p.name⟩

end Layer

def layers := [Layer.lf,.polymorphic,.coc]

def level : Srt → Pattern
  | .type => .apply "Type" []
  | .kind => .apply "Kind" []

def sort (s : Srt) := Pattern.apply "Sort" [level s]
def axiomAt (s t : Srt) : Judgments.Call := ⟨"sortAxiom",[level s,level t]⟩
def product (p : ProductRule) : Judgments.Call :=
  ⟨"productSort",[level p.domain,level p.codomain,level p.result]⟩

/-- All product declarations are ground facts. Checking this shape
also excludes a more general inference at the same head. -/
def facts (P : Stage) (name : String) : List (List String × List Judgments.Premise × Judgments.Call) :=
  (P.original.filter fun r => r.conclusion.head == name).map fun r =>
    (r.context.map Prod.fst,r.premises,r.conclusion)

def inventory (P : Stage) (p : Layer) : Bool :=
  let axioms := [Srt.type,.kind].filterMap fun s =>
    (p.profile.sortAxiom s).map (fun t => ([],[],axiomAt s t))
  let triples := p.profile.products.map (fun x => ([],[],product x))
  facts P "sortAxiom" == axioms && facts P "productSort" == triples

structure Snapshot where
  files : Files Atom
  shared : SharedJudgments.Reading files
  stage : Stage
  issued : ModuleGrammar.Proofs.decode files = some stage.program.input.files

theorem prepared_files {docs : Files ModuleGrammar.Proofs.Authored} {p : FormationLaws.Program}
    (seen : FormationLaws.prepare docs = .ok p) : p.input.files = docs := by
  obtain ⟨s,read,done⟩ := ModuleGrammar.Proofs.linked seen
  have issued : p.input = s := by
    unfold FormationLaws.compile at done
    repeat' first | contradiction | split at done
    cases done
    rfl
  rw [issued]
  unfold FormationLaws.source at read
  repeat' first | contradiction | split at read
  cases read
  rfl

def load (files : Files Atom) (p : Layer) : Decode Snapshot := do
  let input ← p.select files
  let r ← SharedJudgments.read input
  match read : ModuleGrammar.Proofs.decode input with
  | none => throw s!"cannot read the ordinary declarations of {p.name}"
  | some docs =>
    let ⟨program,ok⟩ ← Compilation.Correctness.DependentJudgments.Guards.known (FormationLaws.prepare docs)
    if exactView : program.unchanged then
      return ⟨input,r,Stage.ofLiteral program exactView,read.trans (congrArg some (prepared_files ok).symm)⟩
    else throw s!"the selected operands moved in {p.name}"

end Mettapedia.Validation.GSLT.FormationProfiles
