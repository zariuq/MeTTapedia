/-
Fixture agreement of the two `.module` readers: CeTTa's parse of each upstream example with the grammar
`module/module_v1.cf`, decoded by `ModuleSource.LbnfDecode`, is the data that `#module_file`
reads in Lean. Run by `check_module_reader.sh`, which writes CeTTa's parses first.
Every malformed packet or disagreement fails the process. This fixture check
does not certify completeness of a packed parse forest.
-/
import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
import Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../lean/mettapedia/artifacts/upstream-authoring-20261008/UnivAlg.module"
#module_file "../../../lean/mettapedia/artifacts/upstream-authoring-20261008/Rholang.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/RegexCore.module"
#module_file "../module/godelclaw/RetryWake.module"
#module_file "../module/godelclaw/StreamEvents.module"
#module_file "../module/godelclaw/ToolCalls.module"
#module_file "../module/godelclaw/ComponentAPI.module"
#module_file "../module/godelclaw/AccessPolicy.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Aliased.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/AmbientComm.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/AmbientNu.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/CCS.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/CCSRec.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/CCSRep.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Coins.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Counting.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Courier.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Crashing.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/FullLambda.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Halting.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Lambda.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Levels.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Peano.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Petri.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Pi.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/PiParallel.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Rho.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Spinner.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/TinyML.module"
#module_file "../../../lean/mettapedia/artifacts/oslf-languages/Wrapped.module"
#module_file "../module/controls/Spellings.module"
#module_file "../module/controls/QuotedVariables.module"
#module_file "../module/controls/DelimitedLabels.module"
#module_file "../module/controls/ScopedPremises.module"
#module_file "IdentifierSpellings.module"
#module_file "../module/KernelPrim.module"
#module_file "../module/LeanModuleScope.module"
#module_file "../module/LeanModulePhase.module"
#module_file "../module/LeanImportPath.module"

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
#judgment_module_file "../examples/BinderNotation.module"
#judgment_module_file "BinderExpansion.module"

-- Distinct files go through independent syntax expansions and retain
-- every binder name, occurrence argument, premise and conclusion.
theorem binder_notation_expansion : BinderNotation.judgments = BinderExpansion.judgments := by
  decide +kernel

-- A quoted sign reads like the built-in ones, also between two variables,
-- where x "sign" y could be an application of x. An undeclared sign is refused.
open Lean Elab Command in
unsafe def quotedNotation : CommandElabM Unit := do
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let source ← IO.FS.readFile (folder / "../examples/BinderNotation.module")
  let quoted := (source.replace "≡" "\"has equal value\"").replace "∈" "\":::\""
  let (_, blocks) ← Commands.readJudgmentText quoted
  unless blocks = BinderExpansion.judgments do throwError "a quoted sign changed the judgments"
  let unknown := quoted.replace "x \":::\" A |-" "x \"in\" A |-"
  let refused ← try discard <| Commands.readJudgmentText unknown; pure false catch _ => pure true
  unless unknown != quoted && refused do throwError "an undeclared sign was accepted"

#eval quotedNotation

#guard Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation.source ==
  include_str "../module/module_v1.cf"
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

namespace JudgmentScope
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Decode.Controls
open Mettapedia.OSLF.MeTTaIL.CoreReduction (Applications)

-- A fresh variable shadows an outer body name in both parts of the premise.
def fact : Atom := judgment "lookup" [applyFormal "x" [var "a"], var "A"]
def body : Atom := listOf [nodeOf "JPCall" [judgment "eq" [applyFormal "x" [var "a"], var "a", var "A"]]]
def short : Atom := nodeOf "JPFreshWith" [ident "fresh",ident "x",base "Expr",ident "with",fact,body]
def long : Atom := nodeOf "JPFresh" [ident "fresh",ident "x",base "Expr",
    listOf [nodeOf "JPWith" [ident "with", fact,body]]]
def outer : Applications := {bodies := ["x"]}
def read (t : Atom) := ParametricDecode.hypothesis [] outer t
#guard (ParametricDecode.callAt outer fact).toOption.isNone
#guard (read long).toOption.isSome
#guard (Judgments.Notation.lower [] short >>= read).toOption.isSome

def binder (kw use : String) : Atom :=
  nodeOf "JPFreshWith" [ident kw, ident "x", base "Expr", ident use,
    judgment "lookup" [var "x", var "A"],
    listOf [nodeOf "JPCall" [judgment "eq" [var "x", var "x", var "A"]]]]
def decode (kw use : String) := Judgments.Notation.lower [] (binder kw use) >>= Judgments.Decode.premise
#guard decodes (decode "fresh" "with") Judgments.Controls.binderPremise
#guard refuses (decode "frsh" "with") "a binder premise begins with fresh, found frsh"
#guard refuses (decode "fresh" "wth") "an assumption premise begins with with, found wth"
end JudgmentScope

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Engine in
#guard (DelimitedLabels.language.toOption.map fun language =>
  let z : Pattern := .apply "Zero" []
  (rewriteStepWithPremises language (.apply "a:b" [z])).contains z &&
    (rewriteStepWithPremises language (.apply "a" [z])).isEmpty) == some true

#guard stripBlockComments "left{- outer {- inner -} -}right" == "left right"
#guard stripBlockComments "«a{-b»" == "«a{-b»"
#guard stripBlockComments "--{-line\nnext" == "--{-line\nnext"
#guard stripBlockComments "x′ ? {- y′ -} \"y′\" «z′» '′'" == "«x′» ?   \"y′\" «z′» '′'"
#guard stripBlockComments "a?[B]\nTerm![bare]" == "a ?[B]\nTerm ![bare]"

open Mettapedia.OSLF.MeTTaIL.Syntax in
#guard (ScopedPremiseReader.language.toOption.bind fun language =>
  (language.rewrites.find? (·.name == "ReadNested")).map (·.premises)) == some
    [.scopedStep ⟨[.base "Key"],.base "Term",.apply "Keep" [.lambda (some "z") (.apply "Touch" [.bvar 0])],
      .fvar "next"⟩]

def readings : List (String × ModuleData) := [("UnivAlg", UnivAlg.module), ("Rholang", Rholang.module),
    ("RegexCore", RegexCore.module), ("RetryWake", GodelClawRetryWake.module),
    ("StreamEvents", StreamEvents.module), ("ToolCalls", ToolCalls.module),
    ("ComponentAPI", ComponentAPI.module), ("AccessPolicy", GodelClawAccessPolicy.module),
    ("Aliased", AliasedAsWritten.module),
    ("AmbientComm", MobileAmbientsComm.module),
    ("AmbientNu", MobileAmbientsNu.module),
    ("CCS", CCS.module),
    ("CCSRec", CCSRec.module),
    ("CCSRep", CCSRep.module),
    ("Coins", Coins.module),
    ("Counting", Counting.module),
    ("Courier", Courier.module),
    ("Crashing", Crashing.module),
    ("FullLambda", FullLambda.module),
    ("Halting", Halting.module),
    ("Lambda", LambdaCalc.module),
    ("Levels", Levels.module),
    ("Peano", LambdaPiModulo.module),
    ("Petri", Petri.module),
    ("Pi", PiCalc.module),
    ("PiParallel", PiParallelFragment.module),
    ("Rho", RhoCalc.module),
    ("Spinner", Spinner.module),
    ("TinyML", TinyML.module),
    ("Wrapped", WrappedAsWritten.module),
    ("Spellings", Spellings.module),
    ("QuotedVariables", QuotedVariables.module),
    ("DelimitedLabels", DelimitedLabels.module),
    ("ScopedPremises", ScopedPremiseReader.module),
    ("IdentifierSpellings", IdentifierSpellings.module),
    ("KernelPrim", KernelPrim.module),
    ("LeanModuleScope", LeanModuleScope.module),
    ("LeanModulePhase", LeanModulePhase.module),
    ("LeanImportPath", LeanImportPath.module),
    ("BinderNotation", BinderNotation.module),
    ("BinderExpansion", BinderExpansion.module)]

def decodeReading (label : String) (tree : Atom) : Except String ModuleData := do
  if label == "BinderNotation" || label == "BinderExpansion" then
    let (data, blocks) ← Judgments.Decode.document tree
    unless blocks = BinderExpansion.judgments do
      throw "judgment notation changed the decoded declarations or rules"
    return data
  LbnfDecode.decode tree

def check (input : System.FilePath) : IO Unit := do
  let source ← IO.FS.readFile input
  match Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource source with
  | .error e => throw (IO.userError s!"read error {e}")
  | .ok [.expression (.symbol "ModuleReads" :: parses)] =>

      unless parses.length == readings.length do
        throw (IO.userError s!"expected {readings.length} parses, got {parses.length}")
      for ((label, lean), parsed) in readings.zip parses do
        match LbnfDecode.acceptedTrees parsed >>= fun trees => match trees with
            | [tree] => decodeReading label tree
            | _ => .error "expected one tree" with
        | .error e => throw (IO.userError s!"(ModuleReaderControl {label} false) decode error {e}")
        | .ok decoded =>
            if decoded = lean then IO.println s!"(ModuleReaderControl {label} true)"
            else
              let a := (reprStr decoded).toList
              let b := (reprStr lean).toList
              let i := (List.zip a b).findIdx (fun p => p.1 != p.2)
              throw (IO.userError s!"(ModuleReaderControl {label} false) differ at {i}: {String.ofList (a.drop (i-80) |>.take 220)} ||| {String.ofList (b.drop (i-80) |>.take 220)}")
  | .ok other => throw (IO.userError s!"unexpected packet shape ({other.length} expressions)")

def main (args : List String) : IO Unit := do
  match args with
  | ["--labels"] => readings.forM fun entry => IO.println entry.1
  | [] => check "../../metta/gslt/tools/out/module_reads.metta"
  | [input] => check input
  | _ => throw (IO.userError "usage: check_module_reader.lean [packet-file]")
