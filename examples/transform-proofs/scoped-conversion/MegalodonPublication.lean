import Mettapedia.Tools.Formats.Megalodon.PublicationWire
import Mettapedia.Languages.Megalodon.ComparisonTextControls
import Mettapedia.Validation.GSLT.RootReplay
import Mettapedia.Validation.GSLT.LazyReplay
import Mettapedia.Validation.Megalodon.ComparisonEvidence
import Mettapedia.Validation.Megalodon.RecordedComparison
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

open Mettapedia.Languages.Megalodon
open RuleModuleBindings (Name Tm)
open RuleModuleLazyConv (TermTrie ttPutFn)
open Mettapedia.Languages.Megalodon.ComparisonText
open Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds (Meter)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (readSource)
open Mettapedia.GSLT.LanguageDef.CettaWire (Term)
open Mettapedia.Validation.GSLT
open Mettapedia.Tools.Formats.GSLT
open Mettapedia.Validation.Megalodon
open Mettapedia.Tools.Formats.Megalodon
open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.EvaluationComparison (Theory plug)

#module_tree "../../../metta/gslt/examples/evaluation/MegalodonConversion.module" as AuthoredMegalodon

def spelling := ComparisonText.Controls.spelling
def places := ComparisonText.Controls.top
def identity : Tm := .lam .prop (.db .z)
def identityName : Name := .o .nil
def definitions : TermTrie := ttPutFn .nil identityName (.defn (.arr .prop .prop) identity) .z
def premise : Tm := .all .prop (.imp (.db .z) (.db .z))
def claim : Tm := .all .prop (.imp (.app (.named identityName) (.db .z)) (.db .z))
def work : Nat := 128

def questionText : String :=
  Query.header ++ String.intercalate "\n"
    ((Recording.prefixRows ++ Query.directives work ++
      Query.requestFacts (declared spelling definitions)
        (places.write spelling premise) (places.write spelling claim)).map toString) ++ "\n"

def nativeMeter (text : String) : Option Meter := do
  let program ← (readSource text).toOption
  let explored :: last :: _ := program.reverse | none
  let .expression [.symbol "explored",
        .expression [.symbol "states", .grounded (.int (.ofNat states))],
        .expression [.symbol "work", .grounded (.int (.ofNat work))],
        .expression [.symbol "finished", finished],
        .expression [.symbol "cycle", cyclic]] := explored | none
  guard (finished == .symbol "true" || finished == .grounded (.bool true))
  guard (cyclic == .symbol "false" || cyclic == .grounded (.bool false))
  let .expression (.symbol "state" :: facts) := last | none
  return ⟨states, work, some facts⟩

def exportReceipt (path : System.FilePath) (revision : Nat) (report : Meter) : IO Unit := do
  let some receipt := RecordedComparison.certify spelling definitions places premise claim questionText report
    | throw (IO.userError "the comparison did not supply a checked article")
  let some wire := PublicationWire.encodeReceipt revision spelling definitions places premise claim receipt
    | throw (IO.userError "the article did not encode its scoped delivery")
  IO.FS.writeFile path (wire.render ++ "\n")
  IO.println s!"{receipt.uses.length} checked steps, {receipt.article.1.length} proof nodes"

private def emitTerm (term : Tm) : String :=
  (NativeSyntaxWire.encodeTm (PublicationWire.nativeTerm spelling term)).render

private def defineTerm (key : Name) (ty : MathdataKernel.Tp) (body : Tm) : String :=
  let keyText := (Term.string (spelling.name key)).render
  "!(mg:define (Theory) " ++ keyText ++ " " ++ (NativeSyntaxWire.encodeTp ty).render ++
    " " ++ emitTerm body ++ ")"

private def setupWith (source target : Tm) (definitionType : MathdataKernel.Tp) (definitionBody : Tm)
    (proof : MathdataKernel.Pf) (extraDefinitions : List String := []) : String :=
  let declarations := defineTerm identityName definitionType definitionBody :: extraDefinitions
  let proofText := (NativeSyntaxWire.encodePf proof).render
  String.intercalate "\n" [
    "!(import! &self megalodon)",
    "!(let $state (mg:new-theory-state custom) (bind! &publication $state))",
    "(= (Theory) (mg:use (get-state &publication)))",
    "(= (Source) " ++ emitTerm source ++ ")",
    "(= (Claim) " ++ emitTerm target ++ ")",
    String.intercalate "\n" declarations,
    "(= (Proof) " ++ proofText ++ ")",
    "!(mg:revision (Theory))"] ++ "\n"

def setupText : String :=
  setupWith premise claim (.arr .prop .prop) identity (.termLam .prop (.proofLam (.db 0) (.hyp 0)))

private def rootDefinitions : TermTrie := ttPutFn .nil identityName (.defn .prop premise) .z
private def rootPremise : Tm := .imp (.named identityName) (.named identityName)
private def rootClaim : Tm := .app (.lam .prop (.imp (.db .z) (.db .z))) (.named identityName)

private def weakHeadSetup : String :=
  setupWith rootPremise rootClaim .prop premise (.proofLam (.named (spelling.name identityName)) (.hyp 0))

private def weakHeadReceipt (packets : Lean.Json) (revision : Nat) : Except String Term := do
  let packet ← packets.getObjVal? "publication-beta"
  let pending ← packets.getObjVal? "publication-cut"
  if (ScopedEvaluationWire.readSingle pending).isOk then throw "exhaustion produced a root receipt"
  let (value,proof) ← ScopedEvaluationWire.readSingle packet
  let some document := AuthoredMegalodon.document.atTheory (some "Computation")
    | throw "the module has no computation theory"
  let language ← (LanguageDef.ModuleSource.elaborate AuthoredMegalodon.library document).mapError reprStr
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList [(spelling.name identityName,.base "Name")]
  let subject := places.write spelling rootClaim
  let root ← RootReplay.check language .empty (.base "Tm") subject value proof free
  let .rule index _ [] := root.witness | throw "expected a root step"
  unless (language.rewrites[index]?).any (·.name == "Beta") do throw "expected the authored term beta"
  let use : Explanation.Use := ⟨⟨.beta,subject,root.target⟩,true,[]⟩
  let some steps := PublicationWire.encodeSteps spelling rootDefinitions places rootPremise rootClaim [use]
    | throw "the checked step did not convert the proof's statement to the requested claim"
  return .application "Megalodon.conversion" (.natural revision :: steps)

private def lazyClaim : Tm := .app (.named identityName) premise

private def lazySetup : String :=
  setupWith premise lazyClaim (.arr .prop .prop) identity (.termLam .prop (.proofLam (.db 0) (.hyp 0)))

private def lazyReceipt (packets : Lean.Json) (revision : Nat) : Except String Term := do
  let atom := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.fvar (spelling.name identityName)
  let established := places.write spelling premise
  let requested := places.write spelling lazyClaim
  let model ← Theory.read AuthoredMegalodon.library AuthoredMegalodon.document
    "Computation" "Conversion" "WeakHead" (fun relation =>
      if relation = "defined" then [(0,[atom,places.write spelling identity])] else [])
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList [(spelling.name identityName,.base "Name")]
  let native ← packets.getObjVal? "lazy-publication"
  let checked ← LazyReplay.checkResume model free established requested 7 revision native
  let cut ← packets.getObjVal? "lazy-cut"
  if (LazyReplay.checkResume model free established requested 7 revision cut).isOk then
    throw "exhaustion produced a comparison receipt"
  unless checked.side == .right && checked.result == checked.left &&
      checked.leftTrace == .apply "PcEnd" [] && checked.rightTrace == .apply "PcEnd" [] do
    throw "the comparison did not finish at equal values"
  let .apply "PcHeadFire" [before,after,proof,.apply "PcHeadHalt" [],.apply "PcEnd" []] := checked.resumedTrace
    | throw "expected a root beta after restoring the application frame"
  let language := model.program.presentation
  let subject ← ScopedEvaluationWire.term language before
  let root ← RootReplay.check language .empty (.base "Tm") subject after proof free
  let .rule index _ [] := root.witness | throw "expected a root step"
  unless (language.rewrites[index]?).any (·.name == "Beta") && root.target == established &&
      plug checked.read.body checked.read.frames == subject &&
      plug checked.read.head checked.read.frames == requested do
    throw "the unfolded body or beta step is at the wrong position"
  let beta : Explanation.Use := ⟨⟨.beta,subject,root.target⟩,true,[]⟩
  let expansion : Explanation.Use := ⟨⟨.unfold,checked.read.head,checked.read.body⟩,true,[.appL]⟩
  let some steps := PublicationWire.encodeSteps spelling definitions places premise lazyClaim [beta,expansion]
    | throw "the checked returns did not compose into the publication receipt"
  return .application "Megalodon.conversion" (.natural revision :: steps)

private def predicateKey : Name := .i .nil
private def predicateBody : Tm := .lam (.arr .prop .prop) premise
private def etaDefinitions : TermTrie :=
  ttPutFn definitions predicateKey (.defn (.arr (.arr .prop .prop) .prop) predicateBody) (.s .z)
private def antecedent : Tm := .app (.named predicateKey) (.named identityName)
private def etaPremise : Tm := .imp antecedent antecedent
private def etaClaim : Tm :=
  .imp (.app (.named predicateKey) (.lam .prop (.app (.named identityName) (.db .z)))) antecedent

private def etaSetup : String :=
  setupWith etaPremise etaClaim (.arr .prop .prop) identity
    (.proofLam (PublicationWire.nativeTerm spelling antecedent) (.hyp 0))
    [defineTerm predicateKey (.arr (.arr .prop .prop) .prop) predicateBody]

private def completedReceipt (packets : Lean.Json) (revision : Nat) (label : String)
    (entries : TermTrie) (names : List Name) (source target : Tm) : Except String Term := do
  let model ← Theory.read AuthoredMegalodon.library AuthoredMegalodon.document
    "Computation" "Conversion" "WeakHead" (fun relation =>
      if relation = "defined" then AuthoredConversion.definitions spelling entries else [])
  let free := LanguageDef.WellSorted.FreeTypeContext.ofList
    (names.map fun key => (spelling.name key,.base "Name"))
  let receipt ← ComparisonEvidence.certify model spelling entries places source target free 7 revision
    (← packets.getObjVal? label)
  let some wire := PublicationWire.encodeReceipt revision spelling entries places source target receipt.receipt
    | throw "the checked proof did not encode its scoped delivery"
  return wire

def main : List String → IO Unit
  | ["emit", path, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let some parsed := Recording.read (asked spelling definitions places premise claim) questionText
      | throw (IO.userError "the recorded question failed qualification")
    let directory : System.FilePath := path
    IO.FS.writeFile (directory / "question.tcalc") questionText
    exportReceipt (directory / "reference.metta") rev (Recording.run parsed.allowance parsed.initial)
  | ["setup", path] => IO.FS.writeFile path setupText
  | ["weakhead-setup", path] => IO.FS.writeFile path weakHeadSetup
  | ["weakhead-receipt", observed, output, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile observed))
    let receipt ← IO.ofExcept (weakHeadReceipt packets rev)
    IO.FS.writeFile output (receipt.render ++ "\n")
  | ["lazy-setup", path] => IO.FS.writeFile path lazySetup
  | ["lazy-receipt", observed, output, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile observed))
    let receipt ← IO.ofExcept (lazyReceipt packets rev)
    IO.FS.writeFile output (receipt.render ++ "\n")
  | ["eta-setup", path] => IO.FS.writeFile path etaSetup
  | ["eta-receipt", observed, output, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile observed))
    let receipt ← IO.ofExcept (completedReceipt packets rev "complete-eta-publication" etaDefinitions
      [identityName,predicateKey] etaPremise etaClaim)
    IO.FS.writeFile output (receipt.render ++ "\n")
  | ["live-setup", path] => IO.FS.writeFile path lazySetup
  | ["live-receipt", observed, output, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile observed))
    let receipt ← IO.ofExcept (completedReceipt packets rev "live-publication" definitions
      [identityName] premise lazyClaim)
    IO.FS.writeFile output (receipt.render ++ "\n")
  | ["receipt", observed, output, revision] => do
    let some rev := revision.toNat? | throw (IO.userError "invalid revision")
    let contents ← IO.FS.readFile observed
    let some report := nativeMeter contents | throw (IO.userError "no completed native comparison")
    exportReceipt output rev report
  | _ => throw (IO.userError ("setup OUTPUT | emit DIRECTORY REVISION | receipt OBSERVATION OUTPUT REVISION | " ++
      "(weakhead|lazy|eta|live)-setup OUTPUT | (weakhead|lazy|eta|live)-receipt PACKETS OUTPUT REVISION"))
