module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CettaWireAtomRead
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIREmission
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxNativePlan
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinter
public import Mettapedia.Machines.SelectiveRowCapture
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.PreparedCatalogueVerification
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCompilerProtocol
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogGrammarImage
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogProgramRead

public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CettaWireAtomRead
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CettaWireAtomRead
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIREmission
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIREmission
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxNativePlan
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxNativePlan
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinter
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinter
public meta import Mettapedia.Machines.SelectiveRowCapture
import all Mettapedia.Machines.SelectiveRowCapture
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.PreparedCatalogueVerification
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.PreparedCatalogueVerification
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCompilerProtocol
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceCompilerProtocol
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogGrammarImage
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogGrammarImage
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogProgramRead
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogProgramRead
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! Pure preparation for an in-process source compiler provider. Source
reading, captured input interpretation and emitted execution remain separate
stages. These functions prepare code and decode data; they do not derive the
Datalog closure on the host. File access and native parser execution belong
to the caller. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

open Lean
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef CettaWire
open Mettapedia.Languages.Datalog
open Mettapedia.Languages.MeTTa.PeTTa
private abbrev HostAtom := Mettapedia.Languages.MeTTa.OSLFCore.Atom
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL
open DatalogIR
open SourceCompilerProtocol (answer physical verificationReply)

/-- Force the actual scalar codec's lazy permanent bounds during foreign
runtime initialization, before request allocations begin. The scalar seed
keeps the calls to the codec visible to native compilation. -/
@[export cetta_datalog_force_integer_bounds_v1]
def forceIntegerBounds (seed : UInt64) : Bool :=
  Mettapedia.Languages.Datalog.Value.fits64 (.number (Int.ofNat seed.toNat)) &&
    Mettapedia.Languages.Datalog.Value.fits64 (.unsigned seed.toNat)

/-- Decimal transport shares the standard library's lazy power table. -/
@[export cetta_datalog_force_decimal_codec_v1]
def forceDecimalCodec (word : UInt64) : String := toString word.toNat

def hostValue (type : AttributeType) : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Option Mettapedia.Languages.Datalog.Value
  | .grounded (.string text) => if type == .symbol then some (.symbol text) else none
  | .grounded (.int value) => match type with
    | .number => if Mettapedia.Languages.Datalog.Value.fits64 (.number value) then some (.number value) else none
    | .unsigned => if 0 ≤ value && Mettapedia.Languages.Datalog.Value.fits64 (.unsigned value.toNat) then some (.unsigned value.toNat) else none
    | _ => none
  | _ => none

def inputRelations (program : Program) : List QualifiedName :=
  program.statements.filterMap fun statement => match statement with
    | .input name => some name
    | _ => none

/-- Distinct declared relations must keep distinct host spellings. -/
def hostNamesValid (separator : String) (program : Program) : Bool :=
  let names := (ProgramStatic.declarations program).map (·.name)
  names.all fun first => names.all fun second =>
    decide (first = second) ||
      decide (String.intercalate separator first ≠ String.intercalate separator second)

/-- The PeTTa reader gives these tokens a Boolean value. In a relation
position their quoted spelling keeps the name distinct from a truth value. -/
def quotedRelation (name : String) : Bool :=
  name == "True" || name == "False" || name == "true" || name == "false"

def relationHead (name : String) : Mettapedia.Languages.MeTTa.OSLFCore.Atom :=
  if quotedRelation name then .grounded (.string name) else .symbol name

def relationName? : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Option String
  | .symbol name => some name
  | .grounded (.string name) => if quotedRelation name then some name else none
  | _ => none

theorem relationName_head (name : String) : relationName? (relationHead name) = some name := by
  unfold relationHead
  split <;> simp_all [relationName?]

theorem relationHead_injective : Function.Injective relationHead := by
  intro left right same
  simpa only [relationName_head, Option.some.injEq] using congrArg relationName? same

/-- Namespace spelling is a host adapter parameter, not Datalog semantics.
Each input occurrence is read independently, before set closure is selected. -/
def captureRow (separator : String) (program : Program) (row : Mettapedia.Languages.MeTTa.OSLFCore.Atom) : Except String (List GroundFact) := do
    match row with
    | .expression (first :: values) =>
      let some head := relationName? first | pure []
      match (inputRelations program).find? (fun name => String.intercalate separator name == head) with
      | none => pure []
      | some name =>
        let some types := ProgramStatic.signature program name | .error "undeclared input relation"
        unless types.length == values.length do .error s!"wrong input arity: {head}"
        let some decoded := (types.zip values).mapM (fun (type,value) => hostValue type value)
          | .error s!"non-ground or ill-typed input fact: {head}"
        pure [⟨name,decoded⟩]
    | .symbol head =>
      if (inputRelations program).any (fun name => String.intercalate separator name == head) then
        .error s!"input fact must be an application: {head}"
      else pure []
    | _ => pure []

def capture (separator : String) (program : Program) (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) : Except String (List GroundFact) := do
  Mettapedia.Machines.SelectiveRowCapture.collect (captureRow separator program) rows

def read (source packet separator : String) : Except String Json := do
  let program ← readProgram source packet
  unless hostNamesValid separator program do .error "host relation spelling collision"
  let wire ← checkedProgramWire program
  let canonical ← SouffleDatalog.SourcePrinter.print? program
  let inputs := (inputRelations program).map (String.intercalate separator)
  pure (Json.mkObj [
    ("program", .str wire),
    ("canonical", .str canonical), ("inputs", toJson inputs)])

def prepare (wire facts separator entry : String) : Except String Json := do
  let program ← program? wire
  unless hostNamesValid separator program do .error "host relation spelling collision"
  let rows ← SpaceSemantics.readSource facts
  let seeds ← capture separator program rows
  let prepared ← Executable.prepare program seeds
  let emitted ← DatalogIR.Emission.emit prepared entry
  pure (Json.mkObj [("definitions",.str emitted.definitions), ("dictionary",.str emitted.dictionary),
    ("entry",.str entry), ("seedCount",toJson prepared.seedFacts.length)])

private def binding? : CettaWire.Term → Option (String × Pattern)
  | .application "Binding" [.string name, value] => do
    pure (name, ← InferenceCettaWire.decodePattern value)
  | _ => none

def verificationSpec : Portable.SyntaxDescription :=
  DatalogGrammarImage.spec

/-- This closed value belongs to the language, not to an invocation. No
parser evidence, program text or facts are retained in the grammar plan. -/
private def verificationPlan := DatalogGrammarImage.image
private def indexedGrammar := verificationPlan.map PreparedCatalogueVerification.Grammar.index

/-- Both coverage and catalogue checking are independent of the recognizer.
The certified worklist can supply positive evidence. The reference check
decides refusal and remaining work when the worklist supplies none. -/
def verifySource (source packet forest identity allowance : String) : Except String Json := do
  let evidence ← SourceCompilerProtocol.readSourceEvidence packet forest identity allowance
  if 0 < evidence.rounds ∧ SourceCatalogueCertifiedVerification.verify? verificationSpec SouffleDatalog.SourcePolicy.filters
      source evidence.forest evidence.identity evidence.packets evidence.rounds = some true then
    verificationReply (some true)
  else
    verificationReply (PreparedCatalogueVerification.verify? verificationSpec indexedGrammar SouffleDatalog.SourcePolicy.filters
      source evidence.forest evidence.identity evidence.packets evidence.rounds)

theorem verifySource_exact (source packet forest identity allowance : String) :
    verifySource source packet forest identity allowance = (do
      let evidence ← SourceCompilerProtocol.readSourceEvidence packet forest identity allowance
      if 0 < evidence.rounds ∧ SourceCatalogueCertifiedVerification.verify? verificationSpec SouffleDatalog.SourcePolicy.filters
          source evidence.forest evidence.identity evidence.packets evidence.rounds = some true then
        verificationReply (some true)
      else
        verificationReply (SourceCatalogueVerification.verify? verificationSpec SouffleDatalog.SourcePolicy.filters
          source evidence.forest evidence.identity evidence.packets evidence.rounds)) := by
  simp only [verifySource, indexedGrammar, verificationPlan, verificationSpec, DatalogGrammarImage.image_exact,
    PreparedCatalogueVerification.exact_result]
  rfl

private def valueJson : Mettapedia.Languages.Datalog.Value → Json
  | .symbol text => Json.mkObj [("kind",.str "string"),("value",.str text)]
  | .number value => Json.mkObj [("kind",.str "number"),("value",.str (toString value))]
  | .unsigned value => Json.mkObj [("kind",.str "unsigned"),("value",.str (toString value))]
  | .floating word => Json.mkObj [("kind",.str "floating"),("value",.str (toString word.toNat))]

/-- Observation decodes data only. It performs no source inference and does
not identify a suspended machine with a completed result. -/
def observe (wire dictionary facts separator : String) : Except String Json := do
  let program ← program? wire
  unless hostNamesValid separator program do .error "host relation spelling collision"
  let some bindings := CettaWire.decodeList binding? (← physical dictionary)
    | .error "invalid result dictionary"
  let some patterns := CettaWire.decodeList InferenceCettaWire.decodePattern (← physical facts)
    | .error "invalid result fact list"
  let outputRelations := program.statements.filterMap fun statement => match statement with
    | .output name => some name | _ => none
  let decoded ← patterns.mapM fun pattern => do
    let some fact := IRCodec.groundFact? (Mettapedia.OSLF.MeTTaIL.Match.applyBindings bindings pattern)
      | .error "invalid ground result fact"
    pure fact
  let outputs := decoded.filter (fun fact => fact.relation ∈ outputRelations)
  pure (Json.mkObj [("facts",toJson (outputs.eraseDups.map fun fact =>
    Json.mkObj [("relation",.str (String.intercalate separator fact.relation)),
      ("values",toJson (fact.values.map valueJson))]))])

/-- The compiler's authored source/core binding, independent of resource
locations and editor preferences. -/
structure Components where
  sourceSyntax : Value
  core : Value
  parserPlan : Value
  execution : Value
  deriving DecidableEq

def compilerRecord (uri : String) : Value := .record [
  ("resource",.string uri),("verify",.string "verify"),("read",.string "read"),("prepare",.string "prepare"),
  ("observe",.string "observe"),("namespaceSeparator",.string ":")]

def components : Except String Components := do
  let description := DatalogGrammarImage.spec
  let some plan := verificationPlan | .error "source parser compilation failed"
  let lines := fun terms => String.intercalate "\n" (SourceSyntaxNativePlan.canonicalRows terms) ++ "\n"
  let parserPlan : Value := .record [
    ("productions",.string (lines (SourceSyntaxNativePlan.productions plan))),
    ("classes",.string (lines (plan.lexical.classes.flatMap SourceSyntaxExport.classClauses))),
    ("start",.string (SourceSyntaxExport.state plan.lexical.startSort).render),
    ("selection",.string ((CettaWire.Term.application "source-selection-v1"
      [CettaWire.encodeList SourceSyntaxNativePlan.directFilter SouffleDatalog.SourcePolicy.filters]).render))]
  let runtime : Value := .record [("profile",.string "scoped-snapshot-closure-v1"),
    ("language",.string "petta"),("hostProfile",.string "extended"),
    ("observation",.string "declared-output-fact-set")]
  let some core := SouffleDatalog.programData? | .error "operational core admission failed"
  pure ⟨(Portable.syntaxExport "syntax" description).spec,
    Value.Wire.quoteTerm (Portable.sourceCodec.encode core),parserPlan,runtime⟩

def compilerCompatible (compiler : Value) : Bool :=
  match compiler with
  | .record fields => match Value.field? fields "resource" with
    | some (.string uri) => decide (compiler = compilerRecord uri)
    | _ => false
  | _ => false

def bindComponents (expected supplied : Components) (compiler : Value) : Except String Components :=
  if compilerCompatible compiler && decide (supplied = expected) then .ok expected
  else .error "source, core, parser plan or execution does not match this compiler"

def admitComponents (supplied : Components) (compiler : Value) : Except String Components := do
  let expected ← components
  bindComponents expected supplied compiler

private def component (text : String) : Except String Value := do
  let some value := Value.Wire.decode? (← physical text) | .error "invalid component carrier"
  pure value

/-- A fixed receipt is issued only by comparing the supplied components to
this provider's source/core binding. The loader calls this operation itself;
no caller-provided receipt can create a bound language value. -/
@[export cetta_datalog_admit_v1]
def nativeAdmit (source core plan execution compiler : String) : String :=
  let result := do
    let supplied : Components := ⟨← component source,← component core,← component plan,← component execution⟩
    admitComponents supplied (← component compiler)
  match result with
  | .ok _ => "SourceBindingAcceptedV1"
  | .error reason => answer (.error reason)

/-- A closed module/1 package built from the authored source components.
The compiler URI is interpreted relative to the package by its loader. -/
def package (compilerURI : String) : Except String Json := do
  let bound ← components
  let envelope : RawModule := ⟨"Datalog",[],[
    ⟨"syntax",bound.sourceSyntax⟩,⟨"parserPlan",bound.parserPlan⟩,⟨"core",bound.core⟩,
    ⟨"compiler",compilerRecord compilerURI⟩,⟨"execution",bound.execution⟩,
    ⟨"regions",.record [("preferredRawFenceDepth",.integer 1)]⟩]⟩
  let some checked := decode? upstreamLimits (encodeRaw envelope) | .error "invalid package envelope"
  pure (Json.mkObj [("module",.str ("(module:document " ++ CettaWireData.render (Value.Wire.encode (encodeRaw checked.val)) ++ ")"))])

@[export cetta_datalog_package_v1]
def nativePackage (compilerURI : String) : String := answer (package compilerURI)

@[export cetta_datalog_read_v1]
def nativeRead (source packet separator : String) : String := answer (read source packet separator)

@[export cetta_datalog_verify_v1]
def nativeVerify (source packet forest identity allowance : String) : String :=
  answer (verifySource source packet forest identity allowance)

@[export cetta_datalog_prepare_v1]
def nativePrepare (wire facts separator entry : String) : String := answer (prepare wire facts separator entry)

@[export cetta_datalog_observe_v1]
def nativeObserve (wire dictionary facts separator : String) : String := answer (observe wire dictionary facts separator)

example : hostValue .unsigned (.grounded (.int (-1))) = none := by decide +kernel
example : hostValue .symbol (.symbol "unquoted") = none := rfl
example : capture ":" ⟨[.declaration ⟨["Edge"],[⟨"x",.symbol⟩]⟩,.input ["Edge"]]⟩
    [.expression [.symbol "Edge",.grounded (.string "a")]] =
      .ok [⟨["Edge"],[.symbol "a"]⟩] := by decide +kernel


end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

end
