module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogFrontendSource

public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogFrontendSource
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogFrontendSource
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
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
@[expose] public section

/-! Laws of the actual in-process source/Space adapter. Capturing occurrences
is compositional and retains first errors. Set closure and publication are
separate observations, rather than identifications made by the input reader. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

open Mettapedia.Languages.Datalog
open Mettapedia.GSLT.Parsing.LanguageDefScalarPrinter (stringScalars)
open Mettapedia.OSLF.MeTTaIL
open SourceCompilerProtocol (verificationReply)

theorem readProgram_reference (environment : Engine.RelationEnv) {source packet : String}
    {program : Program} (accepted : readProgram source packet = .ok program) :
    SouffleDatalog.ReferenceReader.SourceProgram (stringScalars source) program := by
  obtain ⟨value, _, decoded⟩ := readProgram_source source packet program accepted
  unfold SouffleDatalog.Frontend.read at decoded
  split at decoded
  next tree _ =>
    apply SouffleDatalog.Frontend.read_source environment source tree program
    simpa [SouffleDatalog.Frontend.read] using decoded
  next => cases decoded

private theorem read_programWire {source packet separator wire : String} {reply : Lean.Json}
    (accepted : read source packet separator = .ok reply)
    (programField : reply.getObjVal? "program" = .ok (.str wire)) :
    ∃ program, readProgram source packet = .ok program ∧ checkedProgramWire program = .ok wire := by
  unfold read at accepted
  cases parsed : readProgram source packet with
  | error why =>
    rw [parsed] at accepted
    cases accepted
  | ok program =>
    simp only [parsed, bind, Except.bind] at accepted
    by_cases names : hostNamesValid separator program = true
    · simp only [names, ↓reduceIte] at accepted
      cases encoded : checkedProgramWire program with
      | error why =>
        rw [encoded] at accepted
        cases accepted
      | ok payload =>
        simp only [encoded] at accepted
        cases printed : SouffleDatalog.SourcePrinter.print? program with
        | error why =>
          rw [printed] at accepted
          cases accepted
        | ok canonical =>
          rw [printed] at accepted
          have reply_eq := Except.ok.inj accepted
          rw [← reply_eq] at programField
          change Except.ok (Lean.Json.str payload) = Except.ok (Lean.Json.str wire) at programField
          cases programField
          exact ⟨program, rfl, encoded⟩
    · simp only [names] at accepted
      cases accepted

/-- A selectable image with the program field returned by the public source
reader implements the program derived from the exact authored input. -/
theorem matchedImage_source (environment : Engine.RelationEnv)
    {source packet separator wire : String} {reply : Lean.Json} {image : Program}
    (accepted : read source packet separator = .ok reply)
    (programField : reply.getObjVal? "program" = .ok (.str wire))
    (installed : checkedProgramWire image = .ok wire) :
    SouffleDatalog.ReferenceReader.SourceProgram (stringScalars source) image := by
  obtain ⟨parsed, admitted, selected⟩ := read_programWire accepted programField
  exact checkedProgramWire_identifies selected installed ▸ readProgram_reference environment admitted

example : forceIntegerBounds 0 = true := by decide +kernel

theorem hostNamesValid_injective (separator : String) (program : Program)
    (valid : hostNamesValid separator program = true) (first second : QualifiedName)
    (memFirst : first ∈ (ProgramStatic.declarations program).map (·.name))
    (memSecond : second ∈ (ProgramStatic.declarations program).map (·.name))
    (same : String.intercalate separator first = String.intercalate separator second) :
    first = second := by
  have pair := List.all_eq_true.mp (List.all_eq_true.mp valid first memFirst) second memSecond
  simpa [same] using pair

theorem hostValue_typed (type : AttributeType) (host : Mettapedia.Languages.MeTTa.OSLFCore.Atom) (value : Mettapedia.Languages.Datalog.Value)
    (read : hostValue type host = some value) : StaticTyping.ValueTyped value type := by
  cases host with
  | grounded ground =>
    cases ground <;> cases type <;>
      simp_all [hostValue, StaticTyping.ValueTyped, Mettapedia.Languages.Datalog.Value.type, Mettapedia.Languages.Datalog.Value.fits64]
    · rcases read with ⟨bounds, rfl⟩
      simpa using bounds
    · rcases read with ⟨bounds, rfl⟩
      simp
      omega
    · cases read
      simp
  | symbol name => cases type <;> simp [hostValue] at read
  | var name => cases type <;> simp [hostValue] at read
  | expression children => cases type <;> simp [hostValue] at read

/-- Concatenation preserves successful captures and the same first failure.
In particular, splitting a snapshot cannot alter which malformed input is
reported or turn duplicate occurrences into one input occurrence. -/
theorem capture_append (separator : String) (program : Program) (first second : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    capture separator program (first ++ second) = (do
      let left ← capture separator program first
      let right ← capture separator program second
      pure (left ++ right)) := by
  exact Mettapedia.Machines.SelectiveRowCapture.collect_append (captureRow separator program) first second

theorem capture_preserves_duplicates (separator : String) (program : Program)
    (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) (facts : List GroundFact)
    (read : capture separator program rows = .ok facts) :
    capture separator program (rows ++ rows) = .ok (facts ++ facts) := by
  rw [capture_append, read]
  rfl

/-- Component admission binds an independently supplied package to the
actual authored components; mismatched semantics cannot inherit execution. -/
theorem bindComponents_exact (expected supplied bound : Components) (compiler : Value) :
    bindComponents expected supplied compiler = .ok bound ↔
      compilerCompatible compiler = true ∧ supplied = expected ∧ bound = expected := by
  unfold bindComponents
  split
  next accepted =>
    have condition : compilerCompatible compiler = true ∧ supplied = expected := by
      simpa using accepted
    constructor
    · intro result
      exact ⟨condition.1, condition.2, (Except.ok.inj result).symm⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  next refused =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨compatible, same, _⟩
      simp [compatible, same] at refused

theorem verificationReply_verified (result : Option Bool) :
    verificationReply result = .ok (Lean.Json.mkObj [("status",.str "verified")]) ↔ result = some true := by
  cases result with
  | none =>
    constructor
    · intro same
      let status : Except String Lean.Json → Except String String := fun reply =>
        reply.bind fun value => value.getObjValAs? String "status"
      have conflict : ("pending" : String) = "verified" := Except.ok.inj (congrArg status same)
      exact False.elim ((by decide : ("pending" : String) ≠ "verified") conflict)
    · intro impossible
      cases impossible
  | some value =>
    cases value with
    | false => constructor <;> intro impossible <;> cases impossible
    | true => constructor <;> intro _ <;> rfl

/-- The actual provider's successful reply discharges both checks. Neither
a caller's flag nor a native recognizer outcome is a verification receipt. -/
theorem verifySource_verified (source packet forest identity allowance : String)
    (accepted : verifySource source packet forest identity allowance =
      .ok (Lean.Json.mkObj [("status",.str "verified")])) :
    ∃ evidence, SourceCompilerProtocol.readSourceEvidence packet forest identity allowance = .ok evidence ∧
      ((SourceCatalogueCertifiedVerification.complete? verificationSpec source evidence.forest
          evidence.identity evidence.rounds = some true ∧
        SourceCatalogue.validate? verificationSpec SouffleDatalog.SourcePolicy.filters source
          evidence.forest evidence.identity evidence.packets
          (SourceCatalogueCertifiedVerification.chartRounds evidence.rounds) = some true) ∨
       (SourceSyntaxForest.complete? verificationSpec source evidence.forest evidence.identity evidence.rounds = some true ∧
        SourceCatalogue.validate? verificationSpec SouffleDatalog.SourcePolicy.filters source
          evidence.forest evidence.identity evidence.packets evidence.rounds = some true)) := by
  rw [verifySource_exact] at accepted
  cases read : SourceCompilerProtocol.readSourceEvidence packet forest identity allowance with
  | error reason => rw [read] at accepted; cases accepted
  | ok evidence =>
    simp only [read, bind, Except.bind] at accepted
    refine ⟨evidence, rfl, ?_⟩
    split at accepted
    · rename_i verified
      exact .inl (SourceCatalogueCertifiedVerification.verify?_sound _ _ _ _ _ _ _ verified.2)
    · exact .inr (SourceCatalogueVerification.verify?_sound _ _ _ _ _ _ _
        ((verificationReply_verified _).mp accepted))

theorem verifySource_zero {source packet forest identity allowance : String}
    {evidence : SourceCompilerProtocol.SourceEvidence}
    (decoded : SourceCompilerProtocol.readSourceEvidence packet forest identity allowance = .ok evidence)
    (noWork : evidence.rounds = 0) :
    verifySource source packet forest identity allowance = verificationReply
      (SourceCatalogueVerification.verify? verificationSpec SouffleDatalog.SourcePolicy.filters
        source evidence.forest evidence.identity evidence.packets 0) := by
  rw [verifySource_exact]
  simp [decoded, noWork, bind, Except.bind]

private def controlText : String := String.ofList ['a', Char.ofNat 0, 'b', '\r', '\n', '"', '\\']

-- Executable transport control: the library JSON compressor is opaque to
-- kernel reduction. This check is separate from the theorems above.
#guard Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource
    (CettaWireData.render (.string controlText)) =
      .ok [(.grounded (.string controlText) : Mettapedia.Languages.MeTTa.OSLFCore.Atom)]

private def colliding : Program := ⟨[
  .declaration ⟨["a:b"], []⟩,
  .declaration ⟨["a","b"], []⟩]⟩

example : hostNamesValid ":" colliding = false := by decide +kernel
example : hostNamesValid "." colliding = true := by decide +kernel
example : hostValue .number (.grounded (.int (2 ^ 63))) = none := by decide +kernel
example : hostValue .unsigned (.grounded (.int (2 ^ 64 - 1))) =
    some (.unsigned (2 ^ 64 - 1)) := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

end
