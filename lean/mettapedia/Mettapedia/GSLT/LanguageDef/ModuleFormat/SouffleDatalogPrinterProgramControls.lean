module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterProgramLaws
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterProgramLaws
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinterControls
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinterControls
import all Batteries.Data.Except
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterClauseLaws
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterDeclarationLaws
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePrinter
import all Mettapedia.Languages.Datalog.ProgramStaticControls
import all Mettapedia.Languages.Datalog.Syntax
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogFrontend
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterAtomLaws
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePolicy
import all Mettapedia.Languages.Datalog.ProgramStatic
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogCorePrinter
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterComposition
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogProjectionReference
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSelectedReader
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntax
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StringListView
import all Mettapedia.Languages.Datalog.IRCodec
import all Mettapedia.Languages.Datalog.NumericSpelling
import all Mettapedia.Languages.Datalog.TypeInference
import all Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.Portable
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogNormalizationMeaning
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterShared
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogPrinterValueLaws
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogScalars
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourceReader
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourceToCore
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSelectedMeaning
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import all Mettapedia.GSLT.Parsing.DeclaredConstructorPrinter
import all Mettapedia.GSLT.Parsing.ExactDecimalLexeme
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCorrespondence
import all Mettapedia.Data.FreshString
import all Mettapedia.Languages.Datalog.StaticTyping
import all Mettapedia.Languages.MeTTa.PeTTa.StringLiteral
import all Mettapedia.Languages.ProcessCalculi.MORK.MatchSpec
import all Mettapedia.OSLF.MeTTaIL.Syntax

/-! Positive and separating controls use the universal program readback
theorem. Duplicate statements and source order remain observable in the IR. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.SourcePrinter.Controls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.Datalog

def basicTree : Pattern := (programTree? basic).toOption.get (by decide +kernel)

theorem duplicate_program_readback :
    ((ProgramProjection.Reference.projectProgram? basicTree).bind Frontend.normalize?).bind IRCodec.program? = some basic :=
  program_tree_roundtrip basic basicTree (by decide +kernel)

def missingDuplicate : Program := ⟨[
  .declaration ⟨["N"],[⟨"x",.number⟩]⟩,
  .fact ⟨["N"],[.number (-1)]⟩,.output ["N"]]⟩

theorem duplicate_not_silently_dropped :
    ((ProgramProjection.Reference.projectProgram? basicTree).bind Frontend.normalize?).bind IRCodec.program? ≠
      some missingDuplicate := by
  rw [duplicate_program_readback]
  decide +kernel

theorem malformed_relation_is_refused :
    Frontend.qualifiedName? (.apply "dl-src:qualified-name-more" []) = none := rfl

theorem relation_components_read (source : Pattern)
    (built : qualifiedName? ["namespace","relation"] = .ok source) :
    Frontend.qualifiedName? source = some ["namespace","relation"] :=
  qualified_name_read _ _ built

theorem relation_components_not_flattened (source : Pattern)
    (built : qualifiedName? ["namespace","relation"] = .ok source) :
    Frontend.qualifiedName? source ≠ some ["namespace.relation"] := by
  rw [relation_components_read source built]
  decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog.SourcePrinter.Controls
