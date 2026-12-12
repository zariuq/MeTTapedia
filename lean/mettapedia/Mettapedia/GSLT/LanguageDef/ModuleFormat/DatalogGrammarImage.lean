module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourceViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourceViews
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxExport
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxExport
public import Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
public meta import Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence

/-! The fixed Datalog grammar's parser plan as closed data. Construction
happens at elaboration; the equality is checked separately by conversion.
Neither package loading nor individual verification needs to compile this
plan from productions. This image contains no input or forest. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogGrammarImage
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def spec : Portable.SyntaxDescription :=
  ⟨SouffleDatalog.SourceViews.grammar, SouffleDatalog.SourceViews.profile⟩

theorem spec_exact : SouffleDatalog.syntaxDescription? = some spec := by
  have hp := SouffleDatalog.SourceViews.profile_source_exact
  unfold SouffleDatalog.syntaxDescription?
  rw [SouffleDatalog.SourceViews.grammar_exact]
  cases h : SouffleDatalog.lexicalReply? with
  | none => simp [h] at hp
  | some pair =>
    obtain ⟨label, profile⟩ := pair
    simp [h] at hp
    subst profile
    rfl

def image : Option CompiledParserPackPlan := module_data_view% (SourceSyntaxExport.plan? spec)

theorem populated : image.isSome = true := by decide +kernel
theorem image_exact : image = SourceSyntaxExport.plan? spec := by decide +kernel

theorem authored_image :
    SouffleDatalog.syntaxDescription?.bind SourceSyntaxExport.plan? = image := by
  rw [spec_exact, image_exact]
  rfl

#print axioms image_exact
end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogGrammarImage
