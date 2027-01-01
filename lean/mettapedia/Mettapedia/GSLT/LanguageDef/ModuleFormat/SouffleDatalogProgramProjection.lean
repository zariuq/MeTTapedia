module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogScalars
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogScalars
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public meta import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-! The pure authored source-to-ProgramData compiler language. Its operators
retain source literals and identifiers as subtrees. Recursive work is carried
by step premises, and tail accumulators preserve source order. Native compiler
execution requires its own correspondence; this module grants no admission. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog

namespace CompilerSource

open ScalarSource
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../metta/gslt/module/gold/SouffleDatalog/ProgramProjection.module"
#module_roundtrip ProgramProjection

end CompilerSource

namespace ProgramProjection

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

def language? : Option LanguageDef.Source := CompilerSource.ProgramProjection.language.toOption
def language : LanguageDef.Source := module_language_view% language?

theorem language_exact : language? = some language := by decide +kernel

theorem scalar_rows : ScalarCore.language.terms ⊆ language.terms := by decide +kernel
theorem authored_rule_count : language.rewrites.length = 48 := by decide +kernel

/-- **Every rule of the projection captures each metavariable at the root**: its left side has no binder, and its
premises add binding sites only at the root. -/
theorem rules_rootSites : language.rewrites.all
    (fun rule => Mettapedia.OSLF.MeTTaIL.Match.binderFree rule.left &&
      rule.premises.all Mettapedia.OSLF.MeTTaIL.ReferenceStep.addsRootSites) = true := by decide +kernel

theorem sites_root {rule : RewriteRule} (member : rule ∈ language.rewrites) :
    ∀ name depth, Mettapedia.OSLF.MeTTaIL.Match.captureDepth name 0
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule) = some depth → depth = 0 := by
  have here := List.all_eq_true.mp rules_rootSites rule member
  simp only [Bool.and_eq_true] at here
  exact Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf_root here.1 here.2

#print axioms language_exact
#print axioms scalar_rows
#print axioms authored_rule_count
#print axioms rules_rootSites
#print axioms sites_root

end ProgramProjection
end Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog
