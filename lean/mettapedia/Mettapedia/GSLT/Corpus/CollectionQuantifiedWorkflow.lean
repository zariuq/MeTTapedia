module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The certified view of `CollectionQuantifiedWorkflow.module`

`CollectionQuantifiedWorkflow.module` read from its module source once, its language quoted (`quantifiedWorkflow`) and
certified against the elaborated value (`quantifiedWorkflow_loaded`), with the relation signatures elaboration infers
for its queries (`quantifiedWorkflowSignatures`, `quantifiedWorkflow_signatures`); its binders carry no display names,
so it is its own canonical presentation (`quantifiedWorkflow_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/CollectionQuantifiedWorkflow.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CollectionQuantifiedWorkflow.module`, read from its module source. -/
def quantifiedWorkflow : LanguageDef.Source := module_language_view% CollectionQuantifiedWorkflow.language.toOption

theorem quantifiedWorkflow_loaded :
    CollectionQuantifiedWorkflow.language.toOption = some quantifiedWorkflow := by decide +kernel

/-- The relation signatures elaboration infers for the queries of `quantifiedWorkflow`. -/
def quantifiedWorkflowSignatures : List LogicRelationDecl :=
  [{ name := "share", argTypes := [.base "Term", .base "Term"] }]

theorem quantifiedWorkflow_signatures :
    CollectionQuantifiedWorkflow.relations.toOption = some quantifiedWorkflowSignatures := by decide +kernel

/-- **`quantifiedWorkflow` is its own canonical presentation**: its binders carry no display names. -/
theorem quantifiedWorkflow_canonical : quantifiedWorkflow.eraseBinderMetadata = quantifiedWorkflow := by decide_cbv

end Mettapedia.GSLT.Corpus
