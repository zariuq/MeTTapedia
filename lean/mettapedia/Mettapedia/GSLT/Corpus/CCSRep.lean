module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

public import Mettapedia.Tools.KernelReflexivity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import all Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public meta import Mettapedia.GSLT.Parsing.ParserProfileSemantics
import all Mettapedia.GSLT.Parsing.ParserProfileSemantics
public meta import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import all Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionCarrierPolicy
public meta import Mettapedia.GSLT.LanguageDef.PositiveInterface
import all Mettapedia.GSLT.LanguageDef.PositiveInterface
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticSignature
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
import all Mettapedia.GSLT.LanguageDef.ModuleSource.BinderArity
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax
public meta import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
import all Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Presentation
public meta import Mettapedia.OSLF.MeTTaIL.Substitution
import all Mettapedia.OSLF.MeTTaIL.Substitution
public meta import Mettapedia.OSLF.MeTTaIL.CollectionLaws
import all Mettapedia.OSLF.MeTTaIL.CollectionLaws
public meta import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
public meta import Mettapedia.GSLT.LanguageDef.LanguageSortInference
import all Mettapedia.GSLT.LanguageDef.LanguageSortInference
public meta import Mettapedia.GSLT.LanguageDef.LogicExtension
import all Mettapedia.GSLT.LanguageDef.LogicExtension
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
import all Batteries.Data.List.Basic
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.Repr

@[expose] public section

/-!
# CCS with replication: the certified view of `CCSRep.module`

`CCSRep.module` read from its module source once, its language quoted (`ccsRep`) and certified against the elaborated
value (`ccsRep_loaded`), with the relation signatures elaboration infers for its queries (`ccsRepSignatures`,
`ccsRep_signatures`); its canonical presentation, binder display names erased (`ccsRepCanonical`, `ccsRep_canonical`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../artifacts/oslf-languages/CCSRep.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- `CCSRep.module`, read from its module source. -/
def ccsRep : LanguageDef.Source := module_language_view% CCSRep.language.toOption

theorem ccsRep_loaded : CCSRep.language.toOption = some ccsRep := by kernel_reflexivity

/-- The relation signatures elaboration infers for the queries of `ccsRep`. -/
def ccsRepSignatures : List LogicRelationDecl :=
  []

theorem ccsRep_signatures : CCSRep.relations.toOption = some ccsRepSignatures := by kernel_reflexivity

/-- The canonical presentation of `ccsRep`, its binders' display names erased. -/
def ccsRepCanonical : LanguageDef.Source := module_language_view% (some ccsRep.eraseBinderMetadata)

theorem ccsRep_canonical : ccsRep.eraseBinderMetadata = ccsRepCanonical := by decide_cbv

end Mettapedia.GSLT.Corpus

end
