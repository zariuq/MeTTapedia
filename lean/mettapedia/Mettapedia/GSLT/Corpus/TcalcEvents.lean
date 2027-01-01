module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# The events theory of tcalc: the certified view of `tcalc.module` at `Events`

`tcalc.module`, with the catalogue it imports, read from its module source once; the language of its theory `Events`
quoted (`tcalcEvents`) and certified against the elaborated value (`tcalcEvents_loaded`), with the relation signatures
elaboration infers for its queries (`tcalcSignatures`, `tcalc_signatures`); its binders carry no display names, so it
is its own canonical presentation (`tcalcEvents_canonical`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

#module_file "../../../../../metta/gslt/module/TcalcCatalogue.module"
#module_file "../../../../../metta/gslt/module/tcalc.module"

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- The theory `Events` of `tcalc.module`, read from its module source. -/
def tcalcEvents : LanguageDef.Source := module_language_view% ((elaborateTheory Tcalc.library Tcalc.module ["Events"]).toOption)

theorem tcalcEvents_loaded : (elaborateTheory Tcalc.library Tcalc.module ["Events"]).toOption = some tcalcEvents := by
  decide +kernel

/-- The relation signatures elaboration infers for the queries of `tcalc.module`: a firing is prepared from a state to
a state, and permitted at a state. -/
def tcalcSignatures : List LogicRelationDecl :=
  [LogicRelationDecl.mk "prepared" [.base "State", .base "Firing", .base "State"],
   LogicRelationDecl.mk "permitted" [.base "State", .base "Firing"]]

theorem tcalc_signatures : Tcalc.relations.toOption = some tcalcSignatures := by decide +kernel

/-- **`tcalcEvents` is its own canonical presentation**: its binders carry no display names. -/
theorem tcalcEvents_canonical : tcalcEvents.eraseBinderMetadata = tcalcEvents := by decide_cbv

end Mettapedia.GSLT.Corpus
