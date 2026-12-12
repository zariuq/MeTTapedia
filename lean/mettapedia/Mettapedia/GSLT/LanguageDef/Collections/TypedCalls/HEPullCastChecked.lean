module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastTrace
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullStructuralComparison

@[expose] public section

/-!
# The matching law for a cast's imported cursor

The imported cast can use the same ordered structural comparison as
application checking. An unsupported comparison cannot witness an empty
match family.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastChecked

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy Frame)
open Mettapedia.Machines.ReadOnlyQuery
open HEImportedPullApplicability (Comparison TypeSource portsInScope)
open HEImportedSymbolTypes (Key Value)

def family (policy : Policy) (limits : Option HEPullStructuralComparison.Limits) :
    Frame → Atom → Atom → Option (List Frame) :=
  match limits with
  | none => HEPullClassComparison.family policy
  | some budget => HEPullStructuralComparison.family budget policy

def ports {Presentation : Type} (source : TypeSource Presentation) (policy : Policy) (scope : List String)
    (limits : Option HEPullStructuralComparison.Limits := none) :=
  portsInScope source scope (Comparison.ofFamily fun thread before left right =>
    .pure (family policy limits before left right, thread))

theorem licensed {Presentation : Type} (source : TypeSource Presentation) (policy : Policy) (scope : List String)
    (store : Key → Value) (before : Frame) (expected : Atom)
    (limits : Option HEPullStructuralComparison.Limits := none) :
    HEPullCast.Licensed store (ports source policy scope limits) policy before expected := by
  apply HEPullCast.licensed_of_singleton_source policy before expected rfl
  intro actual names cursor reached began
  have chosen := congrArg Prod.fst began
  change family policy limits before expected actual = some cursor at chosen
  cases limits with
  | none => exact HEPullClassComparison.checked_family policy before expected actual cursor chosen
  | some _ => exact HEPullStructuralComparison.family_checked chosen

#print axioms licensed

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastChecked

end
