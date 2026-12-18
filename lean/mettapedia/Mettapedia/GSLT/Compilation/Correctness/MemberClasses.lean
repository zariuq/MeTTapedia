module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionVisits
public import Mettapedia.GSLT.Compilation.Correctness.PremiseValues

/-!
# Collection observations after substitution

Visit the classes of a literal or splice at the instantiated element sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PremiseValues

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms)
open CollectionSplices (extend)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {F : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- Equalities are indexed by the actual local context and element sort.
A scope may contain arbitrary many variables of one sort. -/
abbrev Equalities (F : Frame (Constructor.signature cs V)) :=
  ∀ Γ a, Classes (Item F Γ a)

variable {B : Frame (Constructor.signature (extend cs) V)} (C : Equalities B)
  [DecidableEq V] (k : CollType) (a : Ty H V)

/-- The only ordering chosen for a set is that of its representatives. -/
def members (t : Col B Γ k a) : Option (List (Item B Γ a)) :=
  (entries k a t).map ((C Γ a).visits k)

theorem members_literal (xs : List (Item B Γ a)) :
    members C k a (literal k a xs) = some ((C Γ a).visits k xs) := by
  rw [members, read_literal]
  rfl

theorem members_splice (xs ys : List (Item B Γ a)) :
    members C k a (splice k a xs (literal k a ys)) = some ((C Γ a).visits k (xs ++ ys)) := by
  rw [members,read_splice,read_literal]
  rfl

theorem members_unknown (i : Var Γ (Ty.collection k a)) :
    members C k a (.var i) = none := rfl

/-- Two supplied positions may be the same member after substitution. -/
theorem multiplicity (x : Item B Γ a) :
    members C .hashBag a (splice .hashBag a [x] (literal .hashBag a [x])) = some [x,x] ∧
    members C .hashSet a (splice .hashSet a [x] (literal .hashSet a [x])) = some [x] := by
  rw [members_splice, members_splice]
  exact ⟨rfl, congrArg some ((C Γ a).set x)⟩

end Mettapedia.GSLT.Compilation.Correctness.PremiseValues
