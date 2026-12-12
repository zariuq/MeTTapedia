module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.SubtypeClosureCoordinates
public import Mettapedia.Languages.MeTTa.HE.AtomComparison
public import Mettapedia.Logic.LP.VariantMatchingProfileRenaming

/-!
# The HE subtype comparison is independent of variable coordinates

The pre-round test and the ancestor test both commute with renaming,
even when the grounded equality is not the syntax's equality. Only the
variable identities are renamed; source ground handles stay fixed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HETypeComparisonRenaming

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Logic.LP.VariantMatching
open Mettapedia.Logic.LP (Term)
open Mettapedia.Logic.LP.UnificationRenaming (rename rename_leftInverse)
open SubtypeClosureCoordinates (AlphaEquivariant renameState accept_rename_using)
open SubtypeClosureRounds (State accept)
open TypeScopeRenaming (encode_rename)

private theorem literal_names (names : Equiv.Perm String) (first second : String) :
    (names first == names second) = (first == second) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,names.injective.eq_iff]

private theorem undoCoordinates (names : Equiv.Perm String) (value : Term UnifyAtoms.sig) :
    rename names.symm (rename names value) = value :=
  rename_leftInverse (σ := UnifyAtoms.sig) names names.symm names.left_inv value

theorem literal_equivariant (ground : AtomComparison.GroundEquality) : AlphaEquivariant (AtomComparison.literal ground) := by
  intro names left right
  apply Bool.eq_iff_iff.mpr
  simp only [AtomComparison.literal_exact]
  constructor
  · rintro ⟨pairs,aligned⟩
    refine ⟨renamePairs (σ := UnifyAtoms.sig) names.symm pairs,?_⟩
    simpa only [List.map_cons,List.map_nil,encode_rename,undoCoordinates] using
      aligned.rename names.symm (literal_names names.symm)
  · rintro ⟨pairs,aligned⟩
    refine ⟨renamePairs (σ := UnifyAtoms.sig) names pairs,?_⟩
    simpa only [List.map_cons,List.map_nil,encode_rename] using aligned.rename names (literal_names names)

theorem ancestor_equivariant (ground : AtomComparison.GroundEquality) :
    AlphaEquivariant (AtomComparison.equivalent ground) := by
  intro names left right
  apply Bool.eq_iff_iff.mpr
  simp only [AtomComparison.equivalent_exact]
  constructor
  · rintro ⟨pairs,aligned,safe⟩
    refine ⟨renamePairs (σ := UnifyAtoms.sig) names.symm pairs,?_,safe.rename names.symm names.symm.injective⟩
    simpa only [List.map_cons,List.map_nil,encode_rename,undoCoordinates] using
      aligned.rename names.symm (fun _ _ => rfl)
  · rintro ⟨pairs,aligned,safe⟩
    refine ⟨renamePairs (σ := UnifyAtoms.sig) names pairs,?_,safe.rename names names.injective⟩
    simpa only [List.map_cons,List.map_nil,encode_rename] using aligned.rename names (fun _ _ => rfl)

theorem source_accept_equivariant (ground : AtomComparison.GroundEquality) (names : Equiv.Perm String)
    (state : State) (parent : Nat) (candidate : Atom) :
    let comparison := ⟨AtomComparison.literal ground,AtomComparison.equivalent ground⟩
    accept comparison (renameState names state) parent (renameAtom names candidate) =
      accept comparison state parent candidate :=
  accept_rename_using _ (literal_equivariant ground) (ancestor_equivariant ground) names state parent candidate

#print axioms literal_equivariant
#print axioms ancestor_equivariant
#print axioms source_accept_equivariant

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HETypeComparisonRenaming
