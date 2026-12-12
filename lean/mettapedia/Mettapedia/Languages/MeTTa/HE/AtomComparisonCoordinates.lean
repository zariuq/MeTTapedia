module

public import Mettapedia.Languages.MeTTa.HE.AtomComparison
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadWorlds

/-!
# Coordinates of source-grounded type comparisons

Renaming variables leaves the grounded equality provider untouched.
Literal comparisons use the same paired names, and the ancestor test
still requires one functional, injective pairing for the whole term.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.VariantMatching

open UnificationRenaming (rename)

variable {σ : LPSignature}

private theorem rename_alignment (f : σ.vars → σ.vars) {constantEq : σ.constants → σ.constants → Bool}
    {namesAgree : σ.vars → σ.vars → Bool} (respects : ∀ x y, namesAgree x y = true → namesAgree (f x) (f y) = true)
    {first second : List (Term σ)} {pairs : List (σ.vars × σ.vars)}
    (aligned : Alignment constantEq namesAgree first second pairs) :
    Alignment constantEq namesAgree (first.map (rename f)) (second.map (rename f))
      (pairs.map (fun entry => (f entry.1,f entry.2))) := by
  induction aligned with
  | empty => exact .empty
  | names holds _ ih => exact .names (respects _ _ holds) ih
  | constant holds _ ih => exact .constant holds ih
  | application _ ih =>
    simp only [List.map_cons,UnificationRenaming.rename_app]
    apply Alignment.application
    simpa [List.map_append,finToList,List.map_map,Function.comp_def] using ih

private theorem rename_bijection (f : σ.vars → σ.vars) (inj : Function.Injective f)
    {pairs : List (σ.vars × σ.vars)} (bijective : PartialBijection pairs) :
    PartialBijection (pairs.map (fun entry => (f entry.1,f entry.2))) := by
  intro left right occurs other rest included
  obtain ⟨⟨a,b⟩,seen,first⟩ := List.mem_map.mp occurs
  obtain ⟨⟨c,d⟩,known,second⟩ := List.mem_map.mp included
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj second
  simpa only [inj.eq_iff] using bijective a b seen c d known

end Mettapedia.Logic.LP.VariantMatching

namespace Mettapedia.Languages.MeTTa.HE.AtomComparison

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.LP.VariantMatching

private theorem inverse_names (p : Equiv.Perm String) (atom : Atom) :
    renameAtom p.symm (renameAtom p atom) = atom := by
  simpa only [Equiv.symm_symm] using TypeReadWorlds.rename_inverse p.symm atom

private theorem literal_forward (p : Equiv.Perm String) (ground : GroundEquality) (left right : Atom)
    (first : literal ground left right = true) :
    literal ground (renameAtom p left) (renameAtom p right) = true := by
  obtain ⟨pairs,observation⟩ := (literal_exact ground left right).mp first
  apply (literal_exact ground _ _).mpr
  refine ⟨pairs.map (fun entry => (p entry.1,p entry.2)),?_⟩
  rw [TypeScopeRenaming.encode_rename,TypeScopeRenaming.encode_rename]
  exact rename_alignment p (fun x y same => beq_iff_eq.mpr (congrArg p (beq_iff_eq.mp same))) observation

private theorem equivalent_forward (p : Equiv.Perm String) (ground : GroundEquality) (left right : Atom)
    (first : equivalent ground left right = true) :
    equivalent ground (renameAtom p left) (renameAtom p right) = true := by
  obtain ⟨pairs,observed,bijection⟩ := (equivalent_exact ground left right).mp first
  apply (equivalent_exact ground _ _).mpr
  refine ⟨pairs.map (fun entry => (p entry.1,p entry.2)),?_,rename_bijection p p.injective bijection⟩
  rw [TypeScopeRenaming.encode_rename,TypeScopeRenaming.encode_rename]
  exact rename_alignment p (fun _ _ _ => rfl) observed

theorem literal_renamed (p : Equiv.Perm String) (ground : GroundEquality) (left right : Atom) :
    literal ground (renameAtom p left) (renameAtom p right) = literal ground left right := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun renamed => ?_,literal_forward p ground left right⟩
  simpa only [inverse_names] using
    literal_forward p.symm ground (renameAtom p left) (renameAtom p right) renamed

theorem equivalent_renamed (p : Equiv.Perm String) (ground : GroundEquality) (left right : Atom) :
    equivalent ground (renameAtom p left) (renameAtom p right) = equivalent ground left right := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun renamed => ?_,equivalent_forward p ground left right⟩
  simpa only [inverse_names] using
    equivalent_forward p.symm ground (renameAtom p left) (renameAtom p right) renamed

#print axioms literal_renamed
#print axioms equivalent_renamed

end Mettapedia.Languages.MeTTa.HE.AtomComparison
