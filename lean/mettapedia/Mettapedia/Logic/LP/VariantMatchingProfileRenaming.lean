module

public import Mettapedia.Logic.LP.VariantMatching

/-!
# Renaming a declared variant comparison

The comparison of constants is unaffected by a change of variable
coordinates. The separate test on paired variable names must respect
that change. A bijective witness remains bijective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.VariantMatching

open UnificationRenaming
variable {σ : LPSignature}

def renamePairs (r : σ.vars → σ.vars) (pairs : List (σ.vars × σ.vars)) : List (σ.vars × σ.vars) :=
  pairs.map fun (first,second) => (r first,r second)

theorem Alignment.rename {constantEq : σ.constants → σ.constants → Bool} {nameEq : σ.vars → σ.vars → Bool}
    {ps qs : List (Term σ)} {pairs : List (σ.vars × σ.vars)} (aligned : Alignment constantEq nameEq ps qs pairs)
    (r : σ.vars → σ.vars) (equivariant : ∀ x y, nameEq (r x) (r y) = nameEq x y) :
    Alignment constantEq nameEq (ps.map (UnificationRenaming.rename r)) (qs.map (UnificationRenaming.rename r))
      (renamePairs r pairs) := by
  induction aligned with
  | empty => exact .empty
  | @names x y rest tail original accepted _ ih =>
    exact .names ((equivariant x y).trans accepted) ih
  | constant accepted _ ih => exact .constant accepted ih
  | application _ ih =>
    simp only [List.map_cons,rename_app]
    apply Alignment.application
    simpa only [List.map_append,finToList,List.map_map,Function.comp_def] using ih

theorem PartialBijection.rename {pairs : List (σ.vars × σ.vars)} (bijection : PartialBijection pairs)
    (r : σ.vars → σ.vars) (injective : Function.Injective r) :
    PartialBijection (σ := σ) (renamePairs r pairs) := by
  intro x y seen u v later
  obtain ⟨⟨first,second⟩,present,same⟩ := List.mem_map.mp seen
  obtain ⟨⟨left,right⟩,reached,other⟩ := List.mem_map.mp later
  cases same
  cases other
  have witness := bijection first second present left right reached
  exact ⟨fun eq => congrArg r (witness.mp (injective eq)),
    fun eq => congrArg r (witness.mpr (injective eq))⟩

#print axioms Alignment.rename
#print axioms PartialBijection.rename

end Mettapedia.Logic.LP.VariantMatching
