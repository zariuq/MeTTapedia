module

public import Mathlib.Logic.Function.DependsOn
public import Mettapedia.GSLT.Core.NonFactorization

/-! # Coordinates needed to recover an observation

An observer may separate assignments exactly by their values on a specified
set. A coordinate in that set is indispensable precisely when two assignments
can differ there. The statement includes singleton fibres and empty products.
-/

@[expose] public section

namespace Mettapedia.GSLT.Core.NonFactorization

variable {ι γ : Type*} {V : ι → Type*} {read : ((i : ι) → V i) → γ} {keys seen : Set ι}

/-- Coordinates with two possible readings are exactly the ones that can
witness failure of recovery from a smaller set. -/
theorem dependsOn_iff_varying_subset
    (separates : ∀ x y, read x = read y ↔ ∀ i ∈ keys, x i = y i) :
    DependsOn read seen ↔ {i | i ∈ keys ∧ ∃ x y : (j : ι) → V j, x i ≠ y i} ⊆ seen := by
  classical
  constructor
  · rintro determines i ⟨needed, x, y, different⟩
    by_contra missing
    have same : read x = read (Function.update x i (y i)) := determines fun j present => by
      have distinct : j ≠ i := fun same => missing (same ▸ present)
      rw [Function.update_of_ne distinct]
    exact different (by simpa using (separates ..).mp same i needed)
  · intro includes x y agree
    apply (separates ..).mpr
    intro i needed
    by_contra different
    exact different (agree i (includes ⟨needed, x, y, different⟩))

/-- For unrestricted assignments of a nontrivial type every coordinate can vary. -/
theorem dependsOn_iff_subset_of_eq_iff_eqOn {A : Type*} [Nontrivial A]
    {observe : (ι → A) → γ} (separates : ∀ x y, observe x = observe y ↔ Set.EqOn x y keys) :
    DependsOn observe seen ↔ keys ⊆ seen := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne A
  rw [dependsOn_iff_varying_subset separates]
  exact ⟨fun h i hi => h ⟨hi, fun _ => a, fun _ => b, ne⟩, fun h _ hi => h hi.1⟩

/-- A total recovery function is the usual coordinate dependence criterion
when its result type is inhabited. -/
theorem factors_domRestrict_iff_dependsOn [Nonempty γ] :
    Factors (seen.domRestrict (π := V)) read ↔ DependsOn read seen := by
  rw [dependsOn_iff_exists_comp]
  exact ⟨fun ⟨g, h⟩ => ⟨g, funext fun x => (h x).symm⟩,
    fun ⟨g, h⟩ => ⟨g, fun x => (congrFun h x).symm⟩⟩

example : DependsOn (id : (Unit → Unit) → (Unit → Unit)) ∅ ∧ ¬ (Set.univ : Set Unit) ⊆ ∅ := by
  constructor
  · intro x y _
    exact Subsingleton.elim _ _
  · intro includes
    exact includes (Set.mem_univ ())

end Mettapedia.GSLT.Core.NonFactorization
