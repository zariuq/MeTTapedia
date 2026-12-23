module

public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags
public import Mathlib.Data.List.OfFn

/-!
# Material lists from the length and position container

The elements need not be well-founded. The positions are the
finite ordinals below the length, not addresses in a presentation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType

universe u

variable {A : Type u}

abbrev Sized (A : Type u) :=
  Σ n : ULift.{u} ℕ, ULift.{u} (Fin n.down) → A

def sized : List A ≃ Sized A :=
  List.equivSigmaTuple.trans {
    toFun x := ⟨⟨x.1⟩,fun i => x.2 i.down⟩
    invFun y := ⟨y.1.down,fun i => y.2 ⟨i⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }

variable (D : PresentedType A)

noncomputable def lists : PresentedType (List A) :=
  (ordinals.sum (fun n => (tags n.down).product fun _ => D)).relabel sized.symm

noncomputable def positions (xs : List A) : HSet.{u} :=
  ((tags xs.length).product fun _ => D).value fun i => xs.get i.down

theorem lists_value (xs : List A) :
    D.lists.value xs = HSet.kpair (NaturalOrdinalModel.ordinal xs.length) (D.positions xs) := by
  rw [lists,relabel_value,sum_value,Equiv.symm_symm]
  exact congrArg₂ HSet.kpair (ordinals_value xs.length) rfl

theorem get_mem (xs : List A) (i : Fin xs.length) :
    HSet.kpair (NaturalOrdinalModel.ordinal i.val) (D.value (xs.get i)) ∈ D.positions xs := by
  rw [← tags_value xs.length i]
  exact product_entry (tags xs.length) (fun _ => D) (fun j => xs.get j.down) ⟨i⟩

open NaturalOrdinalModel (ordinal)

theorem mem_positions (xs : List A) (z : HSet.{u}) :
    z ∈ D.positions xs ↔
      ∃ i : Fin xs.length, HSet.kpair (ordinal i.val) (D.value (xs.get i)) = z := by
  rw [positions,product_value,mem_functionGraph_iff]
  constructor
  · rintro ⟨⟨i⟩,h⟩
    exact ⟨i,by rwa [tags_value] at h⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i⟩,by rw [tags_value]⟩

theorem position_iff (xs : List A) (i : ℕ) (x : A) :
    HSet.kpair (ordinal i) (D.value x) ∈ D.positions xs ↔ xs[i]? = some x := by
  rw [mem_positions,List.getElem?_eq_some_iff]
  simp only [HSet.kpair_inj,NaturalOrdinalModel.ordinal_injective.eq_iff,D.value_injective.eq_iff]
  constructor
  · rintro ⟨⟨j,h⟩,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨i,h⟩,rfl,rfl⟩

theorem positions_injective : Function.Injective D.positions := by
  intro xs ys same
  apply List.ext_getElem?
  intro i
  have test (x : A) : xs[i]? = some x ↔ ys[i]? = some x := by
    rw [← position_iff D,← position_iff D,same]
  cases hx : xs[i]? with
  | none =>
    cases hy : ys[i]? with
    | none => rfl
    | some y => have := (test y).mpr hy; simp [hx] at this
  | some x => exact ((test x).mp hx).symm

end Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedType
