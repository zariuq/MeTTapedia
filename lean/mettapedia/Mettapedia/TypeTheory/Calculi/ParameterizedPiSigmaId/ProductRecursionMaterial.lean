module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.PresentedTags

/-!
# Material values at simple product types

Products use actual ordered pairs in the graph model. The shape code
specifies both the scoped expression and its carrier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion

open Mettapedia.TypeTheory.MaterialSets.Hypersets

noncomputable def SortKey.present : (a : SortKey) → PresentedType a.Value
  | .number => PresentedType.ordinals.{0}.relabel Equiv.ulift
  | .pair a b =>
    (PresentedType.sum (B := fun _ => b.Value) a.present (fun _ => b.present)).relabel
      (Equiv.sigmaEquivProd _ _)

theorem number_at (n : ℕ) :
    SortKey.number.present.value n = NaturalOrdinalModel.ordinal n := by
  erw [SortKey.present,PresentedType.relabel_value]
  exact PresentedType.ordinals_value n

theorem pair_at {a b : SortKey} (x : a.Value) (y : b.Value) :
    (a.pair b).present.value (x,y) = HSet.kpair (a.present.value x) (b.present.value y) := by
  erw [SortKey.present,PresentedType.relabel_value,PresentedType.sum_value]
  rfl

theorem number_injective : Function.Injective numeral := by
  intro n
  induction n with
  | zero =>
    intro k h
    cases k <;> simp [numeral] at h ⊢
  | succ n ih =>
    intro k h
    cases k with
    | zero => simp [numeral] at h
    | succ k => exact congrArg Nat.succ (ih (Tm.app.inj h).2)

theorem value_injective (a : SortKey) : Function.Injective (value a) := by
  induction a with
  | number => exact number_injective
  | pair a b ha hb =>
    intro x y e
    simp only [value,Tm.pair.injEq] at e
    exact Prod.ext (ha e.1) (hb e.2)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ProductRecursion
