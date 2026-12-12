module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Completeness

/-!
# Reordered blocks

Two blocks are **reordered** when one is the other with its restrictions in another order and its components permuted
(`Reordered`). It is the exact form of similarity (`Similar`), whose components agree only up to their canonical
forms, and it implies similarity (`Reordered.similar`).

* Reordering is an equivalence (`Reordered.refl`, `symm`, `trans`) and a congruence for blocks side by side
  (`par_left`, `par_right`) and for restrictions added outside (`restrictOuter`).
* Blocks side by side commute (`par_comm`), so a permutation of the members of a bag reorders its block
  (`decomposeList_perm`).
* Renaming the variables past a block by a permutation reorders the block with restrictions added for them
  (`renameOuter_restrictOuter`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (liftIndex)

/-- **Two blocks reordered**: one is the other with its restrictions in another order and its components permuted. -/
def Reordered (first second : Prenex) : Prop :=
  first.count = second.count ∧ ∃ order, IsOrder first.count order ∧
    (first.components.map (rename (Prenex.permute first.count order))).Perm second.components

/-- `count` more restrictions outside a block. -/
def Prenex.restrictOuter (count : Nat) (form : Prenex) : Prenex := ⟨form.count + count, form.components⟩

namespace Reordered

theorem refl (form : Prenex) : Reordered form form :=
  ⟨rfl, List.range form.count, List.Perm.refl _, by rw [map_rename_permute_range]⟩

theorem of_eq {first second : Prenex} (equal : first = second) : Reordered first second :=
  equal ▸ refl first

/-- **Permuted components reorder a block.** -/
theorem of_perm {count : Nat} {first second : List Pattern} (permutation : first.Perm second) :
    Reordered ⟨count, first⟩ ⟨count, second⟩ :=
  ⟨rfl, List.range count, List.Perm.refl _, by rw [map_rename_permute_range]; exact permutation⟩

theorem trans {first second third : Prenex} (reordered : Reordered first second)
    (reordered' : Reordered second third) : Reordered first third := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  obtain ⟨countEq', order', isOrder', permutation'⟩ := reordered'
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count₂, secondComponents⟩ := second
  obtain ⟨count₃, thirdComponents⟩ := third
  simp only at countEq countEq' isOrder isOrder' permutation permutation'
  subst countEq countEq'
  refine ⟨rfl, order.map (Prenex.permute count order'), isOrder'.comp isOrder, ?_⟩
  have composed : firstComponents.map (rename (Prenex.permute count (order.map (Prenex.permute count order')))) =
      (firstComponents.map (rename (Prenex.permute count order))).map (rename (Prenex.permute count order')) := by
    rw [← permute_comp order' isOrder, List.map_map]
    exact List.map_congr_left fun component _ => (rename_comp _ _ component).symm
  rw [composed]
  exact (permutation.map _).trans permutation'

theorem symm {first second : Prenex} (reordered : Reordered first second) : Reordered second first := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count', secondComponents⟩ := second
  simp only at countEq isOrder permutation
  subst countEq
  have back : (firstComponents.map (rename (Prenex.permute count order))).map
      (rename (Prenex.permute count (inverse count order))) = firstComponents := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id firstComponents]
    refine List.map_congr_left fun component _ => ?_
    simp only [Function.comp, rename_comp, permute_inverse isOrder, rename_id, id]
  have mapped := permutation.symm.map (rename (Prenex.permute count (inverse count order)))
  rw [back] at mapped
  exact ⟨rfl, inverse count order, inverse_isOrder isOrder, mapped⟩

/-- **Reordered blocks are similar.** -/
theorem similar {block : Block} {fuel : Nat} {first second : Prenex} (reordered : Reordered first second) :
    Similar block fuel first second := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  exact Similar.of_order countEq isOrder permutation

/-- **A block beside reordered blocks keeps them reordered**, on either side. -/
theorem par_left {first second : Prenex} (reordered : Reordered first second) (other : Prenex) :
    Reordered (first.par other) (second.par other) := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count', secondComponents⟩ := second
  obtain ⟨others, otherComponents⟩ := other
  simp only at countEq isOrder permutation
  subst countEq
  refine ⟨rfl, List.range others ++ order.map (· + others), isOrder.after others, ?_⟩
  simp only [Prenex.par, List.map_append, List.map_map]
  rw [permute_after isOrder others, rename_shifted_lift, rename_shifted_lift_other (confined_permute isOrder)]
  refine List.Perm.append_right _ ?_
  rw [show liftBVars 0 others = rename (shiftAbove 0 others) from funext (liftBVars_eq_rename 0 others),
    ← List.map_map]
  exact permutation.map _

theorem par_right {first second : Prenex} (reordered : Reordered first second) (other : Prenex) :
    Reordered (other.par first) (other.par second) := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count', secondComponents⟩ := second
  obtain ⟨others, otherComponents⟩ := other
  simp only at countEq isOrder permutation
  subst countEq
  refine ⟨rfl, order ++ (List.range others).map (· + count), ?_, ?_⟩
  · show (order ++ (List.range others).map (· + count)).Perm (List.range (others + count))
    have swapped : (List.range others).map (· + count) = (List.range others).map (count + ·) :=
      List.map_congr_left fun _ _ => Nat.add_comm _ _
    rw [Nat.add_comm others count, List.range_add, swapped]
    exact isOrder.append_right _
  · have same : Prenex.permute (others + count) (order ++ (List.range others).map (· + count)) =
        fun index => if index < count then Prenex.permute count order index else index := by
      funext index
      have length := isOrder.length
      by_cases inside : index < count
      · rw [permute_of_lt (by simp [length]; omega) (by omega), permute_of_lt length inside,
          List.getElem_append_left (by simpa [length] using inside), ite_eq_left inside]
      · rw [ite_eq_right inside]
        by_cases within : index < others + count
        · rw [permute_of_lt (by simp [length]; omega) within,
            List.getElem_append_right (by simpa [length] using Nat.le_of_not_gt inside)]
          simp [length]
          omega
        · exact permute_of_ge _ within
    simp only [Prenex.par, List.map_append, List.map_map]
    refine List.Perm.append ?_ ?_
    · refine List.Perm.of_eq (List.map_congr_left fun component _ => ?_)
      simp only [Function.comp, liftBVars_eq_rename, rename_comp, same]
      congr 1
      funext index
      simp only [Function.comp, shiftAbove]
      split_ifs <;> omega
    · have commute : ((fun index => if index < count then Prenex.permute count order index else index) ∘
          shiftAbove count others) = shiftAbove count others ∘ Prenex.permute count order := by
        funext index
        simp only [Function.comp, shiftAbove]
        by_cases inside : index < count
        · simp [inside, permute_lt isOrder inside]
        · have outside : ¬ index + others < count := by omega
          simp only [inside, outside, ite_false, permute_ge isOrder (Nat.le_of_not_gt inside)]
      have target : (firstComponents.map ((rename fun index => if index < count then
            Prenex.permute count order index else index) ∘ liftBVars count others)) =
          (firstComponents.map (rename (Prenex.permute count order))).map (liftBVars count others) := by
        rw [List.map_map]
        refine List.map_congr_left fun component _ => ?_
        simp only [Function.comp, liftBVars_eq_rename, rename_comp, commute]
      rw [same, target]
      exact permutation.map _

/-- **Blocks side by side commute**, up to the order of their restrictions. -/
theorem par_comm (first second : Prenex) : Reordered (first.par second) (second.par first) := by
  obtain ⟨a, firstComponents⟩ := first
  obtain ⟨b, secondComponents⟩ := second
  refine ⟨by simp [Prenex.par]; omega, exchangeBlocks a b, ?_, ?_⟩
  · simpa [Prenex.par, Nat.add_comm] using exchangeBlocks_isOrder a b
  · have permuted : Prenex.permute (Prenex.par ⟨a, firstComponents⟩ ⟨b, secondComponents⟩).count (exchangeBlocks a b) =
        Prenex.permute (b + a) (exchangeBlocks a b) := by simp [Prenex.par, Nat.add_comm]
    rw [permuted, permute_exchangeBlocks]
    simp only [Prenex.par, List.map_append, List.map_map]
    have firstPart : (rename (fun index => if index < b then index + a else if index < b + a then index - b else index) ∘
        liftBVars 0 b) = liftBVars a b := by
      funext component
      simp only [Function.comp, liftBVars_eq_rename, rename_comp]
      congr 1
      funext index
      simp only [Function.comp, shiftAbove]
      split_ifs <;> omega
    have secondPart : (rename (fun index => if index < b then index + a else if index < b + a then index - b else index) ∘
        liftBVars b a) = liftBVars 0 a := by
      funext component
      simp only [Function.comp, liftBVars_eq_rename, rename_comp]
      congr 1
      funext index
      simp only [Function.comp, shiftAbove]
      split_ifs <;> omega
    rw [firstPart, secondPart]
    exact List.perm_append_comm

/-- **Restrictions added outside keep blocks reordered.** -/
theorem restrictOuter {first second : Prenex} (reordered : Reordered first second) (count : Nat) :
    Reordered (first.restrictOuter count) (second.restrictOuter count) := by
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  obtain ⟨inner, firstComponents⟩ := first
  obtain ⟨inner', secondComponents⟩ := second
  simp only at countEq isOrder permutation
  subst countEq
  refine ⟨rfl, order ++ (List.range count).map (· + inner), ?_, ?_⟩
  · show (order ++ (List.range count).map (· + inner)).Perm (List.range (inner + count))
    have swapped : (List.range count).map (· + inner) = (List.range count).map (inner + ·) :=
      List.map_congr_left fun _ _ => Nat.add_comm _ _
    rw [List.range_add, swapped]
    exact isOrder.append_right _
  · have same : Prenex.permute (inner + count) (order ++ (List.range count).map (· + inner)) =
        Prenex.permute inner order := by
      funext index
      have length := isOrder.length
      by_cases inside : index < inner
      · rw [permute_of_lt (by simp [length]) (by omega), permute_of_lt length inside,
          List.getElem_append_left (by simpa [length] using inside)]
      · rw [permute_of_ge order inside]
        by_cases within : index < inner + count
        · rw [permute_of_lt (by simp [length]) within,
            List.getElem_append_right (by simpa [length] using Nat.le_of_not_gt inside)]
          simp [length]
          omega
        · exact permute_of_ge _ within
    simp only [Prenex.restrictOuter]
    rw [same]
    exact permutation

end Reordered

/-- **Permuting the members of a bag reorders its block.** -/
theorem decomposeList_perm (block : Block) {first second : List Pattern} (permutation : first.Perm second) :
    Reordered (decomposeList block first) (decomposeList block second) := by
  induction permutation with
  | nil => exact .refl _
  | cons element _ recurse => exact recurse.par_right _
  | swap first second rest =>
      simp only [decomposeList]
      rw [← par_assoc, ← par_assoc]
      exact (Reordered.par_comm _ _).par_left _
  | trans _ _ first second => exact first.trans second

/-- **Renaming by a permutation the variables just past a block**, with restrictions added outside for them, reorders
the block: the renamed block, restricted, is the block restricted with its outer restrictions permuted. -/
theorem renameOuter_restrictOuter {count : Nat} {order : List Nat} (isOrder : IsOrder count order) (form : Prenex) :
    Reordered ((form.renameOuter (Prenex.permute count order)).restrictOuter count) (form.restrictOuter count) := by
  obtain ⟨inner, components⟩ := form
  refine ⟨rfl, List.range inner ++ (inverse count order).map (· + inner), ?_, ?_⟩
  · show (List.range inner ++ (inverse count order).map (· + inner)).Perm (List.range (inner + count))
    rw [List.range_add]
    refine List.Perm.append_left _ ?_
    have mapped := (inverse_isOrder isOrder).map (· + inner)
    have swapped : (List.range count).map (· + inner) = (List.range count).map (inner + ·) :=
      List.map_congr_left fun _ _ => Nat.add_comm _ _
    rw [← swapped]
    exact mapped
  · simp only [Prenex.renameOuter, Prenex.restrictOuter, List.map_map]
    have same : Prenex.permute (inner + count) (List.range inner ++ (inverse count order).map (· + inner)) =
        fun index => if index < inner then index else
          Prenex.permute count (inverse count order) (index - inner) + inner := by
      have := permute_after (inverse_isOrder isOrder) inner
      rw [Nat.add_comm count inner] at this
      exact this
    refine List.Perm.of_eq ?_
    conv_rhs => rw [← List.map_id components]
    refine List.map_congr_left fun component _ => ?_
    simp only [Function.comp, rename_comp, same, id]
    conv_rhs => rw [← rename_id component]
    congr 1
    funext index
    simp only [Function.comp, liftIndex, id]
    by_cases low : index < inner
    · simp [low]
    · have shifted : ¬ Prenex.permute count order (index - inner) + inner < inner := by omega
      simp only [low, shifted, ite_false, Nat.add_sub_cancel]
      have back := congrFun (permute_inverse isOrder) (index - inner)
      simp only [Function.comp, id] at back
      rw [back]
      omega

#print axioms Reordered.trans
#print axioms Reordered.par_comm
#print axioms decomposeList_perm
#print axioms renameOuter_restrictOuter

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks
