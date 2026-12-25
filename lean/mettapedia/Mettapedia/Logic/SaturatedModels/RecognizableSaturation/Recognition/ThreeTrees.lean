module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.PositiveWitness

/-!
# The language accepted for the blocked gate

The accepting language has three trees, although the certificate evaluates
all binary trees. Each non-sink state names one particular subtree.
-/

@[expose] public section

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private def subtree : ℕ → BTree
  | 9 => openingTree
  | 10 => box1 (bNum 1) openingTree
  | 11 => .pair .leaf openingTree
  | 12 => .pair .leaf (.pair .leaf openingTree)
  | 13 => box1 openingTree openingTree
  | n => bNum n

private theorem transition :
    ∀ i j : Fin 15, let k := blockedGateWitness.step i j
      k ≠ 14 → i.val ≠ 14 ∧ j.val ≠ 14 ∧ subtree k = .pair (subtree i) (subtree j) := by
  decide +kernel

private theorem unique_subtree (t : BTree) :
    blockedGateWitness.evalTree t ≠ 14 → subtree (blockedGateWitness.evalTree t) = t := by
  have bound (x : BTree) : blockedGateWitness.evalTree x < 15 :=
    blockedGateWitness.evalTree_lt (by decide +kernel) x
  induction t with
  | leaf => exact fun _ => rfl
  | pair a b ha hb =>
    intro h
    obtain ⟨hl, hr, hk⟩ := transition ⟨_, bound a⟩ ⟨_, bound b⟩ h
    exact hk.trans (congrArg₂ BTree.pair (ha hl) (hb hr))

private theorem accepting : ∀ i : Fin 15, blockedGateWitness.in0.getD i.val false = true →
    i.val = 8 ∨ i.val = 10 ∨ i.val = 13 := by decide +kernel

/-- Exact, for every input tree; there is no bound on its height. -/
theorem blockedGateMachine_three_trees (t : BTree) :
    blockedGateWitness.sepBool t = true ↔
      t = bNum 8 ∨ t = box1 (bNum 1) openingTree ∨ t = box1 openingTree openingTree := by
  constructor
  · intro h
    have hb : blockedGateWitness.evalTree t < 15 :=
      blockedGateWitness.evalTree_lt (by decide +kernel) t
    have cases : blockedGateWitness.evalTree t = 8 ∨ blockedGateWitness.evalTree t = 10 ∨
        blockedGateWitness.evalTree t = 13 := accepting ⟨_, hb⟩ h
    have ht := unique_subtree t (by omega)
    rcases cases with h8 | h10 | h13
    · rw [h8] at ht
      exact .inl ht.symm
    · rw [h10] at ht
      exact .inr (.inl ht.symm)
    · rw [h13] at ht
      exact .inr (.inr ht.symm)
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- The same closed question in both inputs. -/
def resetQuery : BTree := reset1 openingTree

theorem openGateMachine_forces (I : Structure) (h : Theory openGateMachine ⟨true, true, true⟩ I) :
    I.sep (term I resetQuery) := by
  exact h.sep_of_reach rfl ⟨3, by decide +kernel⟩

private theorem easy_silent : GateObs.silent.holds blockedGateMachine resetQuery := by
  apply silent_of_step (by decide +kernel) (by decide +kernel)
  apply silent_of_step (by decide +kernel) (by decide +kernel)
  exact silent_of_fixed (by decide +kernel) (by decide +kernel) (by decide +kernel)

def three (x : BTree) : Prop := blockedGateWitness.sepBool x = true

/-- Only one bit of the interpretation changes; both models are computable. -/
theorem blockedGateMachine_one_bit :
    let plus := fun x => three x ∨ x = resetQuery
    Theory blockedGateMachine ⟨true, true, true⟩ (data blockedGateMachine three) ∧
    Theory blockedGateMachine ⟨true, true, true⟩ (data blockedGateMachine plus) ∧
    ComputableModel (data blockedGateMachine three) ∧ ComputableModel (data blockedGateMachine plus) ∧
    ¬ three resetQuery ∧ plus resetQuery := by
  intro plus
  have hd := System.deterministic_of_check blockedGateMachine_check
  obtain ⟨h0, h1, hm, hc⟩ := certifyPartition_sound hd blockedGateMachine_certified
  have ok : Theory blockedGateMachine ⟨true, true, true⟩ (data blockedGateMachine plus) := by
    refine (data_theory_iff hd _ _).mpr ⟨fun _ x h => Or.inl (h0 x h), ?_⟩
    rintro _ x hx (h | rfl)
    · exact Bool.false_ne_true ((h1 x hx).symm.trans h)
    · exact easy_silent.2 hx
  have hp : PrimrecPred plus := by
    simp only [plus, three, blockedGateMachine_three_trees]
    repeat' first | apply PrimrecPred.or | exact Primrec.eq.comp Primrec.id (Primrec.const _)
  exact ⟨hm, ok, hc, data_computable hp.computablePred, by unfold three; decide +kernel, Or.inr rfl⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.blockedGateMachine_three_trees

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.openGateMachine_forces
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.blockedGateMachine_one_bit
