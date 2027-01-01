module

public import Mettapedia.Machines.Places.CanonicalSort

/-!
# Reusing a term comparison at a sort position

The order on modes has one proper inclusion. Identical ordinary
terms have the same sort form. The reverse requires additional
information about these particular terms. This remains true for
a pair recorded before its descendants have been checked, since
canonical spelling preserves the rank of the pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Canonical

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

variable {N : Type}

mutual
  theorem size_tree : ∀ t : Tree N, Images.count (form t) = Images.count t
    | .idx _ => rfl
    | .node h xs => by
      rw [form,Images.count,Images.count]
      split
      · rw [size_row]
      · rfl
  theorem size_row : ∀ xs : Row N, Images.countFields (parts xs) = Images.countFields xs
    | .nil => rfl
    | .cons _ _ _ => by rw [parts,Images.countFields,Images.countFields,size_tree,size_row]
end

theorem size_act (m : Bool) (x : Tree N) : Images.count (act m x) = Images.count x := by
  cases m with
  | false => rfl
  | true => exact size_tree x

def pair (m : Bool) (x y : Place N) : Request N × Request N := ((m,x),(m,y))

variable [DecidableEq N]

theorem rank (m : Bool) (x y : Place N) :
    machine.rank (pair m x y) = Images.count (Images.read x) + Images.count (Images.read y) := by
  change Images.count (act m (Images.read x)) + Images.count (act m (Images.read y)) = _
  rw [size_act,size_act]

/-- The stored pair and the requested pair can be different views.
Only their original images need match, in the same order. -/
theorem hit_iff {x y u v : Place N} (a b : Bool)
    (left : Images.read x = Images.read u) (right : Images.read y = Images.read v) :
    (pair a x y,pair b u v) ∈ machine.earlyRegion ↔
      (act a (Images.read x) = act a (Images.read y) →
       act b (Images.read x) = act b (Images.read y)) := by
  change (machine.Mismatch (pair b u v) →
    machine.Mismatch (pair a x y) ∧ machine.rank (pair a x y) ≤ machine.rank (pair b u v)) ↔ _
  rw [rank,rank,← left,← right,and_iff_left (Nat.le_refl _)]
  change (act b (Images.read u) ≠ act b (Images.read v) →
    act a (Images.read x) ≠ act a (Images.read y)) ↔ _
  rw [← left,← right]
  exact not_imp_not

theorem allowed {a b : Bool} (can : a ≤ b) {x y u v : Place N}
    (left : Images.read x = Images.read u) (right : Images.read y = Images.read v) :
    (pair a x y,pair b u v) ∈ machine.earlyRegion := by
  rw [hit_iff _ _ left right]
  cases a <;> cases b
  · exact id
  · exact fun same => congrArg form same
  · contradiction
  · exact id

/-- At least one name is needed to distinguish the two spellings. -/
theorem every_pair (symbol : N) (a b : Bool) :
    (∀ x y : Place N, (pair a x y,pair b x y) ∈ machine.earlyRegion) ↔ a ≤ b := by
  refine ⟨?_,fun can _ _ => allowed can rfl rfl⟩
  intro all
  cases a <;> cases b <;> try decide
  let u : Place N := ⟨.lift 0,0,.node (.nullary symbol) .nil⟩
  let v : Place N := ⟨.lift 0,0,.node (.bare symbol) .nil⟩
  have wrong := (hit_iff true false (x := u) (y := v) rfl rfl).mp (all u v) rfl
  exact False.elim (by cases wrong)

abbrev Item (N : Type) := Request N × Request N

/-- Each attempt starts with equal modes in its two views. The
window test checks this as well, so arbitrary table contents are safe. -/
def reuse (old now : Item N) : Bool :=
  old.1.1 == old.2.1 && now.1.1 == now.2.1 && decide (old.1.1 ≤ now.1.1) &&
    Images.machine.shared old.1.2 now.1.2 && Images.machine.shared old.2.2 now.2.2

theorem sound_window (keep : Item N → List (Item N) → Bool) (slots : Nat) :
    (History.window keep slots reuse).hits ⊆ machine.earlyRegion := by
  rintro ⟨⟨⟨a,x⟩,⟨c,y⟩⟩,⟨⟨b,u⟩,⟨d,v⟩⟩⟩ hit
  have yes := History.window_hits keep slots reuse hit
  simp only [Set.mem_ofPred_eq,reuse,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨rfl,rfl⟩,order⟩,left⟩,right⟩ := yes
  exact allowed order (Images.machine.shortcut x u left) (Images.machine.shortcut y v right)

end Mettapedia.Machines.SortSpelling.Canonical
