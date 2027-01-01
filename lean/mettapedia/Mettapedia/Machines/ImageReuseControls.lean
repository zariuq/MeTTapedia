module

public import Mettapedia.Machines.LiveImageRegions
public import Mettapedia.Machines.RetainedImageCost
public import Mettapedia.Machines.Places.ValueAgreement

/-!
# Separating examples for the admission and cost of image comparisons
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed.BindingTrees
open Binders

abbrev Tree := Term Nat
abbrev Input := Binders.View Tree

def leaf (n : Nat) : Tree := .node n .nil
def beneath (n : Nat) (x : Tree) : Tree := .node 2 (.cons n x .nil)
def twice (x : Tree) : Tree := .node 5 (.cons 0 x (.cons 0 x .nil))
def plain (x : Tree) : Input := ⟨.apply [], 0, x⟩
def openOne (x v : Tree) : Input := ⟨.apply [v], 0, x⟩

def actionCode : Action Tree → Sum Nat (List Tree)
  | .lift n => .inl n
  | .apply values => .inr values

def descriptor (x : Input) := (actionCode x.action, x.cut, x.term)

theorem descriptor_injective : Function.Injective descriptor := by
  rintro ⟨a, i, t⟩ ⟨b, j, u⟩
  cases a <;> cases b <;> simp [descriptor, actionCode]

local instance : DecidableEq Tree := fun a b =>
  decidable_of_iff (SingleSort.encode a = SingleSort.encode b) SingleSort.encode_injective.eq_iff
local instance : DecidableEq Input := fun a b =>
  decidable_of_iff (descriptor a = descriptor b) descriptor_injective.eq_iff

def memos (n : Nat) := History.window (V := Input) (fun _ _ => true) n
    (fun p q => decide (p = q))

theorem safe (n : Nat) : (memos n).hits ⊆ Images.machine.earlyRegion := by
  rintro ⟨p, q⟩ hit
  have eq : decide (p = q) = true := History.window_hits _ _ _ hit
  cases of_decide_eq_true eq
  exact Images.machine.same_images rfl rfl

def left : Input := openOne (twice (beneath 0 (.idx 0))) (leaf 6)
def right : Input := plain (twice (beneath 0 (leaf 6)))

/-- Four visits suffice with the retaining policy. Evicting a shared
parent in favor of its child costs an additional visit. -/
theorem eviction :
    Images.machine.attempt (History.afterSplit Input) 2 4 left right = true ∧
    Images.machine.attempt (memos 1) 2 4 left right = false ∧
    Images.machine.attempt (memos 1) 2 5 left right = true ∧
    Images.read left = Images.read right := by decide +kernel

def wrong (i : Nat) : Input := plain (beneath 0 (leaf i))

/-- This deliberately bad key records the final Boolean alone. It
identifies two false comparisons on the same descent, allowing the
smaller one to discharge itself through its parent. -/
def answer (p : Input × Input) := Images.same (Images.read p.1) (Images.read p.2)
def unsound := History.window (fun _ _ => true) 1 (fun p q => answer p == answer q)

theorem circular :
    Images.machine.attempt unsound 1 2 (wrong 4) (wrong 8) = true ∧
      Images.read (wrong 4) ≠ Images.read (wrong 8) := by decide +kernel

theorem excluded : ¬ unsound.hits ⊆ Images.machine.earlyRegion := by
  intro allowed
  exact circular.2 (Images.machine.attempt_sound unsound allowed circular.1)

/-- The arity of an edge is observable even when it binds an unused variable. -/
theorem distinct_arities :
    (Images.identifiers SingleSort.encode SingleSort.encode_injective).inspect
      (fun _ _ => true) 1 1 [(plain (beneath 0 (leaf 3)), plain (beneath 1 (leaf 3)))] =
      some false := by decide +kernel

theorem not_a_verdict :
    (Images.identifiers SingleSort.encode SingleSort.encode_injective).inspect
      (fun _ _ => true) 2 0 [(left, right)] = none ∧
    (Images.identifiers SingleSort.encode SingleSort.encode_injective).inspect
      (fun _ _ => false) 2 3 [(wrong 4, wrong 8)] = none := by decide +kernel

theorem open_only_at_zero :
    Plans.direct (slots [.idx 7, .idx 8]) (Plans.prepare 0 (beneath 0 (.idx 0))) =
      fill [.idx 7, .idx 8] 0 (beneath 0 (.idx 0)) ∧
    Plans.direct (slots [.idx 7, .idx 8]) (Plans.prepare 0 (beneath 1 (.idx 1))) ≠
      fill [.idx 7, .idx 8] 0 (beneath 1 (.idx 1)) ∧
    Plans.direct (slots [leaf 7, .idx 8]) (Plans.prepare 0 (beneath 1 (.idx 1))) =
      fill [leaf 7, .idx 8] 0 (beneath 1 (.idx 1)) := by decide +kernel

/-- An application can change its operator. The first field of this
signature holds the operator expression, rather than a rigid symbol. -/
def call (op : Tree) : Tree := .node 0 (.cons 0 op (.cons 0 (leaf 7) .nil))

theorem moving_head :
    (.idx 0 : Tree) ≠ leaf 3 ∧
      Images.read (openOne (call (.idx 0)) (leaf 3)) = Images.read (plain (call (leaf 3))) := by
  decide +kernel

end Mettapedia.Machines.ImageAgreement.Controls
