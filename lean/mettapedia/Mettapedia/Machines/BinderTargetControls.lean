module

public import Mettapedia.Machines.BinderTargetCost

/-!
# Repeated slots at different binder depths

All rows in this example are arbitrary open terms. Equating the
raw indices would accept capture and reject a legitimate repetition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans.Target.Examples

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.ReadOnlyQuery.Equality

abbrev T := Term Nat

def pair (x y : T) : T := .node 0 (.cons 1 x (.cons 2 y .nil))
def a : T := .node 1 .nil
def b : T := .node 2 .nil

def repeatSlot := prepare 0 (pair (.idx 1) (.idx 2))
def separate := prepare 0 (pair (.idx 1) (.idx 3))

def observe (p : Plan Nat) (goal : T) (args : List T) :=
  let v := ReadOnlyQuery.run (slots args) (ask args.length p goal)
  (v.answer,v.reads.map Prod.fst)

/-- A different binding depth changes the expected index. The row
does not participate in rejecting the two impossible targets. -/
theorem repeated :
    observe repeatSlot (pair (.idx 1) (.idx 2)) [.idx 0] = (true,[0]) ∧
    observe repeatSlot (pair (.idx 0) (.idx 2)) [.idx 0] = (false,[]) ∧
    observe repeatSlot (pair (.idx 1) (.idx 3)) [.idx 0] = (false,[]) ∧
    observe repeatSlot (pair (.idx 1) (.idx 2)) [.idx 1] = (false,[0]) := by
  decide +kernel

/-- Slot one is beyond a one-element row. It refers to the first
outer variable, under two binders. -/
theorem rigid :
    observe separate (pair a (.idx 2)) [a] = (true,[0]) ∧
    observe separate (pair a (.idx 3)) [a] = (false,[]) ∧
    observe separate (pair a (.idx 3)) [a,.idx 1] = (true,[0,1]) := by
  decide +kernel

theorem order_matters :
    observe separate (pair a b) [a,b] = (true,[0,1]) ∧
    observe separate (pair a b) [b,b] = (false,[0]) ∧
    observe separate (pair a b) [a,a] = (false,[0,1]) ∧
    minimum 2 separate (pair a b) (slots [a,a]) = 1 := by
  decide +kernel

theorem incompatible_orders :
    ¬ ∃ q, Best (image 2 separate) (pair a b) q := by
  rw [uniform]
  decide +kernel

theorem one_order :
    ∃ q, Best (image 2 repeatSlot) (pair a a) q := by
  rw [uniform]
  decide +kernel

end Mettapedia.Machines.Delayed.BindingTrees.Plans.Target.Examples
