module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchQueries

/-!
# The two quantified guard passes

The same member can occur at several outer positions and at every
inner position. Neither pass contributes a step obligation or
modifies the assignment for the next premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

def first (leg : Leg) := schematic.start (rule leg)
def second (leg : Leg) := schematic.next (first leg)
def third (leg : Leg) := schematic.next (second leg)
def testX (leg : Leg) := Premise.forAll "xs" "x" (ask leg "x")
def testY (leg : Leg) := Premise.forAll "xs" "y" (ask leg "y")
def tests (leg : Leg) := Premise.forAll "xs" "x" (testY leg)
def inside (leg : Leg) := schematic.localSites (second leg) "xs" "x" (testY leg)

variable {xs : List Pattern} (p : Phase)

theorem no_calls (xs : List Pattern) : xs.flatMap (fun _ => ([] : List Call)) = [] := by simp

set_option maxHeartbeats 1400000 in
theorem active (ok : Good xs) :
    Pair .rows (image p) source input.definition target output.definition
      (first none) (first (some p)) (initial xs) (initial xs)
      (testX none) (testX (some p)) (tested xs) [] := by
  rw [← no_calls xs]
  refine Pair.group (xs := xs) (k := .vec) (e := fun x => .base (atX xs x)) rfl
    (by cases p <;> rfl) ?_
  intro u mem
  refine ⟨atX xs u,test (x := "x") (u := u) rfl (viaX none xs u) rfl ?_
    (by cases p <;> rfl) (ok u mem)⟩
  rw [Native.Family.bind,translated]
  exact viaX (some p) _ _

def innerTests (xs : List Pattern) (x : Pattern) := Witness.forAll
  (xs.map fun y => .base (bindParameter (atX xs x) "y" y))

set_option maxHeartbeats 1400000 in
theorem nested (x : Pattern) (ok : Good xs) :
    Pair .rows (image p) source input.definition target output.definition
      (inside none) (inside (some p)) (atX xs x) (atX xs x)
      (testY none) (testY (some p)) (innerTests xs x) [] := by
  rw [← no_calls xs]
  refine Pair.group (xs := xs) (k := .vec)
    (e := fun y => .base (bindParameter (atX xs x) "y" y)) rfl (by cases p <;> rfl) ?_
  intro u mem
  refine ⟨bindParameter (atX xs x) "y" u,test (x := "y") (u := u) rfl
    (viaY none xs x u) rfl ?_ (by cases p <;> rfl) (ok u mem)⟩
  rw [Native.Family.bind,atX,Native.Family.bind,translated]
  exact viaY (some p) _ _ _

theorem repeated (ok : Good xs) :
    Pair .rows (image p) source input.definition target output.definition
      (second none) (second (some p)) (initial xs) (initial xs)
      (tests none) (tests (some p)) (nestedTests xs) [] := by
  rw [← no_calls xs]
  refine Pair.group (xs := xs) (k := .vec) (e := innerTests xs) rfl (by cases p <;> rfl) ?_
  exact fun x _ => ⟨_,nested p x ok⟩

#print axioms active
#print axioms repeated

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
