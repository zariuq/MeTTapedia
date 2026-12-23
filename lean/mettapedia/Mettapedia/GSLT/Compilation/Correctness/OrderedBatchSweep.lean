module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchLeaves

/-!
# Replaying every batch below a binder

The two query passes and the recursive pass are attached to the
actual matched rule and reduct. Body then binds the very same
derivation at depth one. No bound on batch length is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

variable (p : Phase) {x : Pattern} {xs : List Pattern}

def innerCall (xs : List Pattern) : Call := {sample xs with depth := 1}
def boxed (xs : List Pattern) := enclosed (sample xs)

theorem matched (leg : Leg) (xs : List Pattern) :
    schematic.matchLeft (rule leg) (beginEach leg (vec xs)) = [initial xs] := by
  cases leg with
  | none =>
    change [[("xs",liftBVars 0 0 (vec xs))]] = _
    rw [liftBVars_zero];rfl
  | some p =>
    cases p <;> change [[("xs",liftBVars 0 0 (vec xs))]] = _ <;> rw [liftBVars_zero] <;> rfl

theorem reduct (leg : Leg) (xs : List Pattern) :
    ruleReduct? (rule leg) (initial xs) .schematic = some (endEach leg (vec xs)) := by
  cases leg with
  | none =>
    change some (endEach none (liftBVars 0 0 (vec xs))) = _
    rw [liftBVars_zero]
  | some p =>
    cases p with
    | direct =>
      change some (endEach (some .direct) (liftBVars 0 0 (vec xs))) = _
      rw [liftBVars_zero]
    | front =>
      change some (endEach (some .front) (liftBVars 0 0 (vec xs))) = _
      rw [liftBVars_zero]
    | back =>
      change some (endEach (some .back) (liftBVars 0 0 (vec xs))) = _
      rw [liftBVars_zero]

theorem start (xs : List Pattern) :
    (image p).plan.term (sweep xs) = beginEach (some p) (vec (xs.map (image p).plan.term)) := by
  have eq := (image p).plan.natural.collectionAt .vec xs none
  unfold vec
  rw [← eq]
  cases p <;> rfl

theorem finish (xs : List Pattern) :
    (image p).plan.term (finished xs) = endEach (some p) (vec (xs.map (image p).plan.term)) := by
  have eq := (image p).plan.natural.collectionAt .vec xs none
  unfold vec
  rw [← eq]
  cases p <;> rfl

theorem sweep_whole (ok : Good xs) (d : Nat) :
    Whole .rows (image p) source input.definition target output.definition
      {sample xs with depth := d} (xs.map recursive) := by
  refine (series p ok).whole (i := 3) (x := sweep xs) (y := finished xs)
    source_rules.2.2 (target_rules p).2.2 ?_ ?_ (reduct none xs) ?_
  · exact (matched none xs).symm ▸ List.mem_cons_self
  · rw [start,translated,matched]
    exact List.mem_cons_self
  · rw [translated,finish]
    exact reduct _ _

theorem nested_call (x y : Pattern) (w : Witness) :
    Native.one .rows source input.definition body.frame (BindingField.initial x)
      BindingField.condition (BindingField.answer x y w) =
        some ([.step ⟨1,x,w,y⟩],BindingField.final x y) :=
  observed (c := ⟨1,x,w,y⟩) body.depth (body.request x y) (body.matched x y) (BindingField.Schema.resolved x y)

theorem body_step (xs : List Pattern) :
    Pair .rows (image p) source input.definition target output.definition body.frame body.frame
      (BindingField.initial (sweep xs)) (BindingField.final (sweep xs) (finished xs))
      BindingField.condition BindingField.condition
      (BindingField.answer (sweep xs) (finished xs) (sweepProof xs)) [innerCall xs] := by
  refine ⟨_,nested_call _ _ _,?_,rfl⟩
  let x := (image p).plan.term (sweep xs)
  let y := (image p).plan.term (finished xs)
  let w := (image p).plan.proof (sweepProof xs)
  exact observed (c := ⟨1,x,w,y⟩) body.depth (body.request x y)
    (body.matched x y) (BindingField.Schema.resolved x y)

theorem body_whole (xs : List Pattern) :
    Whole .rows (image p) source input.definition target output.definition
      (boxed xs) [innerCall xs] := by
  have seq := (body_step p xs).cons Series.nil
  refine seq.whole (i := 0) (x := body.wrap (sweep xs)) (y := body.wrap (finished xs))
    source_rules.1 (target_rules p).1 ?_ ?_ (body.reduct _ _) ?_
  · rw [body.head]
    exact List.mem_cons_self
  · have eq : (image p).plan.term (body.wrap (sweep xs)) =
        body.wrap ((image p).plan.term (sweep xs)) := by rfl
    rw [eq,body.head]
    exact List.mem_cons_self
  · exact body.reduct ((image p).plan.term (sweep xs)) ((image p).plan.term (finished xs))

theorem sweep_linked (ok : Good xs) (d : Nat) :
    Native.Linked .rows (image p) source input.definition target output.definition
      {sample xs with depth := d} := by
  refine (sweep_whole p ok d).linked ?_
  intro c mem
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  exact (discharged p (ok x hit)).linked (fun _ m => nomatch m)

theorem linked (ok : Good xs) :
    Native.Linked .rows (image p) source input.definition target output.definition (boxed xs) := by
  refine (body_whole p xs).linked ?_
  intro c mem
  rw [List.mem_singleton.mp mem]
  exact sweep_linked p ok 1

#print axioms sweep_whole
#print axioms body_whole
#print axioms linked

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
