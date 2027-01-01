module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchGroups

/-!
# The quantified recursive pass

The earlier guards constrain the data. At each allowed member the
actual occurrence match for the receiving step is checked, including
the two uses of x by Pair and the unchanged surrounding assignment.
The pass leaves one recursive obligation for each member in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

def perform (xs : List Pattern) (x : Pattern) :=
  Witness.premiseStep (leaf x) (ret x) [("x",x)] (atX xs x)

def allSteps (leg : Leg) := Premise.forAll "xs" "x" (move leg)
def memberStep (leg : Leg) := schematic.localSites (third leg) "xs" "x" (move leg)

variable (p : Phase) {x : Pattern} {xs : List Pattern}

theorem atom_cases (ok : x ∈ eligible none) : x = a ∨ x = b := by
  change x ∈ [a,b] at ok
  simpa using ok

theorem observed {s : Frame} {bs ms z : Bindings} {l r : Pattern} {c : Call}
    {E : RelationEnv} {L : LanguageDef.Source} {v : Native.View}
    (depth : schematic.level s (.congruence l r) = c.depth)
    (req : schematic.request? s bs c.depth l z = some c.start)
    (out : schematic.outputs s c.depth r c.finish (schematic.enter? bs l z) = [ms])
    (done : schematic.resolve? bs l ms z = some z) :
    Native.one v E L s bs (.congruence l r) (.premiseStep c.proof c.finish ms z) =
      some ([.step c],z) := by
  obtain ⟨d,x,w,y⟩ := c
  simp only [Native.one,extract,stepEndpoints,Option.bind_eq_bind,Option.bind_some]
  simp only at depth req out done
  simp [depth,req,out,done,guard]

set_option maxHeartbeats 1300000 in
theorem leaf_obligation (xs : List Pattern) (ok : x ∈ eligible none) :
    Pair .rows (image p) source input.definition target output.definition
      (memberStep none) (memberStep (some p)) (atX xs x) (atX xs x)
      (move none) (move (some p)) (perform xs x) [recursive x] := by
  refine ⟨[.step (recursive x)],?_,?_,rfl⟩
  · rcases atom_cases ok with rfl | rfl <;> apply observed (c := recursive _) <;> rfl
  · rcases atom_cases ok with rfl | rfl <;> cases p <;>
      apply observed (c := (image _).plan.send (recursive _)) <;> rfl

theorem steps (ok : Good xs) :
    Pair .rows (image p) source input.definition target output.definition
      (third none) (third (some p)) (initial xs) (initial xs)
      (allSteps none) (allSteps (some p)) (performed xs) (xs.map recursive) := by
  have eq : xs.map recursive = xs.flatMap (fun x => [recursive x]) := by
    clear ok
    induction xs <;> simp [*]
  rw [eq]
  refine Pair.group (xs := xs) (k := .vec) (e := perform xs) rfl (by cases p <;> rfl) ?_
  exact fun x mem => ⟨_,leaf_obligation p xs (ok x mem)⟩

set_option maxHeartbeats 1300000 in
theorem discharged (ok : x ∈ eligible none) :
    Whole .rows (image p) source input.definition target output.definition (recursive x) [] := by
  exact Series.whole (x := .apply "Step" [x]) (y := ret x)
    (bs := [("x",x)]) (ws := []) (i := 2)
    (Series.nil (s := schematic.start (stepRule none)) (t := schematic.start (stepRule (some p))))
    source_rules.2.1 (target_rules p).2.1
    (by rcases atom_cases ok with rfl | rfl <;> exact List.mem_cons_self)
    (by rcases atom_cases ok with rfl | rfl <;> cases p <;> exact List.mem_cons_self)
    (by rcases atom_cases ok with rfl | rfl <;> rfl)
    (by rcases atom_cases ok with rfl | rfl <;> cases p <;> rfl)

theorem series (ok : Good xs) :
    Series .rows (image p) source input.definition target output.definition
      (first none) (first (some p)) (initial xs) (initial xs)
      (rule none).premises (rule (some p)).premises
      [tested xs,nestedTests xs,performed xs] (xs.map recursive) := by
  have pass := (active p ok).cons ((repeated p ok).cons ((steps p ok).cons Series.nil))
  rw [List.append_nil,List.nil_append,List.nil_append] at pass
  exact pass

#print axioms series
#print axioms discharged

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
