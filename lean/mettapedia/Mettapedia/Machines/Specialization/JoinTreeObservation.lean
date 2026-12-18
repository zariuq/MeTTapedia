module

public import Mettapedia.Machines.Specialization.ScopedJoinTrees
public import Mettapedia.GSLT.Dynamics.CoherentRecords
import all Init.Data.List.Sort.Basic

/-!
# Reinterpreting an ordered join tree without enumerating its witnesses

Use the existing bottom-up semijoin reduction once. The retained buckets
can then be read under different annotations, including zero for a
withdrawn token. This programme preserves the chosen semiring reading,
not the ability to list derivations from the aggregate alone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.OrderedJoinTree

open Mettapedia.GSLT.Dynamics ConjunctiveRegionProvenance SupportProfiles

variable {Key Row Label : Type} {K : Type*} [CommSemiring K]
  (read : Label → Key → List Row) (tag : Row → K)

mutual

def reduce : Tree Key Row Label → Key → K
  | .node label cs, k =>
    ((read label k).map fun row => tag row * reduceChildren cs row).sum

def reduceChildren : Forest Key Row Label → Row → K
  | .nil, _ => 1
  | .cons sep t ts, r => reduce t (sep r) * reduceChildren ts r

end

theorem read_combine (ds es : List (List Row)) :
    interpretation tag (combine ds es) = interpretation tag ds * interpretation tag es := by
  induction ds with
  | nil => simp [combine,interpretation]
  | cons d ds ih =>
    simp only [combine, List.flatMap_cons, interpretation, List.map_append, List.sum_append,
      List.map_cons,List.sum_cons,add_mul,List.map_map,Function.comp_def,List.prod_append] at ih ⊢
    rw [List.sum_map_mul_left,ih]

theorem read_parent (children : Row → List (List Row)) (rows : List Row) :
    interpretation tag (rows.flatMap fun r => (children r).map (r :: ·)) =
      (rows.map fun r => tag r * interpretation tag (children r)).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.flatMap_cons,interpretation,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def,List.prod_cons] at ih ⊢
    rw [List.sum_map_mul_left,ih]

mutual

theorem reduce_exact : ∀ (t : Tree Key Row Label) (k : Key),
    reduce read tag t k = interpretation tag (enumerate read t k)
  | .node label cs, k => by
    rw [reduce,enumerate,read_parent]
    simp only [reduce_children_exact cs]

theorem reduce_children_exact : ∀ (ts : Forest Key Row Label) (r : Row),
    reduceChildren read tag ts r = interpretation tag (enumerateForest read ts r)
  | .nil, _ => by simp [reduceChildren,enumerateForest,interpretation]
  | .cons sep t ts, r => by
    rw [reduceChildren,enumerateForest,read_combine,reduce_exact t,
      reduce_children_exact ts]

end

variable [DecidableEq Key] (tables : PathJoin.Tables Key Row)

theorem prepared_reading (tree : Input Key Row) (k : Key) :
    reduce tables.read tag (prepare tables tree).1 k =
      interpretation tag (enumerate referenceBucket tree k) := by
  rw [reduce_exact,(prepare_exact tables tree).2]

variable {P : Type} [DecidableEq P] (uses : Row → List P)

def derivations (tree : Input Key Row) (k : Key) :=
  (enumerate referenceBucket tree k).map (List.flatMap uses)

def survivors (stored : Tree Key Row tables.State) (k : Key) (withdrawn : Finset P) :=
  reduce tables.read (fun row => ((uses row).map (CoherentRecords.present withdrawn)).prod)
    stored k

omit [DecidableEq P] in
theorem expand_marker (v : P → ℕ) (rows : List Row) :
    ((rows.flatMap uses).map v).prod =
      (rows.map fun row => ((uses row).map v).prod).prod := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp only [List.flatMap_cons,List.map_append,List.prod_append,ih,
      List.map_cons,List.prod_cons]

/-- A fixed prepared tree can be queried under any set of withdrawals.
Each row can itself cite many premises shared with other rows. -/
theorem survivors_exact (tree : Input Key Row) (k : Key) (r : Finset P) :
    survivors tables uses (prepare tables tree).1 k r =
      (retain List.toFinset r (derivations uses tree k)).length := by
  unfold survivors
  rw [prepared_reading, ← CoherentRecords.filtered_count]
  simp only [derivations, interpretation, List.map_map,Function.comp_def,expand_marker]

theorem indistinguishable (first second : Input Key Row) (k : Key) :
    (∀ r, survivors tables uses (prepare tables first).1 k r =
          survivors tables uses (prepare tables second).1 k r) ↔
      multiplicity List.toFinset (derivations uses first k) =
        multiplicity List.toFinset (derivations uses second k) := by
  simp only [survivors_exact,counts_exact]

namespace Controls

open ScopedJoinTrees
open ScopedJoinTrees.Controls (TestRow tuple originalRows leaf star bucketTable)

def review (row : TestRow) : List ℕ :=
  if row.1 = 10 ∨ row.1 = 20 then [row.1,70] else [row.1]

def examplePlan := (prepare bucketTable (compile Prod.snd
  (star (originalRows ++ [tuple 11 1 8 8]) leaf))).1

/-- Two occurrences with the same data remain two proofs.
Grant 70 is required by more than one child, including the sibling
of 11. Removing just 10 therefore differs from retracting 70. -/
theorem shared_grant :
    survivors bucketTable review examplePlan [] ∅ = 3 ∧
    survivors bucketTable review examplePlan [] {10} = 1 ∧
    survivors bucketTable review examplePlan [] {70} = 0 ∧
    survivors bucketTable review examplePlan [] {101} = 3 := by decide +kernel

end Controls
end Mettapedia.Machines.Specialization.OrderedJoinTree
