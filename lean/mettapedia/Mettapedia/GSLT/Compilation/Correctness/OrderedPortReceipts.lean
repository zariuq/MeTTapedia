module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortTemplates

/-!
# Arity-changing transport of complete typed receipts

Every chosen raw reply has one corresponding query record in the
receiving proof, even when its arity changes. Visits and the native
witness projection agree with the original operation transformation.
Query records retain the extra field-level information.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields.Action

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

variable {I J R : Type} (f g : Action) (site : I → J) (next : J → R)

mutual
def tree : Receipt I → Receipt J
  | .rule i bs ws => .rule (site i) (Expansion.values f.syntaxMap.plan.term bs) (forest ws)
  | .fresh bs => .fresh (Expansion.values f.syntaxMap.plan.term bs)
  | .query q bs => .query (f.query q) (Expansion.values f.syntaxMap.plan.term bs)
  | .call p w ms z => .call (f.syntaxMap.passage p) (tree w)
      (Expansion.values f.syntaxMap.plan.term ms) (Expansion.values f.syntaxMap.plan.term z)
  | .each ws => .each (forest ws)

def forest : List (Receipt I) → List (Receipt J)
  | [] => []
  | w :: ws => tree w :: forest ws
end

mutual
def queries : Receipt I → List Query
  | .rule _ _ ws | .each ws => queryList ws
  | .fresh .. => []
  | .query q .. => [q]
  | .call _ w .. => queries w

def queryList : List (Receipt I) → List Query
  | [] => []
  | w :: ws => queries w ++ queryList ws
end

def approved (w : Receipt I) := (queries w).all f.checks

mutual
theorem tree_comp : ∀ w, (f.comp g).tree (next ∘ site) w = g.tree next (f.tree site w)
  | .rule .. => by
    simp only [tree,forest_comp,show (f.comp g).syntaxMap.plan = f.syntaxMap.plan.comp g.syntaxMap.plan from rfl,Plan.values_comp,Function.comp_apply]
  | .fresh .. => by simp only [tree,comp,Image.comp,Plan.values_comp]
  | .query .. => by simp only [tree,query_comp,show (f.comp g).syntaxMap.plan = f.syntaxMap.plan.comp g.syntaxMap.plan from rfl,Plan.values_comp]
  | .call .. => by
    simp only [tree,tree_comp,show (f.comp g).syntaxMap = f.syntaxMap.comp g.syntaxMap from rfl,
      Image.passage_comp,show (f.syntaxMap.comp g.syntaxMap).plan =
        f.syntaxMap.plan.comp g.syntaxMap.plan from rfl,Plan.values_comp]
  | .each .. => by simp only [tree,forest_comp]

theorem forest_comp : ∀ ws,
    (f.comp g).forest (next ∘ site) ws = g.forest next (f.forest site ws)
  | [] => rfl
  | _ :: _ => by simp only [forest,tree_comp,forest_comp]
end

mutual
theorem observed : ∀ w, queries (f.tree site w) = (queries w).map f.query
  | .rule .. | .each .. => by simp only [tree,queries,observedList]
  | .fresh .. | .query .. => rfl
  | .call _ w .. => observed w

theorem observedList : ∀ ws, queryList (f.forest site ws) = (queryList ws).map f.query
  | [] => rfl
  | _ :: _ => by simp only [forest,queryList,observed,observedList,List.map_append]
end

theorem approved_comp (w : Receipt I) :
    (f.comp g).approved w ↔ f.approved w ∧ g.approved (f.tree site w) := by
  simp only [approved,observed,List.all_map,List.all_eq_true,checks_comp,
    Function.comp_apply,forall_and]

mutual
theorem witness (idx : J → Nat) : ∀ w,
    (f.tree site w).witness idx = (f.syntaxMap.tree site w).witness idx
  | .rule .. => by simp only [tree,Image.tree,Receipt.witness,witnesses idx]
  | .fresh .. | .query .. => rfl
  | .call .. => by simp only [tree,Image.tree,Receipt.witness,witness idx]
  | .each .. => by simp only [tree,Image.tree,Receipt.witness,witnesses idx]

theorem witnesses (idx : J → Nat) : ∀ ws,
    Receipt.witnesses idx (f.forest site ws) =
      Receipt.witnesses idx (f.syntaxMap.forest site ws)
  | [] => rfl
  | _ :: _ => by simp only [forest,Image.forest,Receipt.witnesses,witness idx,witnesses idx]
end

mutual
theorem calls : ∀ w, (f.tree site w).ports.queries = w.ports.queries.map f.use
  | .rule .. | .each .. => by simp only [tree,Receipt.ports,callsList]
  | .fresh .. | .query .. => rfl
  | .call .. => by simp [tree,Receipt.ports,Receipt.join,calls]

theorem callsList : ∀ ws, (Receipt.obligations (f.forest site ws)).queries =
    (Receipt.obligations ws).queries.map f.use
  | [] => rfl
  | _ :: _ => by simp [forest,Receipt.obligations,Receipt.join,calls,callsList]
end

mutual
theorem direct_tree (m : Image) : ∀ w, (direct m).tree site w = m.tree site w
  | .rule .. => by rw [tree,Image.tree,direct_forest m];rfl
  | .fresh .. | .query .. => rfl
  | .call .. => by rw [tree,Image.tree,direct_tree m];rfl
  | .each .. => by rw [tree,Image.tree,direct_forest m]

theorem direct_forest (m : Image) : ∀ ws, (direct m).forest site ws = m.forest site ws
  | [] => rfl
  | _ :: _ => by simp only [forest,Image.forest,direct_tree m,direct_forest m]
end

theorem identity_tree (w : Receipt I) : (direct .identity).tree id w = w :=
  (direct_tree id _ _).trans (Image.tree_id w)

#print axioms tree_comp
#print axioms approved_comp
#print axioms calls
#print axioms witness
#print axioms identity_tree

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields.Action
