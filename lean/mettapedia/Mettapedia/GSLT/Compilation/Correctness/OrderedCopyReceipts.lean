module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopySubstitution
public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionTransport

/-!
# Selected conversion receipts along a copying phase

The phase changes the requested tuple, the actual answer, its
representative, the matched assignment and the typed declaration
site. It transports both internal conversions of a recursive call
and the presentation submitted for matching. No substitute proof
is chosen from the erasure of the receiving witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

variable {I J R : Type} (d e : Phase) (before : I → Nat) (after : J → Nat)
    (site : I → J) (next : J → R)

mutual
def receipt : Receipt I → Receipt J
  | .rule i bs ws => .rule (site i) (Expansion.values d.image.plan.term bs)
      (records (d.copies (before i)) 0 ws)
  | .fresh bs => .fresh (Expansion.values d.image.plan.term bs)
  | .query q bs => .query (d.image.query q) (Expansion.values d.image.plan.term bs)
  | .call p w ms z => .call (d.image.passage p) (receipt w) (Expansion.values d.image.plan.term ms)
      (Expansion.values d.image.plan.term z)
  | .each ws => .each (records Order.once 0 ws)

def records (k : Order.Counts) : Nat → List (Receipt I) → List (Receipt J)
  | _,[] => []
  | j,w :: ws => List.replicate (k j) (receipt w) ++ records k (j+1) ws
end

theorem records_expand (k : Order.Counts) (j : Nat) (ws : List (Receipt I)) :
    d.records before site k j ws = Order.expand k (d.receipt before site) j ws := by
  induction ws generalizing j with
  | nil => rfl
  | cons w ws ih => rw [records,Order.expand,ih]

theorem record_repeated (k : Order.Counts) (w : Receipt I) (ws : List (Receipt I)) (j n : Nat) :
    d.records before site k j (List.replicate n w ++ ws) =
      List.replicate (Order.span k j n) (d.receipt before site w) ++
      d.records before site k (j+n) ws := by
  rw [records_expand,records_expand,Order.repeated]

mutual
theorem receipt_comp (position : ∀ i, after (site i) = d.image.plan.site (before i)) : ∀ w,
    (d.comp e).receipt before (next ∘ site) w =
      e.receipt after next (d.receipt before site w)
  | .rule i bs ws => by
    rw [receipt,receipt,receipt,position]
    simp only [Function.comp_apply,comp,Image.comp,Plan.values_comp]
    exact congrArg (Receipt.rule _ _)
      (records_comp position (d.copies (before i)) (e.copies (d.image.plan.site (before i))) 0 ws)
  | .fresh .. => by simp only [receipt,comp,Image.comp,Plan.values_comp]
  | .query .. => by
    simp only [receipt,show (d.comp e).image = d.image.comp e.image from rfl,Image.query_comp,
      show (d.image.comp e.image).plan = d.image.plan.comp e.image.plan from rfl,Plan.values_comp]
  | .call .. => by
    simp only [receipt,receipt_comp position,show (d.comp e).image = d.image.comp e.image from rfl,
      Image.passage_comp,show (d.image.comp e.image).plan = d.image.plan.comp e.image.plan from rfl,
      Plan.values_comp]
  | .each ws => by
    rw [receipt,receipt,receipt]
    have eq := records_comp position Order.once Order.once 0 ws
    rw [Order.comp_once] at eq
    exact congrArg Receipt.each eq

theorem records_comp (position : ∀ i, after (site i) = d.image.plan.site (before i)) : ∀ (k l : Order.Counts) j ws,
    (d.comp e).records before (next ∘ site) (Order.comp k l) j ws =
      e.records after next l (Order.rank k j) (d.records before site k j ws)
  | _,_,_,[] => rfl
  | k,l,j,w :: ws => by
    rw [records,records,receipt_comp position,records_comp position,record_repeated,Order.rank];rfl
end

theorem repeated_witness (w : Receipt J) (ws : List (Receipt J)) (n : Nat) :
    Receipt.witnesses after (List.replicate n w ++ ws) =
      List.replicate n (w.witness after) ++ Receipt.witnesses after ws := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Receipt.witnesses,ih,List.replicate_succ,
      List.cons_append]

mutual
theorem witness (position : ∀ i, after (site i) = d.image.plan.site (before i)) : ∀ w, (d.receipt before site w).witness after = d.tree (w.witness before)
  | .rule .. => by rw [receipt,Receipt.witness,Receipt.witness,tree,position,witnesses position]
  | .fresh .. | .query .. => rfl
  | .call .. => by simp only [receipt,Receipt.witness,tree,witness position,Image.passage]
  | .each .. => by simp only [receipt,Receipt.witness,tree,witnesses position]

theorem witnesses (position : ∀ i, after (site i) = d.image.plan.site (before i)) : ∀ k j ws,
    Receipt.witnesses after (d.records before site k j ws) =
      d.trees k j (Receipt.witnesses before ws)
  | _,_,[] => rfl
  | k,j,w :: ws => by
    rw [records,Receipt.witnesses,trees,repeated_witness,witness position,witnesses position]
end

theorem occurrence {i : I} {ws : List (Receipt I)} {w : Receipt I} {n m : Nat}
    (seen : ws[n]? = some w) (origin : Order.Origin (d.copies (before i)) n m) :
    (d.records before site (d.copies (before i)) 0 ws)[m]? = some (d.receipt before site w) := by
  rw [records_expand]
  exact Order.index _ _ seen origin

#print axioms receipt_comp
#print axioms witness
#print axioms occurrence

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase
