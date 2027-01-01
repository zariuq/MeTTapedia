module

public import Mettapedia.Languages.ProcessCalculi.MORK.OrderedBridgePolling

/-!
# Counting a stitched product without walking it

A factor contributes the values strictly below its root. Each non-root
end, including an end without a value, receives a copy of the following
factors. The focus itself contributes separately, according to the
completed factor if there is one. This gives affine composition on
counts. Siblings add, consecutive factors compose.

Work records input trie nodes visited by one traversal per factor.
A node shared at two paths may be visited twice. This conservative
count excludes arithmetic bit costs, navigation to the requested focus
and the construction of the factors themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure

open Mettapedia.OSLF.PathMap
open Mettapedia.OSLF.PathMap.Trie FTrie
open Mettapedia.Machines.Cursor.Polling
open ProductCursor (edges Edges graft graftEdges suffix)
open ZipperPolling (forest nodes)

/-- Below an edge the affine value at k counts the entries after
attaching a continuation with k non-root values. -/
@[ext] structure Summary where
  values : Nat
  ends : Nat
  work : Nat
  deriving DecidableEq, Repr

namespace Summary

def apply (s : Summary) (k : Nat) := s.values + s.ends * k

def beside (a b : Summary) : Summary :=
  ⟨a.values + b.values, a.ends + b.ends, a.work + b.work⟩

def thenDo (a b : Summary) : Summary :=
  ⟨a.apply b.values, a.ends * b.ends, a.work + b.work⟩

theorem parallel (a b : Summary) (n : Nat) :
    (a.beside b).apply n = a.apply n + b.apply n := by
  simp only [beside,apply,Nat.add_mul]
  omega

theorem serial (a b : Summary) (n : Nat) :
    (a.thenDo b).apply n = a.apply (b.apply n) := by
  simp [thenDo,apply,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- Blocks may be summarized independently and combined in any
parenthesization without changing counts or the input-node charge. -/
theorem associative (a b c : Summary) :
    (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) := by
  ext
  · exact serial ..
  · exact Nat.mul_assoc ..
  · exact Nat.add_assoc ..

end Summary

def bit (value : Option Unit) := if value.isSome then 1 else 0

mutual
  def scan : FTrie Unit → Summary
    | .empty => ⟨0,0,1⟩
    | .node v [] => ⟨bit v,1,1⟩
    | .node v (c::cs) =>
      let children := scanChildren (c::cs)
      ⟨bit v + children.values, children.ends, 1 + children.work⟩
  def scanChildren : Edges → Summary
    | [] => ⟨0,0,0⟩
    | (_,t)::ts => (scan t).beside (scanChildren ts)
end

def below (t : FTrie Unit) : Summary :=
  let strict := scanChildren (edges t)
  ⟨strict.values,strict.ends,1 + strict.work⟩

def chain : List (FTrie Unit) → Summary
  | [] => ⟨0,1,0⟩
  | t::ts => (below t).thenDo (chain ts)

theorem chain_append (a b : List (FTrie Unit)) :
    chain (a ++ b) = (chain a).thenDo (chain b) := by
  induction a with
  | nil => simp [chain,Summary.thenDo,Summary.apply]
  | cons t ts ih => rw [List.cons_append,chain,ih,chain,Summary.associative]

mutual
  theorem graft_size (t : FTrie Unit) (cs : Edges) :
      (graft cs t).entries.length = (scan t).apply (entriesChildren cs).length := by
    match t with
    | .empty => simp [graft,entries,scan,Summary.apply]
    | .node v [] =>
      cases v <;> simp [graft,entries,scan,Summary.apply,bit,Nat.add_comm]
    | .node v (c::ts) =>
      rw [graft,entries.eq_def,List.length_append,graft_edges_size,scan]
      cases v <;> simp [Summary.apply,bit,Nat.add_assoc]

  theorem graft_edges_size (ts cs : Edges) :
      (entriesChildren (graftEdges cs ts)).length =
        (scanChildren ts).apply (entriesChildren cs).length := by
    match ts with
    | [] => simp [graftEdges,entriesChildren,scanChildren,Summary.apply]
    | (_,t)::ts =>
      rw [graftEdges,entriesChildren,List.length_append,List.length_map,
        graft_size,graft_edges_size,scanChildren,Summary.parallel]
end

mutual
  private theorem reuse (t : FTrie Unit) : graft [] t = t := by
    match t with
    | .empty => rfl
    | .node _ [] => rfl
    | .node _ (c::ts) => rw [graft,reuse_edges]

  private theorem reuse_edges (ts : Edges) : graftEdges [] ts = ts := by
    match ts with
    | [] => rfl
    | (_,t)::ts => rw [graftEdges,reuse,reuse_edges]
end

theorem values (ts : Edges) :
    (scanChildren ts).values = (entriesChildren ts).length := by
  simpa only [reuse_edges,entriesChildren,List.length_nil,Summary.apply,
    Nat.mul_zero,Nat.add_zero] using (graft_edges_size ts []).symm

theorem suffix_size (ts : List (FTrie Unit)) :
    (entriesChildren (suffix ts)).length = (chain ts).values := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [suffix,chain,Summary.thenDo,Summary.apply,Nat.mul_zero,Nat.add_zero]
      exact (values _).symm
    | cons t' ts =>
      rw [suffix,graft_edges_size,ih]
      rfl

def count (pc : ProductCursor) : Nat :=
  (if pc.isVal then 1 else 0) + (chain (pc.active::pc.rest)).values

theorem count_exact (pc : ProductCursor) :
    count pc = (ProductCursor.snapshot pc).entries.length := by
  rw [count,← suffix_size]
  obtain ⟨done,t,ts⟩ := pc
  cases done with
  | none =>
    cases t with
    | empty =>
      cases ts <;> simp [ProductCursor.snapshot,ProductCursor.isVal,rootIsVal,rootVal?,
        entries,suffix,edges,graftEdges,entriesChildren]
    | node v cs =>
      cases v <;> simp [ProductCursor.snapshot,ProductCursor.isVal,rootIsVal,rootVal?,
        entries,Nat.add_comm]
  | some t =>
    cases e : t.rootVal? <;> simp [ProductCursor.snapshot,ProductCursor.isVal,
      rootIsVal,e,entries,Nat.add_comm]

/-- The arithmetic result equals the number of items observed by any
successfully exhausted traversal opened at this bridge position. -/
theorem observed (bc : BridgeProductCursorState) {keys}
    (seen : OrderedBridgePolling.Enumerates bc.snapshotSubspace keys) :
    count bc.focusedCursor = keys.length := by
  rw [count_exact,(OrderedBridgePolling.ordered _ _).mp seen]
  exact (List.length_map ..).symm

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure
