module

public import Mettapedia.OSLF.PathMap.Trie.ZipperPolling
public import Mettapedia.OSLF.PathMap.Trie.EntriesKeys
public import Mettapedia.OSLF.PathMap.Trie.LookupEntries

/-!
# Opening a Huet zipper for iteration

There are two legitimate openings. A rooted subspace starts at the
focus with relative keys and cannot leave it. A continued traversal
starts at that same focus with absolute keys, then visits the right
siblings of each ancestor. The discarded part of the Huet context is
exactly the prefix already passed. This includes any values stored at
interior ancestors.

The key order here is the trie's own child order. Sortedness is only
needed for the converse from enumerated occurrences to keyed lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.Trie.ZipperPolling

open Mettapedia.Machines.Cursor.Polling

variable {V : Type}

/-- Retaining only a frame's incoming byte and right sibling list
removes the need to reconstruct visited subtrees. -/
def trim (cs : List (TrieCrumb V)) : Trail V :=
  cs.map fun c => (c.byte,c.rightSiblings)

def continueAt (z : HuetTrieZipper V) : State V := .enter z.focus (trim z.crumbs)

def focusAt (z : HuetTrieZipper V) : State V := start z.focus

theorem absolute (z : HuetTrieZipper V) : path (trim z.crumbs) = z.currentPath := by
  simp [path,trim,HuetTrieZipper.currentPath,List.map_map,Function.comp_def]

def here (v : Option V) : List (Entry V) :=
  match v with
  | none => []
  | some x => [([],x)]

def locate (trail : Trail V) (x : Entry V) : Entry V :=
  (path trail ++ x.1,x.2)

private theorem before_rows (cs : Trail V) (pre post : List (Entry V)) :
    remaining cs (pre ++ post) = pre.map (locate cs) ++ remaining cs post := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    cases x
    rw [List.cons_append,prepend,ih,List.map_cons,List.cons_append]
    rfl

private theorem children_append (cs ds : Children V) :
    FTrie.entriesChildren (cs ++ ds) = FTrie.entriesChildren cs ++ FTrie.entriesChildren ds := by
  induction cs with
  | nil => rfl
  | cons h cs ih =>
    cases h
    rw [List.cons_append,FTrie.entriesChildren,ih,FTrie.entriesChildren,List.append_assoc]

/-- This function is for the proof only. There is no need to evaluate
earlier entries to initialize the iterator. -/
def passed : List (TrieCrumb V) → List (Entry V)
  | [] => []
  | c::cs => passed cs ++
      (here c.parentVal ++ FTrie.entriesChildren c.leftSiblings).map (locate (trim cs))

private theorem partition (t : FTrie V) (cs : List (TrieCrumb V)) :
    (HuetTrieZipper.rebuild.go t cs).entries =
      passed cs ++ remaining (trim cs) t.entries := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨parent,left,b,right⟩
    rw [HuetTrieZipper.rebuild.go,ih,passed,List.append_assoc]
    congr 1
    simp only [trim,List.map_cons,remaining]
    rw [← before_rows]
    simp only [rejoinChildren,FTrie.entries, List.append_assoc,List.singleton_append,
      children_append,FTrie.entriesChildren,here]
    cases parent <;> rfl

theorem continuation (z : HuetTrieZipper V) :
    z.rebuild.entries = passed z.crumbs ++ visible (continueAt z) :=
  partition _ _

theorem from_root (t : FTrie V) (z : HuetTrieZipper V) (reached : ReachableFrom t z) :
    t.entries = passed z.crumbs ++ visible (continueAt z) := by
  rw [← rebuild_of_reachable t z reached,continuation]

/-- The suffix and the number of polls are fixed by the zipper. Both
are realized without traversing the prefix from the root again. -/
theorem continued (z : HuetTrieZipper V) :
    Reads pull .all (continueAt z) (cost (continueAt z))
      (z.rebuild.entries.drop (passed z.crumbs).length) .exhausted (.leave []) := by
  obtain ⟨n,t,h,_⟩ := live.drain (continueAt z)
  obtain ⟨rfl,rfl⟩ := exact_polls h
  rw [continuation,List.drop_left]
  exact h

theorem focused (z : HuetTrieZipper V) :
    Reads pull .all (focusAt z) (2 * nodes z.focus) z.focus.entries .exhausted (.leave []) :=
  drain _

theorem lookup_iff {t : FTrie V} (sorted : t.Sorted) (q : Path) (v : V) :
    (q,v) ∈ visible (start t) ↔ t.lookup q = some v :=
  ⟨t.entries_mem_lookup q v sorted,t.lookup_mem_entries q v⟩

theorem at_path {t : FTrie V} {z : HuetTrieZipper V} (reached : ReachableFrom t z)
    (sorted : z.focus.Sorted) (p : Path) (v : V) :
    (p,v) ∈ visible (focusAt z) ↔ t.lookup (z.currentPath ++ p) = some v := by
  rw [← focus_lookup_general t z reached]
  exact lookup_iff sorted p v

namespace Controls

def first : FTrie Nat := .node (some 6) []
def second : FTrie Nat := .node (some 6) []
def tree : FTrie Nat := .node (some 3) [(1,first),(2,second)]
def left : HuetTrieZipper Nat := ⟨first,[⟨some 3,[],1,[(2,second)]⟩]⟩

theorem openings :
    (HuetTrieZipper.fromRoot tree).descendByte 1 = some left ∧
    visible (focusAt left) = [([],6)] ∧
    visible (continueAt left) = [([1],6),([2],6)] ∧
    passed left.crumbs = [([],3)] ∧
    Reads pull .all (start tree) 6 [([],3),([1],6),([2],6)] .exhausted (.leave []) :=
  ⟨rfl,rfl,rfl,rfl,drain tree⟩

/-- Two differently valued children at one edge are enumerable as two
rows, but the second row has no corresponding successful lookup. -/
def duplicate : FTrie Nat :=
  .node none [(7,.node (some 3) []),(7,.node (some 4) [])]

theorem uniqueness_matters :
    ([7],4) ∈ visible (start duplicate) ∧ duplicate.lookup [7] = some 3 ∧ ¬duplicate.Sorted := by
  have mem : ([7],4) ∈ visible (start duplicate) := by decide +kernel
  have hit : duplicate.lookup [7] = some 3 := rfl
  refine ⟨mem,hit,fun sorted => ?_⟩
  have other := (lookup_iff sorted _ _).mp mem
  rw [hit] at other
  cases other

end Controls
end Mettapedia.OSLF.PathMap.Trie.ZipperPolling
