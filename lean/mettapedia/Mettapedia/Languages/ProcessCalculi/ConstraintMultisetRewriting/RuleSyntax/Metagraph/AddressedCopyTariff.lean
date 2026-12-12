module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionCost
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCost

/-! # Price an addressed update from the entry heap
Along the selected path the copied records have exactly the ancestor
arities, in reconstruction order. This prices copied constructors and
reverse-index insert attempts before allocating the new path. Sibling
ports and duplicate references count, but shared descendants off the
path are not traversed. This does not price list traversal or allocation
in a particular host. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCopyTariff
open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

def ancestors (heap : Heap) (root : Nat) : Path → Option (List Nat)
  | [] => if root < heap.length then some [] else none
  | i::ps => do
    let .node _ xs ← heap[root]? | none
    let next ← xs[i]?
    return xs.length :: (← ancestors heap next ps)

/-- The measured operation either refuses exactly when the position walk
refuses, or appends the predicted fanouts in inside-to-outside order. -/
theorem profile (h : Heap) (root dst : Nat) (path : Path) (dest : dst < h.length) :
    match ancestors h root path, copy? h root path dst with
    | none,none => True
    | some ds,some (out,_) => ∃ tail, out = h++tail ∧ tail.map (fun r => (Containment.ports r).length) = ds.reverse
    | _,_ => False := by
  induction path generalizing root with
  | nil =>
    by_cases valid : root < h.length
    · simp [ancestors,copy?,valid,dest]
    · simp [ancestors,copy?,valid,dest]
  | cons i ps ih =>
    cases rr : h[root]? with
    | none => simp [ancestors,copy?,rr]
    | some rec_ => cases rec_ with
      | leaf atom => simp [ancestors,copy?,rr]
      | node tag xs =>
        cases hit : xs[i]? with
        | none => simp [ancestors,copy?,rr,hit]
        | some child =>
          have same := ih child
          cases walk : ancestors h child ps <;> cases build : copy? h child ps dst <;>
            simp [ancestors,copy?,rr,hit,walk,build] at same ⊢
          rename_i ds out
          obtain ⟨tail,shape,ports⟩ := same
          refine ⟨tail++[.node tag (xs.set i out.2)],by simp [shape],?_⟩
          simp only [List.map_append,ports,List.map_cons,List.map_nil]; simp [Containment.ports]

theorem prediction (h : Heap) (root dst : Nat) (path : Path) (dest : dst < h.length) (ds : List Nat) :
    ancestors h root path = some ds ↔ ∃ extra j,
      copy? h root path dst = some (h ++ extra,j) ∧ extra.map (fun r => (Containment.ports r).length) = ds.reverse := by
  have law := profile h root dst path dest
  cases walk : ancestors h root path <;> cases build : copy? h root path dst <;> simp [walk,build] at law ⊢
  rename_i actual out
  obtain ⟨tail,shape,ports⟩ := law
  constructor
  · intro eq; subst ds; exact ⟨tail,⟨out.2,Prod.ext shape rfl⟩,ports⟩
  · rintro ⟨extra,⟨_,hout⟩,rhs⟩
    have e := List.append_cancel_left (shape.symm.trans (congrArg Prod.fst hout))
    cases e
    simpa using congrArg List.reverse (ports.symm.trans rhs)

theorem index_work {h vs} (layout : Layout h vs) {root dst : Nat} {t u v : Tree}
    (read : vs[root]? = some t) (write : vs[dst]? = some u) (path : Path)
    (legal : replace? t path u = some v) :
    ∃ ds extra j, ancestors h root path = some ds ∧ copy? h root path dst = some (h++extra,j) ∧
      ds.length = path.length ∧ Containment.appendAll (Containment.build h) extra = (Containment.build (h++extra),ds.sum) := by
  obtain ⟨extra,j,build,depth,idx⟩ := CollectionCost.copy_ledger layout read write path legal
  have dstIn : dst < h.length := by rw [layout.length_eq]; exact (List.getElem?_eq_some_iff.mp write).choose
  let ds := (extra.map (fun r => (Containment.ports r).length)).reverse
  refine ⟨ds,extra,j,(prediction h root dst path dstIn ds).mpr ⟨extra,j,build,by simp [ds]⟩,build,?_,?_⟩
  · simpa [ds] using depth
  · simpa [ds] using idx

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedCopyTariff
