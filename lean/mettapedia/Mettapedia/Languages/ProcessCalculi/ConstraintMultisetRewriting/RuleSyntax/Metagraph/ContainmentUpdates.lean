module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ContainmentIndex
/-! # Maintaining the reverse containment index after path copying
Old records of a persistent heap stay unchanged. Append one entry for the
new node and visit each of its child ports once. Repeated references insert
the same parent idempotently; path counts remain a separate index. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Containment
open Mettapedia.Algorithms.Compression.CompactDag
open KolmogorovComplexity (BinString)

def ports : Record → List Nat
  | .leaf _ => []
  | .node _ xs => xs

def addParents (tab : Index) (parent : Nat) : List Nat → Index
  | [] => tab
  | child::cs => addParents (tab.modify child (insert parent)) parent cs

def extend (tab : Index) (r : Record) := addParents (tab.push ∅) tab.size (ports r)

theorem size_add (tab : Index) (p : Nat) (cs : List Nat) : (addParents tab p cs).size = tab.size := by
  induction cs generalizing tab <;> simp_all [addParents]

theorem get_add (tab : Index) (p : Nat) (cs : List Nat) (i : Nat) (hi : i < tab.size) :
    parents (addParents tab p cs) i = if i ∈ cs then insert p (parents tab i) else parents tab i := by
  induction cs generalizing tab with
  | nil => simp [addParents]
  | cons c cs ih =>
    rw [addParents,ih _ (by simpa using hi)]
    by_cases same : c = i
    · subst c; cases rest : decide (i ∈ cs) <;>
        simp_all [parents,Array.getElem_modify]
    · simp [parents,Array.getElem?_modify,same,Ne.symm same]

private theorem older {h : Heap} (valid : Earlier h) {p i : Nat} (hi : i ∈ children h p) : i < p := by
  cases hr : h[p]? with
  | none => simp [children,hr] at hi
  | some r => cases r with
    | leaf => simp [children,hr] at hi
    | node tag xs => exact valid p tag xs hr i (by simpa [children,hr] using hi)

theorem get_build (h : Heap) (p i : Nat) (valid : Earlier h) :
    p ∈ parents (build h) i ↔ p < h.length ∧ i ∈ children h p := by
  by_cases hi : i < h.length
  · simp [parents,build,hi]
  · have no : (build h)[i]? = none := Array.getElem?_eq_none (by simpa [build] using Nat.le_of_not_gt hi)
    simp only [parents,no,Option.getD_none,Finset.notMem_empty,false_iff,not_and]
    exact fun hp mem => hi ((older valid mem).trans hp)

theorem extend_exact {h : Heap} (valid : Earlier h) (r : Record)
    (legal : ∀ i ∈ ports r, i < h.length) : extend (build h) r = build (h++[r]) := by
  have n : (build h).size = h.length := by simp [build]
  have nextValid : Earlier (h++[r]) := by
    intro p tag xs hp j hj
    by_cases old : p < h.length
    · rw [List.getElem?_append_left old] at hp; exact valid _ _ _ hp _ hj
    · have hp' : p < (h++[r]).length := (List.getElem?_eq_some_iff.mp hp).choose
      simp only [List.length_append,List.length_singleton] at hp'
      have eq : p = h.length := by omega
      subst p; simp at hp; subst r; exact legal j hj
  apply Array.ext
  · simp [extend,size_add,build]
  · intro i hi hi'
    have limit : i < h.length+1 := by simpa [build] using hi'
    suffices eq : parents (extend (build h) r) i = parents (build (h++[r])) i by
      simpa only [parents,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',Option.getD_some] using eq
    rw [extend,get_add _ _ _ _ (by simpa [n] using limit)]
    ext p
    have oldCell : parents ((build h).push ∅) i = parents (build h) i := by
      by_cases was : i < (build h).size
      · simp only [parents,Array.getElem?_push_lt was,Array.getElem?_eq_getElem was]
      · have idx : i = (build h).size := by omega
        subst i; simp [parents]
    rw [oldCell,n,get_build _ _ _ nextValid]
    by_cases old : p < h.length
    · have ne : p ≠ h.length := by omega
      have stable : children (h++[r]) p = children h p := by simp [children,List.getElem?_append_left old]
      split <;> simp [stable,old,old.le,ne,get_build _ _ _ valid]
    · by_cases eq : p = h.length
      · subst p
        have kids : children (h++[r]) h.length = ports r := by cases r <;> simp [children,ports]
        split <;> simp_all [get_build _ _ _ valid]
      · have large : (h++[r]).length ≤ p := by simp; omega
        split <;> simp [eq,old,show ¬ p ≤ h.length by omega,get_build _ _ _ valid]

/-- Instrumented update. Count reverse-index insert attempts, not the
machine instructions needed for one insertion into a particular set. -/
def appendAll : Index → Heap → Index × Nat
  | tab,[] => (tab,0)
  | tab,r::rs => let (out,k) := appendAll (extend tab r) rs; (out,(ports r).length+k)

theorem charge (tab : Index) (h : Heap) :
    (appendAll tab h).2 = (h.map (fun r => (ports r).length)).sum := by
  induction h generalizing tab with
  | nil => rfl
  | cons r rs ih => simp [appendAll,ih]

theorem rebuild_exact (h extra : Heap) (legal : Earlier (h++extra)) :
    (appendAll (build h) extra).1 = build (h++extra) := by
  have pre (l r : Heap) (good : Earlier (l++r)) : Earlier l := by
    intro i tag xs entry j seen
    exact good i tag xs (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).choose]) j seen
  induction extra generalizing h with
  | nil => simp [appendAll]
  | cons r rs ih =>
    have ok : Earlier ((h++[r])++rs) := by simpa [List.append_assoc] using legal
    have hr : ∀ j ∈ ports r, j < h.length := by
      cases r with
      | leaf => simp [ports]
      | node tag xs => exact fun j hit => legal h.length tag xs (by simp) j hit
    simp [appendAll,extend_exact (pre h _ legal) r hr,ih _ ok,List.append_assoc]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Containment
