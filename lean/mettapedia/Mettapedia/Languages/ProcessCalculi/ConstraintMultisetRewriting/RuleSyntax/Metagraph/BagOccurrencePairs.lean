module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeGeometry
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePermutation
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Search over two distinct occurrences of one bag

An ordered pair assigns two roles, not two unequal values. The same
occurrence cannot fill both roles. We can transport these choices to
another presentation without using equality of the member labels.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePairs

variable {A R : Type}

def remainingSlot (i j : Nat) : Nat := if j < i then j else j-1

theorem afterTake_slot (i j : Nat) :
    CollectionGradeGeometry.afterTake (.slot i) (.slot j) = .slot (remainingSlot i j) := rfl

def rest (xs : List A) (i j : Nat) : List A :=
  (xs.eraseIdx i).eraseIdx (remainingSlot i j)

theorem remaining_read (xs : List A) {i j : Nat} (different : i ≠ j) :
    (xs.eraseIdx i)[remainingSlot i j]? = xs[j]? := by
  by_cases earlier : j < i
  · rw [remainingSlot,ite_eq_left earlier,List.getElem?_eraseIdx_of_lt earlier]
  · have step : i ≤ j-1 := by omega
    rw [remainingSlot,ite_eq_right earlier,List.getElem?_eraseIdx_of_ge step,show j-1+1=j by omega]

theorem rest_perm {xs ys : List A} (perm : xs.Perm ys) {i j i' j' : Nat}
    (left : xs[i]? = ys[i']?) (right : xs[j]? = ys[j']?)
    (apart : i ≠ j) (apart' : i' ≠ j') :
    (rest xs i j).Perm (rest ys i' j') := by
  apply (perm.eraseIdx_of_getElem?_eq left).eraseIdx_of_getElem?_eq
  exact (remaining_read xs apart).trans (right.trans (remaining_read ys apart').symm)

/-- Replace the same chosen occurrence in two presentations. Equal
neighbors are unaffected even though either presentation can put the
replacement at a different slot. -/
theorem set_perm {xs ys : List A} (perm : xs.Perm ys) {i j : Nat} {old : A}
    (left : xs[i]? = some old) (right : ys[j]? = some old) (new_ : A) :
    (xs.set i new_).Perm (ys.set j new_) := by
  have li := (List.getElem?_eq_some_iff.mp left).1
  have rj := (List.getElem?_eq_some_iff.mp right).1
  exact (List.set_perm_cons_eraseIdx li new_).trans
    (((perm.eraseIdx_of_getElem?_eq (left.trans right.symm)).cons new_).trans
      (List.set_perm_cons_eraseIdx rj new_).symm)

/-- A reference enumeration, independent of how a client indexes the
two roles. Its keys, rather than its result values, are the finite set. -/
def enabled (n : Nat) (offer : Nat → Nat → Option R) : Finset (Nat × Nat) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun k =>
    k.1 ≠ k.2 ∧ (offer k.1 k.2).isSome

theorem enabled_exact (n : Nat) (offer : Nat → Nat → Option R) (k : Nat × Nat) :
    k ∈ enabled n offer ↔
      k.1 < n ∧ k.2 < n ∧ k.1 ≠ k.2 ∧ ∃ v, offer k.1 k.2 = some v := by
  simp only [enabled,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Option.isSome_iff_exists,and_assoc]

def relabel (e : Equiv.Perm Nat) : (Nat × Nat) ≃ (Nat × Nat) := Equiv.prodCongr e e

theorem slot_live {xs ys : List A} (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?) (i : Nat) :
    e i < ys.length ↔ i < xs.length := by
  rw [← not_le,← not_le,← List.getElem?_eq_none_iff,← List.getElem?_eq_none_iff,reads]

/-- This equality of mapped choice sets transports every choice once,
even when multiple choices have equal result values. -/
theorem enabled_relocated {xs ys : List A} (e : Equiv.Perm Nat) (reads : ∀ i, ys[e i]? = xs[i]?)
    (left right : Nat → Nat → Option R)
    (ok : ∀ i j, (right (e i) (e j)).isSome = (left i j).isSome) :
    (enabled xs.length left).map (relabel e).toEmbedding = enabled ys.length right := by
  ext k
  rw [Finset.mem_map_equiv]
  rcases k with ⟨i,j⟩
  have hitI := slot_live e reads (e.symm i)
  have hitJ := slot_live e reads (e.symm j)
  have permits := ok (e.symm i) (e.symm j)
  rw [e.apply_symm_apply,e.apply_symm_apply] at permits
  rw [e.apply_symm_apply] at hitI hitJ
  have apart : e.symm i ≠ e.symm j ↔ i ≠ j := not_congr e.symm.injective.eq_iff
  simp only [relabel,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,enabled,Finset.mem_filter,
    Finset.mem_product,Finset.mem_range,hitI,hitJ,permits,apart]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagOccurrencePairs
