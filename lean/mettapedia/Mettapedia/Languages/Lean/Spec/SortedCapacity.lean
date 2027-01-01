module

public import Mettapedia.Languages.Lean.Spec.SortedParts
public import Mettapedia.Machines.PlacementCode

/-!
# Sharp capacity of a child address in a Lean text

Fix the parent width and a child code with k free slots. The sibling
uses all n slots of the parent. Every choice of k positions is then
realized without changing the child's canonical code or the parent's
set of free slots. Distinguishing the parents requires exactly
n.choose k possible labels. This concerns exact text sharing before
typing and reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open OpenTerms
open Mettapedia.Machines.PlacementCode

variable {e f : Expr} {n k : Nat} {xs ys : List Nat}

def place (e : Expr) (xs : List Nat) := ren (original xs) e

theorem order_positions (full : ascending e = List.range k) (valid : Valid n k xs) :
    Increasing (ascending e) (original xs) := by
  rw [full]
  intro i hi j hj lt
  have a : i < xs.length := by rw [valid.1]; exact List.mem_range.mp hi
  have b : j < xs.length := by rw [valid.1]; exact List.mem_range.mp hj
  rw [original,original,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b]
  exact valid.2.1.rel_getElem_of_lt a b lt

theorem placed (full : ascending e = List.range k) (valid : Valid n k xs) :
    code (place e xs) = code e ∧ ascending (place e xs) = xs := by
  have order := order_positions full valid
  refine ⟨invariant order,?_⟩
  rw [place,renamed order,full]
  apply List.ext_getElem
  · simp [valid.1]
  · intro j _ hj
    rw [List.getElem_map,List.getElem_range,original,List.getElem?_eq_getElem hj]
    rfl

theorem full_sibling (cover : ascending f = List.range n)
    (full : ascending e = List.range k) (valid : Valid n k xs) :
    ascending (.app f (place e xs)) = List.range n := by
  have l := ordered (.app f (place e xs))
  have r := List.pairwise_lt_range (n := n)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) l r
  apply (List.perm_ext_iff_of_nodup (l.imp fun {_ _} a => Nat.ne_of_lt a)
    (r.imp fun {_ _} a => Nat.ne_of_lt a)).mpr
  intro i
  rw [ascending_iff,Expr.hasLooseBVar,Bool.or_eq_true,← ascending_iff,← ascending_iff,cover,
    (placed full valid).2]
  exact or_iff_left_of_imp (fun h => List.mem_range.mpr (valid.2.2 i h))

theorem placements (cover : ascending f = List.range n)
    (full : ascending e = List.range k) (a : Valid n k xs) (b : Valid n k ys) :
    key (.app f (place e xs)) = key (.app f (place e ys)) ↔ xs = ys := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have whole := exact_key.mp h
  have l := unpack (.app f (place e xs))
  have r := unpack (.app f (place e ys))
  rw [whole,full_sibling cover full a] at l
  rw [full_sibling cover full b] at r
  have child := (Expr.app.inj (l.symm.trans r)).2
  exact (placed full a).2.symm.trans ((congrArg ascending child).trans (placed full b).2)

def Distinguishes {Label : Type} (name : Expr → Label) (f e : Expr) (n k : Nat) :=
  ∀ a b, Valid n k a → Valid n k b →
    name (.app f (place e a)) = name (.app f (place e b)) →
    key (.app f (place e a)) = key (.app f (place e b))

/-- The label may stand for the whole parent. It need only be
accurate on this single family of parents. -/
theorem capacity {Label : Type} [Fintype Label] (name : Expr → Label)
    (cover : ascending f = List.range n) (full : ascending e = List.range k)
    (faithful : Distinguishes name f e n k) :
    n.choose k ≤ Fintype.card Label :=
  least (n := n) (k := k) (fun row => name (.app f (place e row)))
    fun _ _ a b h => (placements cover full a b).mp (faithful _ _ a b h)

/-- Read the relative address from the right child. Outside the
selected family the label need not convey anything. -/
def label (n k bits : Nat) : Expr → Fin (2^bits)
  | .app _ arg =>
    ⟨encode n k (ascending arg) % 2^bits,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  | _ => ⟨0,Nat.two_pow_pos _⟩

theorem sufficient (full : ascending e = List.range k) {bits : Nat}
    (room : n.choose k ≤ 2^bits) (f : Expr) :
    Distinguishes (label n k bits) f e n k := by
  intro a b left right h
  have eq := congrArg Fin.val h
  obtain ⟨al,ar⟩ := Mettapedia.Machines.PlacementCode.recover left
  obtain ⟨bl,br⟩ := Mettapedia.Machines.PlacementCode.recover right
  simp only [label,(placed full left).2,(placed full right).2,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le al room),Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bl room)] at eq
  have same := ar.symm.trans ((congrArg (decode n k) eq).trans br)
  rw [same]

theorem bits_iff (cover : ascending f = List.range n) (full : ascending e = List.range k)
    (bits : Nat) :
    (∃ name : Expr → Fin (2^bits), Distinguishes name f e n k) ↔ n.choose k ≤ 2^bits := by
  constructor
  · rintro ⟨name,faithful⟩
    simpa using capacity name cover full faithful
  · intro room
    exact ⟨_,sufficient full room f⟩

/-- The bound is attained for this family by an explicit decoder. -/
theorem attained (cover : ascending f = List.range n) (full : ascending e = List.range k) :
    (∀ row, Valid n k row →
      encode n k row < n.choose k ∧
      key (.app f (place e (decode n k (encode n k row)))) = key (.app f (place e row))) ∧
    (∀ i j, i < n.choose k → j < n.choose k →
      key (.app f (place e (decode n k i))) = key (.app f (place e (decode n k j))) → i = j) := by
  constructor
  · intro row valid
    obtain ⟨small,same⟩ := Mettapedia.Machines.PlacementCode.recover valid
    exact ⟨small,by rw [same]⟩
  · intro i j hi hj h
    obtain ⟨a,left⟩ := fill hi
    obtain ⟨b,right⟩ := fill hj
    have same := (placements cover full a b).mp h
    exact left.symm.trans ((congrArg (encode n k) same).trans right)

def allSlots : Nat → Expr
  | 0 => .sort .zero
  | n+1 => .app (allSlots n) (.bvar n)

theorem covered (n : Nat) : ascending (allSlots n) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := ordered (allSlots (n+1))
    have r := List.pairwise_lt_range (n := n+1)
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (Nat.lt_asymm a b).elim) l r
    apply (List.perm_ext_iff_of_nodup (l.imp fun {_ _} a => Nat.ne_of_lt a)
      (r.imp fun {_ _} a => Nat.ne_of_lt a)).mpr
    intro i
    rw [ascending_iff,allSlots,Expr.hasLooseBVar,Bool.or_eq_true,← ascending_iff,ih,
      Expr.hasLooseBVar,beq_iff_eq,List.mem_range,List.mem_range]
    omega

theorem ten_slots :
    (∃ name : Expr → Fin (2^8), Distinguishes name (allSlots 10) (allSlots 5) 10 5) ∧
    ¬ (∃ name : Expr → Fin (2^7), Distinguishes name (allSlots 10) (allSlots 5) 10 5) := by
  rw [bits_iff (covered 10) (covered 5),bits_iff (covered 10) (covered 5)]
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
