module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Homeomorphic embedding for ordered terms of a ranked signature

The comparison used to stop unfolding may descend below a constructor.
At equal constructors each argument keeps its position. In particular
this comparison does not permit insertion of extra siblings.

The proof follows the minimal bad sequence argument of Nash-Williams,
*On well-quasi-ordering finite trees* (1963). The last step here needs
only a finite product over the argument positions of a single symbol.
The theorem concerns the finite control information of a specialization.
Values and binders in its generated equations need no finite alphabet.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Ranked

open Set.PartiallyWellOrderedOn

universe u

/-- A bad sequence of children would improve the minimal sequence at the
earliest parent it uses. Start with that child and retain the whole tail. -/
theorem children_ordered {X : Type u} {r : X → X → Prop} {rank : X → ℕ} {f : ℕ → X}
    (bad : IsBadSeq r Set.univ f) (minimal : ∀ n, IsMinBadSeq r rank Set.univ n f)
    {below : Set X}
    (parent : ∀ t ∈ below, ∃ n, rank t < rank (f n) ∧ ∀ x, r x t → r x (f n)) :
    below.PartiallyWellOrderedOn r := by
  classical
  rw [iff_forall_not_isBadSeq]
  intro g gBad
  choose p smaller lift using fun i => parent _ (gBad.1 i)
  have ex : ∃ n, ∃ i, p i = n := ⟨_, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec ex
  have least (k : ℕ) : p j ≤ p k := hj ▸ Nat.find_min' ex ⟨k, rfl⟩
  let h (n : ℕ) := if n < p j then f n else g (j + (n - p j))
  apply minimal (p j) h (fun m lt => (ite_eq_left lt).symm)
  · simpa [h] using smaller j
  refine ⟨fun _ => Set.mem_univ _, ?_⟩
  intro m n mn embed
  dsimp only [h] at embed
  by_cases hn : n < p j
  · rw [ite_eq_left hn, ite_eq_left (mn.trans hn)] at embed
    exact bad.2 _ _ mn embed
  rw [ite_eq_right hn] at embed
  by_cases hm : m < p j
  · rw [ite_eq_left hm] at embed
    exact bad.2 m _ (lt_of_lt_of_le hm (least _)) (lift _ _ embed)
  rw [ite_eq_right hm] at embed
  exact gBad.2 (j + (m - p j)) (j + (n - p j)) (by omega) embed

/-- Distinguish form constructors by width. Tokens have rank zero. -/
inductive Tree {L : Type u} (arity : L → ℕ) where
  | node (op : L) (children : Fin (arity op) → Tree arity)

variable {L : Type u} {arity : L → ℕ}

namespace Tree

def root : Tree arity → L
  | node op _ => op

def nodes : Tree arity → ℕ
  | node _ f => (∑ i, nodes (f i)) + 1

theorem child_lt {op : L} (f : Fin (arity op) → Tree arity) (i : Fin (arity op)) :
    nodes (f i) < nodes (node op f) := by
  rw [nodes]
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j => nodes (f j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The order on the children is part of the comparison. -/
inductive Inside : Tree arity → Tree arity → Prop where
  | dive {x op} {f : Fin (arity op) → Tree arity} (i) :
      Inside x (f i) → Inside x (node op f)
  | couple {op} {f g : Fin (arity op) → Tree arity} :
      (∀ i, Inside (f i) (g i)) → Inside (node op f) (node op g)

theorem Inside.self (x : Tree arity) : Inside x x := by
  induction x with
  | node op f ih => exact .couple ih

theorem Inside.chain {x y z : Tree arity} (xy : Inside x y) (yz : Inside y z) :
    Inside x z := by
  induction yz generalizing x with
  | dive i _ ih => exact .dive i (ih xy)
  | couple _ ih =>
    cases xy with
    | dive i h => exact .dive i (ih i h)
    | couple h => exact .couple fun i => ih i (h i)

instance : IsPreorder (Tree arity) Inside where
  refl := Inside.self
  trans _ _ _ := Inside.chain

theorem Inside.sizes {x y : Tree arity} (h : Inside x y) :
    nodes x ≤ nodes y ∧ (nodes x = nodes y → x = y) := by
  induction h with
  | @dive x op f i _ ih =>
    have lt := lt_of_le_of_lt ih.1 (child_lt f i)
    exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  | @couple op f g _ ih =>
    have pointwise : ∀ i ∈ Finset.univ, nodes (f i) ≤ nodes (g i) := fun i _ => (ih i).1
    rw [nodes, nodes]
    refine ⟨Nat.add_le_add_right (Finset.sum_le_sum pointwise) 1, fun eq => ?_⟩
    have same := (Finset.sum_eq_sum_iff_of_le pointwise).mp (Nat.add_right_cancel eq)
    exact congrArg (node op) (funext fun i => (ih i).2 (same i (Finset.mem_univ i)))

/-- Each tree in a sequence contributes its immediate subtrees. -/
def childrenOf (f : ℕ → Tree arity) : Set (Tree arity) :=
  {t | ∃ n op, ∃ args : Fin (arity op) → Tree arity, ∃ i, f n = node op args ∧ t = args i}

private theorem parent {f : ℕ → Tree arity} {t : Tree arity} (h : t ∈ childrenOf f) :
    ∃ n, nodes t < nodes (f n) ∧ ∀ x, Inside x t → Inside x (f n) := by
  obtain ⟨n, op, args, i, eq, rfl⟩ := h
  refine ⟨n, ?_⟩
  rw [eq]
  exact ⟨child_lt args i, fun _ => .dive i⟩

/-- A finite ranked signature suffices even when term depth is unbounded. -/
theorem ordered [Finite L] : WellQuasiOrdered (Inside (arity := arity)) := by
  rw [← Set.partiallyWellOrderedOn_univ_iff, iff_not_exists_isMinBadSeq nodes]
  rintro ⟨f, bad, minimal⟩
  have below := children_ordered bad minimal (below := childrenOf f) (fun _ => parent)
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq L)).exists_monotone_subseq
    (fun i => (f i).root)
  let op := (f (g 0)).root
  have expose (n : ℕ) : ∃ args : Fin (arity op) → Tree arity, f (g n) = node op args := by
    have eq : op = (f (g n)).root := hg 0 n (Nat.zero_le _)
    generalize f (g n) = t at eq ⊢
    cases t with
    | node a args =>
      change op = a at eq
      subst a
      exact ⟨args, rfl⟩
  choose args eq using expose
  have product := Set.PartiallyWellOrderedOn.pi (ι := Fin (arity op))
    (s := fun _ => childrenOf f) (r := fun _ => Inside) (fun _ => below)
  obtain ⟨m, n, mn, parts⟩ := product.exists_lt (f := args)
    (fun k i _ => ⟨g k, op, args k, i, eq k, rfl⟩)
  apply bad.2 _ _ (g.strictMono mn)
  rw [eq, eq]
  exact .couple parts

end Tree
end Mettapedia.GSLT.Compilation.BottomUp.Ranked
