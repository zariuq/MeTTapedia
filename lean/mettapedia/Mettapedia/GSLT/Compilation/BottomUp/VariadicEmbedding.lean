module

public import Mettapedia.GSLT.Compilation.BottomUp.EmbeddingLists
public import Mettapedia.GSLT.Compilation.BottomUp.RankedEmbedding

/-!
# Unbounded arities in a growth comparison

An expression can grow wider without ever growing deeper. For a finite
set of constructor names and arbitrary widths, permit skipped fields
on the right. Higman's lemma handles the ordered fields. Sizes remain
a valid prefilter. The positions witness is strictly increasing, so
a single field cannot serve twice.

Applied to the control projection of a term, these tests can request
that unfolding stop. They cannot decide whether to reuse an equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Variadic

open Ranked Set.PartiallyWellOrderedOn

universe u

abbrev Form (L : Type u) := Tree (Prod.snd : L × ℕ → ℕ)

variable {L : Type u}

/-- The symbol is tested for equality. The width is an index, not
an extra symbol in the alphabet. -/
inductive Embedded : Form L → Form L → Prop where
  | dive {x : Form L} {op : L} {n} {g : Fin n → Form L} (i) :
      Embedded x (g i) → Embedded x (.node (op,n) g)
  | couple {op : L} {m n} {f : Fin m → Form L} {g : Fin n → Form L}
      (e : Fin m → Fin n) (mono : StrictMono e) :
      (∀ i, Embedded (f i) (g (e i))) → Embedded (.node (op,m) f) (.node (op,n) g)

theorem Embedded.self (x : Form L) : Embedded x x := by
  induction x with
  | node op f ih =>
    obtain ⟨l, n⟩ := op
    exact .couple id strictMono_id ih

theorem Embedded.chain {x y z : Form L} (xy : Embedded x y) (yz : Embedded y z) :
    Embedded x z := by
  induction yz generalizing x with
  | dive i _ ih => exact .dive i (ih xy)
  | couple g mg _ ih =>
    cases xy with
    | dive i below => exact .dive (g i) (ih i below)
    | couple f mf fields => exact .couple (g ∘ f) (mg.comp mf) fun i => ih _ (fields i)

instance : IsPreorder (Form L) Embedded where
  refl := Embedded.self
  trans _ _ _ := Embedded.chain

theorem Embedded.size {x y : Form L} (h : Embedded x y) : x.nodes ≤ y.nodes := by
  induction h with
  | @dive _ op n g i _ ih => exact le_trans ih (Tree.child_lt (arity := (Prod.snd : L × ℕ → ℕ)) (op := (op,n)) g i).le
  | couple e mono _ ih =>
    rw [Tree.nodes, Tree.nodes]
    exact Nat.add_le_add_right (Finset.sum_le_sum_of_injOn e mono.injective.injOn
      (Finset.subset_univ _) (fun i _ => ih i) (fun _ _ _ => Nat.zero_le _)) 1

/-- This is exactly the ordered field test in `Fields.greedy`, together
with descent. -/
theorem inside_iff {a b : L} {m n : ℕ} (f : Fin m → Form L) (g : Fin n → Form L) :
    Embedded (.node (a,m) f) (.node (b,n) g) ↔
      (a = b ∧ List.SublistForall₂ Embedded (List.ofFn f) (List.ofFn g)) ∨
      ∃ i, Embedded (.node (a,m) f) (g i) := by
  constructor
  · intro h
    cases h with
    | dive i part => exact Or.inr ⟨i, part⟩
    | couple _ mono parts => exact Or.inl ⟨rfl, Fields.selected mono parts⟩
  rintro (⟨rfl, fields⟩ | ⟨i, below⟩)
  · obtain ⟨e, mono, parts⟩ := Fields.positions fields
    exact .couple e mono parts
  · exact .dive i below

theorem ordered [Finite L] : WellQuasiOrdered (@Embedded L) := by
  rw [← Set.partiallyWellOrderedOn_univ_iff, iff_not_exists_isMinBadSeq Tree.nodes]
  rintro ⟨f, bad, minimal⟩
  have below : (Tree.childrenOf f).PartiallyWellOrderedOn Embedded := by
    apply children_ordered bad minimal
    rintro _ ⟨i, ⟨l,n⟩, args, j, h, rfl⟩
    refine ⟨i, ?_⟩
    rw [h]
    exact ⟨Tree.child_lt args j, fun _ => .dive j⟩
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq L)).exists_monotone_subseq
    (fun i => (f i).root.1)
  let op := (f (g 0)).root.1
  have expose (i : ℕ) : ∃ n, ∃ args : Fin n → Form L, f (g i) = .node (op,n) args := by
    have eq : op = (f (g i)).root.1 := hg 0 i (Nat.zero_le _)
    generalize f (g i) = t at eq ⊢
    cases t with
    | node a args =>
      obtain ⟨l,n⟩ := a
      change op = l at eq
      subst l
      exact ⟨n, args, rfl⟩
  choose n args eq using expose
  have lists := partiallyWellOrderedOn_sublistForall₂ _ below
  obtain ⟨i, j, lt, part⟩ := lists.exists_lt (f := fun m => List.ofFn (args m)) (by
    intro m x hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨g m, (op,n m), args m, k, eq m, rfl⟩)
  apply bad.2 _ _ (g.strictMono lt)
  rw [eq, eq]
  exact (inside_iff _ _).mpr (Or.inl ⟨rfl,part⟩)

/-- An infinite supply of exact keys is harmless when the growth test
also stops on equal shapes. Only the comparison forgets information. -/
theorem controls [Finite L] {K : Type*} (shape : K → Form L) :
    WellQuasiOrdered fun x y =>
      (shape x).nodes ≤ (shape y).nodes ∧ Embedded (shape x) (shape y) := by
  intro f
  obtain ⟨i, j, lt, embed⟩ := ordered (shape ∘ f)
  exact ⟨i, j, lt, embed.size, embed⟩

theorem sizes {xs ys : List (Form L)} (sub : List.SublistForall₂ Embedded xs ys) :
    (xs.map Tree.nodes).sum ≤ (ys.map Tree.nodes).sum := by
  induction sub with
  | nil => exact Nat.zero_le _
  | cons h _ ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add h.size ih
  | cons_right _ ih =>
    rw [List.map_cons, List.sum_cons]
    exact le_trans ih (Nat.le_add_left _ _)

/-- The top judgment is compared for equality even though a field may
descend or skip siblings. A fresh exact memo key need not be a new shape. -/
theorem questions [Finite L] {K J : Type*} [Finite J]
    (head : K → J) (args : K → List (Form L)) :
    WellQuasiOrdered fun x y =>
      head x = head y ∧
      ((args x).map Tree.nodes).sum ≤ ((args y).map Tree.nodes).sum ∧
      List.SublistForall₂ Embedded (args x) (args y) := by
  intro f
  obtain ⟨g, agree⟩ := (Finite.wellQuasiOrdered (@Eq J)).exists_monotone_subseq (head ∘ f)
  have terms := Set.partiallyWellOrderedOn_univ_iff.mpr (ordered (L := L))
  have lists := partiallyWellOrderedOn_sublistForall₂ _ terms
  obtain ⟨m, n, mn, sub⟩ := lists.exists_lt (f := args ∘ f ∘ g) (fun _ _ _ => Set.mem_univ _)
  exact ⟨_, _, g.strictMono mn, agree m n mn.le, sizes sub, sub⟩

namespace Controls

/-- Two occurrences are needed even when their labels coincide. -/
theorem repetition {a : Form L} :
    List.SublistForall₂ Embedded [a,a] [a,a,a] ∧
    ¬List.SublistForall₂ Embedded [a,a] [a] := by
  refine ⟨.cons_right (.cons (.self _) (.cons (.self _) .nil)), ?_⟩
  intro bad
  obtain ⟨xs, all, sub⟩ := List.sublistForall₂_iff.mp bad
  have bound := all.length_eq.le.trans sub.length_le
  simp at bound

end Controls
end Mettapedia.GSLT.Compilation.BottomUp.Variadic
