module

public import Mettapedia.Machines.SharedViewCost

/-!
# Minimum number of expression nodes in a faithful shared view

The observation is the decoded ordered tree. Leaves are immediate.
A constructor row stores its children at earlier addresses. Within
this representation class a reachable expression can be shared exactly
when its complete subtrees agree. We redirect to the earliest equal
representative, preserving order and repeated occurrences. No assertion
about minimum bit length or other forms of compression follows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedViewCost

variable {s t : Store} {i j : Nat}

theorem reachable_image (same : tree s i = tree t j) :
    ∀ x ∈ reach s i, ∃ y ∈ reach t j, tree s x = tree t y := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    intro x hit
    cases a : s.node i with
    | leaf n => rw [reach_leaf _ _ _ a] at hit; cases hit
    | expr xs =>
      cases b : t.node j with
      | leaf n =>
        rw [tree_expr _ _ _ a, tree_leaf _ _ _ b] at same
        contradiction
      | expr ys =>
        rw [reach_expr _ _ _ a, Finset.mem_insert] at hit
        rw [reach_expr _ _ _ b]
        rcases hit with rfl | child
        · exact ⟨j, Finset.mem_insert_self _ _, same⟩
        obtain ⟨u, member, lower⟩ := (mem_unionOf _ _ _).mp child
        have image := List.mem_map_of_mem (f := fun c => tree s c.val) member
        rw [tree_expr _ _ _ a, tree_expr _ _ _ b, Tree.expr.injEq] at same
        rw [same] at image
        obtain ⟨v, there, eq⟩ := List.mem_map.mp image
        obtain ⟨y, below, kept⟩ := ih u.1 (s.children_lt _ _ a _ u.2) eq.symm x lower
        exact ⟨y, Finset.mem_insert_of_mem ((mem_unionOf _ _ _).mpr ⟨v, there, below⟩), kept⟩

/-- Distinct expression nodes in the selected graph have distinct meanings. -/
def Reduced (s : Store) (i : Nat) := Set.InjOn (tree s) ↑(reach s i)

section Count

variable [DecidableEq Tree]

def images (s : Store) (i : Nat) := (reach s i).image (tree s)

theorem images_subset (same : tree s i = tree t j) : images s i ⊆ images t j := by
  intro u mem
  obtain ⟨x, hit, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨y, inside, kept⟩ := reachable_image same _ hit
  exact Finset.mem_image.mpr ⟨y, inside, kept.symm⟩

theorem images_equal (same : tree s i = tree t j) : images s i = images t j :=
  Finset.Subset.antisymm (images_subset same) (images_subset same.symm)

theorem reduced_iff : Reduced s i ↔ (images s i).card = (reach s i).card :=
  Finset.card_image_iff.symm

def candidates (s : Store) (i : Nat) := (Finset.range (i+1)).filter fun k => tree s k = tree s i

theorem self_candidate (s : Store) (i : Nat) : i ∈ candidates s i :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩

def earliest (s : Store) (i : Nat) :=
  (candidates s i).min' ⟨i, self_candidate s i⟩

theorem earlier (s : Store) (i : Nat) : earliest s i ≤ i :=
  Finset.min'_le _ _ (self_candidate s i)

theorem representative (s : Store) (i : Nat) : tree s (earliest s i) = tree s i := by
  have mem : earliest s i ∈ candidates s i := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp mem).2

theorem least (eq : tree s i = tree s j) : earliest s i ≤ j := by
  by_cases small : j ≤ i
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), eq.symm⟩)
  · exact (earlier _ _).trans (by omega)

theorem unique (eq : tree s i = tree s j) : earliest s i = earliest s j :=
  Nat.le_antisymm (least (eq.trans (representative s j).symm))
    (least (eq.symm.trans (representative s i).symm))

theorem fixed (s : Store) (i : Nat) : earliest s (earliest s i) = earliest s i :=
  unique (representative s i)

/-- Rewriting pointers, with no change to the contents of the old indices. -/
def share (s : Store) : Store where
  node i := match s.node i with
    | .leaf n => .leaf n
    | .expr ns => .expr (ns.map (earliest s))
  children_lt := by
    intro i cs shape c mem
    cases eq : s.node i with
    | leaf n => simp [eq] at shape
    | expr ns =>
      simp only [eq, Node.expr.injEq] at shape
      subst cs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
      exact (earlier _ _).trans_lt (s.children_lt _ _ eq _ hu)

theorem tree_share (s : Store) (i : Nat) : tree (share s) i = tree s i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases h : s.node i with
    | leaf n =>
      have now : (share s).node i = .leaf n := by simp [share, h]
      rw [tree_leaf _ _ _ now, tree_leaf _ _ _ h]
    | expr cs =>
      have now : (share s).node i = .expr (cs.map (earliest s)) := by simp [share, h]
      rw [tree_expr _ _ _ now, tree_expr _ _ _ h,
        List.attach_map_val (f := tree (share s)), List.attach_map_val (f := tree s), List.map_map]
      apply congrArg Tree.expr
      apply List.map_congr_left
      intro c child
      exact (ih (earliest s c) ((earlier _ _).trans_lt (s.children_lt _ _ h _ child))).trans
        (representative _ _)

theorem retained (s : Store) (i : Nat) (rep : earliest s i = i) :
    ∀ x ∈ reach (share s) i, earliest s x = x := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro x hit
    cases h : s.node i with
    | leaf n =>
      have now : (share s).node i = .leaf n := by simp [share, h]
      rw [reach_leaf _ _ _ now] at hit
      cases hit
    | expr cs =>
      have now : (share s).node i = .expr (cs.map (earliest s)) := by simp [share, h]
      rw [reach_expr _ _ _ now, Finset.mem_insert] at hit
      rcases hit with rfl | child
      · exact rep
      obtain ⟨u, _, lower⟩ := (mem_unionOf _ _ _).mp child
      have fixedHere : earliest s u.1 = u.1 := by
        obtain ⟨y, _, hy⟩ := List.mem_map.mp u.2
        rw [← hy]
        exact fixed _ _
      exact ih u.1 ((share s).children_lt _ _ now _ u.2) fixedHere x lower

theorem shared_minimum (s : Store) (i : Nat) :
    tree (share s) (earliest s i) = tree s i ∧
    (reach (share s) (earliest s i)).card = (images s i).card := by
  have represents := (tree_share s (earliest s i)).trans (representative s i)
  have reduced : Reduced (share s) (earliest s i) := by
    intro x hx y hy same
    have old : tree s x = tree s y := by simpa only [tree_share] using same
    exact (retained s _ (fixed s i) x hx).symm.trans
      ((unique old).trans (retained s _ (fixed s i) y hy))
  exact ⟨represents, (reduced_iff.mp reduced).symm.trans
    (congrArg Finset.card (images_equal represents))⟩

end Count

/-- A graph has minimum reachable expression count among all graphs
of the same tree exactly when it has no duplicate reachable expressions. -/
theorem optimal_iff :
    Reduced s i ↔ ∀ (t : Store) (j : Nat), tree s i = tree t j →
      (reach s i).card ≤ (reach t j).card := by
  classical
  constructor
  · intro reduced t j eq
    rw [← reduced_iff.mp reduced, images_equal eq]
    exact Finset.card_image_le
  · intro best
    obtain ⟨eq, count⟩ := shared_minimum s i
    exact reduced_iff.mpr (Nat.le_antisymm Finset.card_image_le
      ((best _ _ eq.symm).trans count.le))

end Mettapedia.Machines.SharedViewCost
