module

public import Mettapedia.GSLT.Dynamics.BranchLeaves
public import Mettapedia.GSLT.Dynamics.WithdrawalAggregates

/-!
# Reconstructing canonical isolated runs from branch-scoped aggregates

A client that can withdraw a named branch and read an aggregate need
not see an enumeration order. Yet the canonical order can itself be
inferred on complete executions. The determining condition below is
about the shape of the *unaddressable* names in the tree. It fails on
arbitrary lists of outcomes, even permutations of canonical ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.BranchReconstruction

open ContextualEffectHandlers BranchLeaves WithdrawalAggregates

def hiddenChain (allow : Set BranchTrace) :=
  ∀ x ∉ allow, ∀ y ∉ allow, x <:+ y ∨ y <:+ x

variable {b c : BranchTrace} {xs ys : List BranchTrace} {allow : Set BranchTrace}

theorem one_leaf (h : Leaves b xs) : ∃ t, t ∈ xs := by
  induction h with
  | stop r => exact ⟨r,List.mem_cons_self⟩
  | fork _ _ ih _ =>
    obtain ⟨t,mem⟩ := ih
    exact ⟨t,List.mem_append_left _ mem⟩

theorem opposite {x y : BranchTrace} (left : false :: b <:+ x) (right : true :: b <:+ y) :
    apart x y := by
  have no (z : BranchTrace) (l : false :: b <:+ z) (r : true :: b <:+ z) : False :=
    (List.suffix_or_suffix_of_suffix l r).elim (siblings b).1 (siblings b).2
  exact ⟨fun h => no _ (left.trans h) right,fun h => no _ left (right.trans h)⟩

private theorem exposes (chain : hiddenChain allow)
    (l : Leaves (false :: b) xs) (r : Leaves (true :: b) ys) :
    ∃ i ∈ allow, i ∈ xs ++ ys ∧ i ≠ b := by
  obtain ⟨x,hx⟩ := one_leaf l
  obtain ⟨y,hy⟩ := one_leaf r
  have diff {c : Bool} (i : BranchTrace) (h : c :: b <:+ i) : i ≠ b := by
    intro eq
    have := h.length_le
    simp [eq] at this
  by_cases visible : x ∈ allow
  · exact ⟨x,visible,List.mem_append_left _ hx,diff _ (l.root_suffix hx)⟩
  refine ⟨y,?_,List.mem_append_right _ hy,diff _ (r.root_suffix hy)⟩
  by_contra absent
  have dis := opposite (l.root_suffix hx) (r.root_suffix hy)
  exact (chain _ visible _ absent).elim dis.1 dis.2

/-- Under the chain condition visible leaf membership alone fixes
    the entire list of leaf addresses, in execution order. -/
theorem shape (chain : hiddenChain allow) (hx : Leaves b xs) (hy : Leaves b ys)
    (visible : ∀ i ∈ allow, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction hx generalizing ys with
  | stop root =>
    cases hy with
    | stop => rfl
    | fork l r =>
      obtain ⟨i,a,m,ne⟩ := exposes chain l r
      exact (ne (List.mem_singleton.mp ((visible i a).mpr m))).elim
  | fork l r il ir =>
    cases hy with
    | stop =>
      obtain ⟨i,a,m,ne⟩ := exposes chain l r
      exact (ne (List.mem_singleton.mp ((visible i a).mp m))).elim
    | fork u v =>
      apply congrArg₂ List.append
      · apply il u
        intro i a
        constructor
        · intro m
          rcases List.mem_append.mp ((visible _ a).mp (List.mem_append_left _ m)) with h|h
          · exact h
          exact ((opposite (l.root_suffix m) (v.root_suffix h)).1 ⟨[],rfl⟩).elim
        intro m
        rcases List.mem_append.mp ((visible _ a).mpr (List.mem_append_left _ m)) with h|h
        · exact h
        exact ((opposite (u.root_suffix m) (r.root_suffix h)).1 ⟨[],rfl⟩).elim
      apply ir v
      intro i a
      constructor
      · intro m
        rcases List.mem_append.mp ((visible _ a).mp (List.mem_append_right _ m)) with h|h
        · exact ((opposite (u.root_suffix h) (r.root_suffix m)).1 ⟨[],rfl⟩).elim
        exact h
      intro m
      rcases List.mem_append.mp ((visible _ a).mpr (List.mem_append_right _ m)) with h|h
      · exact ((opposite (l.root_suffix h) (v.root_suffix m)).1 ⟨[],rfl⟩).elim
      exact h

section Rows

variable {R M : Type*} [AddCommMonoid M]
  (tag : R → BranchTrace) (pay : R → M) {rows other : List R}

theorem not_present {i : BranchTrace} (absent : i ∉ rows.map tag) :
    part tag pay i rows = 0 := by
  unfold part
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro r m e
  exact absent (List.mem_map.mpr ⟨r,m,eq_of_beq e⟩)

theorem at_row (nodup : (rows.map tag).Nodup) {r : R} (here : r ∈ rows) :
    part tag pay (tag r) rows = pay r := by
  induction rows with
  | nil => cases here
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at nodup
    rcases List.mem_cons.mp here with h|m
    · subst a
      have empty := not_present tag pay nodup.1
      unfold part total at empty ⊢
      simp [empty]
    have diff : tag a ≠ tag r := fun eq => nodup.1 (eq ▸ List.mem_map_of_mem m)
    unfold part
    rw [List.filter_cons_of_neg (by simp [diff])]
    exact ih nodup.2 m

theorem present_iff (nz : ∀ r, pay r ≠ 0) (nd : (rows.map tag).Nodup)
    (i : BranchTrace) : i ∈ rows.map tag ↔ part tag pay i rows ≠ 0 := by
  constructor
  · intro m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    rw [at_row tag pay nd h]
    exact nz r
  exact fun ne => by_contra (fun absent => ne (not_present tag pay absent))

theorem payloads (nd : (rows.map tag).Nodup) :
    rows.map pay = (rows.map tag).map fun i => part tag pay i rows := by
  rw [List.map_map]
  exact List.map_congr_left fun r m => (at_row tag pay nd m).symm

private theorem erased_payloads (nd : (rows.map tag).Nodup) (i : BranchTrace) :
    (erase tag i rows).map pay =
    ((rows.map tag).filter fun j => decide (j ≠ i)).map fun j => part tag pay j rows := by
  have eq : ((rows.map tag).filter fun j => decide (j ≠ i)) =
      (erase tag i rows).map tag := by
    rw [List.filter_map,erase]
    congr 1
  rw [eq,List.map_map]
  apply List.map_congr_left
  intro r mr
  exact (at_row tag pay nd (List.mem_filter.mp mr).1).symm

/-- If no two unaddressable branches can coexist, the whole report
    and its designated sub-reports determine the canonical ordered
    payloads. The nonzero assumption lets a query detect a leaf. -/
theorem ordered [IsCancelAdd M]
    (nz : ∀ r, pay r ≠ 0) (chain : hiddenChain allow)
    (hx : Leaves b (rows.map tag)) (hy : Leaves b (other.map tag))
    (full : total pay rows = total pay other)
    (agreed : ∀ i ∈ allow, part tag pay i rows = part tag pay i other) :
    rows.map tag = other.map tag ∧ rows.map pay = other.map pay := by
  have names : rows.map tag = other.map tag := shape chain hx hy (by
    intro i a
    rw [present_iff tag pay nz hx.unique, present_iff tag pay nz hy.unique, agreed i a])
  refine ⟨names,?_⟩
  rw [payloads tag pay hx.unique, payloads tag pay hy.unique, ← names]
  apply List.map_congr_left
  intro i mi
  by_cases showIt : i ∈ allow
  · exact agreed i showIt
  have remainder : total pay (erase tag i rows) = total pay (erase tag i other) := by
    unfold total
    rw [erased_payloads tag pay hx.unique,erased_payloads tag pay hy.unique,← names]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j h
    obtain ⟨mj,ne⟩ := List.mem_filter.mp h
    apply agreed
    by_contra hidden
    apply of_decide_eq_true ne
    exact (chain j hidden i showIt).elim
      (hx.antichain mj mi) (fun below => (hx.antichain mi mj below).symm)
  apply add_left_cancel (a := total pay (erase tag i rows))
  rw [split,full,remainder,split]

end Rows

theorem one_spine (root : BranchTrace) :
    hiddenChain {i | ¬ i <:+ root} := by
  intro i hi j hj
  exact List.suffix_or_suffix_of_suffix (not_not.mp hi) (not_not.mp hj)

theorem both_children_hidden {root : BranchTrace}
    (l : false :: root ∉ allow) (r : true :: root ∉ allow) : ¬ hiddenChain allow := by
  intro chain
  exact (chain _ l _ r).elim (siblings root).1 (siblings root).2

end Mettapedia.GSLT.Dynamics.BranchReconstruction
