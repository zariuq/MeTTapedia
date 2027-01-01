module

public import Mettapedia.Machines.DependencyGroups

/-!
# Transpose only the rows that were reached

A walk directed by a request does not scan all declarations. In
particular, the reverse index need only contain entries from the
reachable part, even though component membership is defined in the
original domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

variable {α : Type} [DecidableEq α] {g : α → List α} {u v : Finset α}
    {x y : α} {roots : List α}

theorem finish_within (g : α → List α) (u v : Finset α) (work : List α)
    (smaller : v ⊆ u) (covers : ∀ z ∈ finish g u work, z ∈ v) :
    finish g v work = finish g u work := by
  cases work with
  | nil => simp [finish]
  | cons a rest =>
    by_cases active : a ∈ u
    · have eq : finish g u (a :: rest) =
          let inner := finish g (u.erase a) (g a).reverse
          finish g (u.erase a \ inner.toFinset) rest ++ a :: inner := by
        rw [finish, dite_eq_left active]
      rw [eq] at covers ⊢
      have inside := covers a (List.mem_append_right _ List.mem_cons_self)
      have same := finish_within g (u.erase a) (v.erase a) (g a).reverse
        (Finset.erase_subset_erase a smaller) fun z h =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (finished.mp h).inside).1,
            covers z (List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩
      rw [finish, dite_eq_left inside, same]
      apply congrArg (fun list => list ++ a :: finish g (u.erase a) (g a).reverse)
      refine finish_within g _ _ rest (Finset.sdiff_subset_sdiff
        (Finset.erase_subset_erase a smaller) (Finset.Subset.refl _)) ?_
      intro z h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp (finished.mp h).inside).1).1,
          covers z (List.mem_append_left _ h)⟩, (Finset.mem_sdiff.mp (finished.mp h).inside).2⟩
    · have eq : finish g u (a :: rest) = finish g u rest := by
        rw [finish, dite_eq_right active]
      rw [eq] at covers ⊢
      rw [finish, dite_eq_right (mt (@smaller a) active)]
      exact finish_within g u v rest smaller covers
termination_by (u.card, work.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem active)
  · exact Prod.Lex.left _ _ (lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
      (Finset.card_erase_lt_of_mem active))
  · apply Prod.Lex.right
    subst_vars
    simp

def insertEdges (index : α → List α) (source : α) (targets : List α) :=
  targets.foldl (fun t dst => Function.update t dst (source :: t dst)) index

theorem inserted (index : α → List α) (source : α) (targets : List α) :
    y ∈ insertEdges index source targets x ↔
      y ∈ index x ∨ y = source ∧ x ∈ targets := by
  induction targets generalizing index with
  | nil => simp [insertEdges]
  | cons key targets ih =>
    change y ∈ insertEdges (Function.update index key (source :: index key)) source targets x ↔ _
    rw [ih]
    by_cases same : x = key
    · subst key
      simp [or_comm]
      tauto
    · simp [same]

def transpose (g : α → List α) (rows : List α) :=
  rows.foldl (fun t a => insertEdges t a (g a)) (fun _ => [])

theorem indexed (g : α → List α) (rows : List α) :
    y ∈ transpose g rows x ↔ y ∈ rows ∧ x ∈ g y := by
  suffices ∀ index : α → List α,
      y ∈ rows.foldl (fun t a => insertEdges t a (g a)) index x ↔
        y ∈ index x ∨ y ∈ rows ∧ x ∈ g y by
    simpa only [transpose, List.not_mem_nil, false_or] using this (fun _ => [])
  intro index
  induction rows generalizing index with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, inserted, List.mem_cons]
    by_cases eq : y = a <;> simp [eq]
    tauto

theorem transposed (g : α → List α) (order : List α) :
    Transposed order.toFinset g (transpose g order) := by
  intro i _ j hj
  rw [indexed, and_iff_right (List.mem_toFinset.mp hj)]

theorem stay (p : Reached g u [x] y) (first : x ∈ finish g u roots) :
    y ∈ finish g u roots := by
  apply finished.mpr
  apply p.lift (fun _ h => h)
  intro z h _
  rw [List.mem_singleton.mp h]
  exact finished.mp first

theorem strong_closed (first : x ∈ finish g u roots) :
    Strong g (finish g u roots).toFinset x y ↔ Strong g u x y := by
  have sub : (finish g u roots).toFinset ⊆ u := fun _ h =>
    (finished.mp (List.mem_toFinset.mp h)).inside
  constructor
  · intro p
    exact ⟨p.1.lift sub (fun _ h m => .root h (sub m)), p.2.lift sub (fun _ h m => .root h (sub m))⟩
  · intro p
    exact ⟨p.1.restrictTo (fun _ left _ => List.mem_toFinset.mpr (stay left first)),
      p.2.restrictTo (fun _ left _ => List.mem_toFinset.mpr (stay (p.1.compose left) first))⟩

def compute (g : α → List α) (u : Finset α) (roots : List α) : List (List α) :=
  let order := finish g u roots
  split (transpose g order) order.toFinset order

theorem classified (g : α → List α) (u : Finset α) (roots : List α) :
    Partition g u (visited g u roots).toFinset (compute g u roots) := by
  let order := finish g u roots
  have used : (visited g u roots).toFinset = order.toFinset := by
    ext x
    simp [order, reached_iff, finished]
  have sub : order.toFinset ⊆ u := fun _ h => (finished.mp (List.mem_toFinset.mp h)).inside
  have repeatOrder := finish_within g u order.toFinset roots sub fun _ h => List.mem_toFinset.mpr h
  have rank := finish_ranked (transposed g order) order.toFinset roots (Finset.Subset.refl _)
  rw [repeatOrder] at rank
  have parts : Partition g order.toFinset order.toFinset (compute g u roots) :=
    split_exact (transposed g order) rank (Finset.Subset.refl _) (Finset.Subset.refl _)
      (fun _ _ _ conn => conn.1.inside)
  rw [used]
  refine ⟨parts.once, parts.cover, ?_⟩
  intro block found
  obtain ⟨nonempty, members⟩ := parts.classes _ found
  refine ⟨nonempty, ?_⟩
  intro a here b
  have start := (parts.cover _).mp (List.mem_flatten.mpr ⟨block, found, here⟩)
  exact (members _ here b).trans (strong_closed (List.mem_toFinset.mp start))

end Mettapedia.Machines.DependencyWalk
