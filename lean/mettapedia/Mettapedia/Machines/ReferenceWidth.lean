module

public import Mettapedia.Machines.SharedViewMinimum

/-!
# Size of a reference into a shared dictionary

The dictionary and the family of allowed references are shared between
sender and receiver. A fixed-width reference must distinguish the
observable results, which may identify several addresses. This counts
reference bits only. The cost of the dictionary, evidence of authority,
and the cost of deriving the result are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SharedViewCost

abbrev Bits (n : Nat) := Fin n → Bool

def Fits {I Result : Type} (keys : Finset I) (observe : I → Result) (n : Nat) :=
  ∃ (encode : I → Bits n) (decode : Bits n → Option Result),
    ∀ i ∈ keys, decode (encode i) = some (observe i)

theorem fits_iff {I Result : Type} [DecidableEq Result]
    (keys : Finset I) (observe : I → Result) (n : Nat) :
    Fits keys observe n ↔ (keys.image observe).card ≤ 2 ^ n := by
  let values := keys.image observe
  have capacity : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]
  constructor
  · rintro ⟨encode, decode, ok⟩
    have sub : values.image some ⊆ Finset.univ.image decode := by
      intro r member
      obtain ⟨value, seen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨i, used, rfl⟩ := Finset.mem_image.mp seen
      exact Finset.mem_image.mpr ⟨encode i, Finset.mem_univ _, ok i used⟩
    have injective : Function.Injective (some (α := Result)) := fun _ _ h => Option.some.inj h
    change values.card ≤ _
    rw [← Finset.card_image_of_injective values injective, ← capacity, ← Finset.card_univ]
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  · intro bound
    have room : Fintype.card ↥values ≤ Fintype.card (Bits n) := by
      rw [Fintype.card_coe, capacity]
      exact bound
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le room
    let write := fun i =>
      if h : observe i ∈ values then emb ⟨observe i, h⟩ else fun _ => false
    let read := fun w => (Function.partialInv emb w).map Subtype.val
    refine ⟨write, read, ?_⟩
    intro i hi
    have h : observe i ∈ values := Finset.mem_image_of_mem observe hi
    simp only [write, read, dite_eq_left h, Function.partialInv_left emb.injective, Option.map_some]

theorem reference_bits {s : Store} {i : Nat} (minimal : Reduced s i) (n : Nat) :
    Fits (reach s i) (tree s) n ↔ (reach s i).card ≤ 2 ^ n := by
  classical
  rw [fits_iff, Finset.card_image_of_injOn minimal]

/-- A reference to a constant observation can have zero bits even if
the underlying graph has many distinct subterms. -/
theorem forgotten_shape (s : Store) (i : Nat) :
    Fits (reach s i) (fun _ => true) 0 :=
  ⟨fun _ _ => false, fun _ => some true, fun _ _ => rfl⟩

private theorem next (i : Nat) : tree doubling (i+1) =
    .expr [tree doubling i, tree doubling i] := by
  rw [tree_expr _ _ _ (doubling_succ i), List.attach_map_val (f := tree doubling)]
  rfl

theorem doubling_injective : Function.Injective (tree doubling) := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ k => rw [tree_leaf doubling 0 0 rfl, next] at h; contradiction
  | succ i ih =>
    intro j h
    cases j with
    | zero => rw [tree_leaf doubling 0 0 rfl, next] at h; contradiction
    | succ j =>
      rw [next, next j] at h
      exact congrArg Nat.succ (ih (List.cons.inj (Tree.expr.inj h)).1)

/-- The three quantities refer to different costs: paths in the full
tree, distinct expression rows, and bits for naming any such row. -/
theorem doubling_costs (height bits : Nat) :
    pathViews doubling height = 2 ^ height - 1 ∧
    (∀ s i, tree s i = tree doubling height → height ≤ (reach s i).card) ∧
    (Fits (reach doubling height) (tree doubling) bits ↔ height ≤ 2 ^ bits) := by
  have unique : Reduced doubling height := doubling_injective.injOn
  have size : (reach doubling height).card = height := by
    rw [reach_doubling, Nat.card_Icc]
    omega
  refine ⟨pathViews_doubling height, ?_, ?_⟩
  · intro s i eq
    exact size ▸ optimal_iff.mp unique s i eq.symm
  · rw [reference_bits unique, size]

theorem check_40 :
    ¬ Fits (reach doubling 40) (tree doubling) 5 ∧
    Fits (reach doubling 40) (tree doubling) 6 := by
  rw [(doubling_costs 40 5).2.2, (doubling_costs 40 6).2.2]
  decide

end Mettapedia.Machines.SharedViewCost
