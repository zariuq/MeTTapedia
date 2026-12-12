module

public import Mettapedia.Machines.MovingCollectionHolders

/-!
# Moving a region while retaining shared targets

Whole-subgraph copying moves every descendant of a moved root. Where a moved cell points
to a retained shared cell, forwarding that edge to the original preserves identity across
the region boundary. A single address map serves roots and children, and a cell has at most
one inhabited placement. The immovable holders' part is unchanged when no edge out of it
needs forwarding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MovingCollectionHolders

variable {A Label : Type}

def placement (moves : A → Bool) (addr : A) : A ⊕ A :=
  if moves addr then .inr addr else .inl addr

theorem placement_injective (moves : A → Bool) : Function.Injective (placement moves) := by
  have key (addr : A) : Sum.elim id id (placement moves addr) = addr := by
    cases found : moves addr <;> simp [placement, found]
  intro a b equal
  simpa only [key] using congrArg (Sum.elim id id) equal

def forward (h : Heap A Label) (moves drops : A → Bool) : Heap (A ⊕ A) Label
  | .inl addr => if moves addr || drops addr then none
    else (h addr).map fun entry => (entry.1, entry.2.map (placement moves))
  | .inr addr => if moves addr then (h addr).map fun entry => (entry.1, entry.2.map (placement moves))
    else none

theorem forward_entry (h : Heap A Label) (moves drops : A → Bool) {a : A}
    (kept : drops a = false ∨ moves a = true) :
    forward h moves drops (placement moves a) =
      (h a).map (fun entry => (entry.1, entry.2.map (placement moves))) := by
  rcases kept with drop | move
  · cases move : moves a <;> simp [forward, placement, move, drop]
  · simp [forward, placement, move]

theorem forward_no_stale_placement (h : Heap A Label) (moves drops : A → Bool) (a : A) :
    (moves a = true → forward h moves drops (.inl a) = none) ∧
    (moves a = false → forward h moves drops (.inr a) = none) := by
  constructor <;> intro moved <;> simp [forward, moved]

theorem forward_placed_none (h : Heap A Label) (moves drops : A → Bool) {a : A}
    (lost : drops a = true) (stays : moves a = false) : forward h moves drops (placement moves a) = none := by
  simp [forward, placement, lost, stays]

/-- The target child list, including repetitions and order, is the mapped source
list. This consequence is useful for reflecting paths as well as producing them. -/
theorem forward_edge (h : Heap A Label) (moves drops : A → Bool) {a : A} {dst : A ⊕ A}
    (kept : drops a = false ∨ moves a = true) :
    Edge (forward h moves drops) (placement moves a) dst ↔
      ∃ b, Edge h a b ∧ placement moves b = dst := by
  unfold Edge
  rw [forward_entry h moves drops kept]
  constructor
  · rintro ⟨relocated, read, goes⟩
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨b, inside, same⟩ := List.mem_map.mp goes
    exact ⟨b, ⟨entry, found, inside⟩, same⟩
  · rintro ⟨b, ⟨entry, found, inside⟩, rfl⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨entry, found, rfl⟩, List.mem_map_of_mem inside⟩

theorem forward_unfold (h : Heap A Label) (moves drops : A → Bool) :
    ∀ (n : Nat) (a : A), Avoids h (fun b => drops b = true ∧ moves b = false) a →
      unfold (forward h moves drops) n (placement moves a) = unfold h n a := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a avoids
    have notLost := avoids a Relation.ReflTransGen.refl
    have kept : drops a = false ∨ moves a = true := by
      cases drop : drops a <;> cases move : moves a <;> simp_all
    simp only [unfold, forward_entry h moves drops kept]
    cases found : h a with
    | none => rfl
    | some entry =>
      simp only [Option.map_some, List.map_map]
      congr 1
      exact List.map_congr_left fun b inside => ih b (avoids.child ⟨entry, found, inside⟩)

theorem forward_fixed_entry (h : Heap A Label) (moves drops : A → Bool) {a : A}
    (stays : moves a = false) (kept : drops a = false)
    (stableChildren : ∀ b, Edge h a b → moves b = false) :
    forward h moves drops (.inl a) = (h a).map (fun entry => (entry.1, entry.2.map Sum.inl)) := by
  have here : placement moves a = .inl a := by simp [placement, stays]
  rw [← here, forward_entry h moves drops (.inl kept)]
  cases found : h a with
  | none => rfl
  | some entry =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact List.map_congr_left fun b inside => by
      simp [placement, stableChildren b ⟨entry, found, inside⟩]

end Mettapedia.Machines.MovingCollectionHolders
