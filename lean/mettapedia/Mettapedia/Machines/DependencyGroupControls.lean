module

public import Mettapedia.Machines.DependencyComponents

/-!
# Where a recursive group starts and ends
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk.Controls

/-- 0, 1, 2 form a ring. Vertex 3 needs 2 twice, yet none of
the three depends on 3. Vertex 4 can also reach the ring. -/
def ring : Nat → List Nat
  | 0 => [1]
  | 1 => [2]
  | 2 => [0]
  | 3 => [2,2]
  | _ => [1]

def earlier : Finset Nat := {0,1,2,3,4}

private theorem client_not_needed {n : Nat} (h : Reached ring earlier [2] n) : n ≠ 3 := by
  induction h with
  | root atStart _ => simp at atStart; omega
  | @step a b _ link _ _ =>
    rintro rfl
    unfold ring at link
    split at link <;> simp at link

theorem close_old :
    ∃ block ∈ compute ring earlier [3,3],
      0 ∈ block ∧ 1 ∈ block ∧ 2 ∈ block ∧ 3 ∉ block := by
  have two : Reached ring earlier [3,3] 2 :=
    .step (.root (a := 3) (by simp) (by simp [earlier])) (by simp [ring]) (by simp [earlier])
  have parts := classified ring earlier [3,3]
  obtain ⟨block, found, here⟩ := List.mem_flatten.mp
    ((parts.cover 2).mpr (List.mem_toFinset.mpr (reached_iff.mpr two)))
  have iff := ((parts.classes _ found).2 2 here)
  have a : Reached ring earlier [2] 0 :=
    .step (.refl two.inside) (by simp [ring]) (by simp [earlier])
  have b : Reached ring earlier [0] 1 :=
    .step (.refl a.inside) (by simp [ring]) (by simp [earlier])
  have c : Reached ring earlier [1] 2 :=
    .step (.refl b.inside) (by simp [ring]) two.inside
  exact ⟨block, found, (iff _).mpr ⟨a,b.compose c⟩, (iff _).mpr ⟨a.compose b,c⟩,
    here, fun wrong => client_not_needed ((iff _).mp wrong).1 rfl⟩

/-- A new name cannot complete a cycle among the earlier definitions. -/
theorem new_member :
    1 ∈ ring 0 ∧ 1 ∉ (compute ring (earlier.erase 1) [3,1]).flatten := by
  refine ⟨by simp [ring], fun h => ?_⟩
  have mem := ((classified ring (earlier.erase 1) [3,1]).cover 1).mp h
  exact (Finset.mem_erase.mp (reached_iff.mp (List.mem_toFinset.mp mem)).inside).1 rfl

/-- Starting the reverse walk at 2 too soon would join the client to
its prerequisites. -/
theorem wrong_order :
    3 ∈ visited (transpose ring [3,2,0,1]) {0,1,2,3} [2] ∧
    ¬ Strong ring earlier 3 2 := by
  constructor
  · apply reached_iff.mpr
    exact .step (.refl (by simp)) ((indexed _ _).mpr ⟨by simp, by simp [ring]⟩) (by simp)
  · exact fun both => client_not_needed both.2 rfl

end Mettapedia.Machines.DependencyWalk.Controls
