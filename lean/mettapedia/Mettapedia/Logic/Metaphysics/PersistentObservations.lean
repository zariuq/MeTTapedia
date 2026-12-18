module

public import Mettapedia.Logic.Metaphysics.PairedShadows
public import Mettapedia.Logic.Metaphysics.UltrainfiniteCofinite

/-! # Seeing the successive prefixes versus seeing the successive bits

One mismatch remains present in every later prefix. Thus any free
perspective on prefix equality detects every mismatch. This fails on
coordinate observations, and also on extensional hyperset decorations
of the full tree without labels.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.PersistentObservations
open Ultrainfinite PairedShadows

theorem persistent (U : Ultrafilter ℕ) (free : IsFree U) (P : ℕ → Prop)
    (restrict : ∀ i j, i ≤ j → P j → P i) :
    UltraTrue U P ↔ ∀ i, P i := by
  constructor
  · intro yes i
    by_contra no
    apply (exists_free_ultraTrue_iff P).mp ⟨U,free,yes⟩
    exact (Set.finite_Iic i).subset fun j h =>
      le_of_not_ge fun ge => no (restrict i j ge h)
  · intro all
    exact Filter.Eventually.of_forall all

theorem prefix_exact (U : Ultrafilter ℕ) (free : IsFree U) (x y : ℕ → Bool) :
    UltraTrue U (fun n => depth n x = depth n y) ↔ x = y := by
  rw [persistent U free _ (fun i j h e => by
    rw [← truncate_depth h x, ← truncate_depth h y, e])]
  constructor
  · intro all
    exact funext fun i => depth_eq_depth_iff.mp (all (i+1)) i (by omega)
  · rintro rfl _; rfl

theorem bit_blind (U : Ultrafilter ℕ) (free : IsFree U) :
    let x := fun _ : ℕ => false
    let y := fun n : ℕ => decide (n = 0)
    UltraTrue U (fun n => x n = y n) ∧ ¬ UltraTrue U (fun n => depth n x = depth n y) := by
  intro x y
  rw [prefix_exact U free]
  refine ⟨(forall_free_ne_zero U free).mono fun n ne => by simp [x,y,ne], ?_⟩
  intro e
  have bad : false = true := congrFun e 0
  contradiction

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.TypeTheory.MaterialSets.Hypersets.HSet

theorem decoration_blind :
    ∀ x y : ℕ → Bool, ∀ k, decorate Child (sample k x) = decorate Child (sample k y) := by
  intros
  rw [decorate_binaryTree, decorate_binaryTree]

end Mettapedia.Logic.Metaphysics.PersistentObservations
