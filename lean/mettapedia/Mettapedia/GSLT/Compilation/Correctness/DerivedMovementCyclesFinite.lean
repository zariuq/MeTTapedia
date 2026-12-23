module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementFinite

/-!
# A terminating test on finite quiet support

A hidden loop can repeat forever. Conversely, an infinite chain of
hidden stretches visits only listed starting terms. Two starts must
agree, even when there are infinitely many choices of proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Cycle

variable {X Y : Object} {r : Map X Y} {table : Word} (cover : Covers r table)

include cover in
theorem start {x y : Pattern} (edge : r.Hidden y x) : x ∈ terms table := by
  obtain ⟨xs,_,checked,live,sent,quiet⟩ := edge
  cases xs with
  | nil => exact (live rfl).elim
  | cons c cs =>
    obtain ⟨rfl,_⟩ := (cons ..).mp checked
    obtain ⟨a,b,one,_,rfl⟩ := sent
    exact (endpoints _ ((cover c).mpr ⟨a,one,(Map.decomposed.mp quiet).1⟩)).1

theorem later {terms : ℕ → Pattern} (steps : ∀ i, r.Hidden (terms (i+1)) (terms i))
    {i j : ℕ} (incr : i < j) : r.Hidden (terms j) (terms i) := by
  induction j,incr using Nat.le_induction with
  | base => exact steps _
  | succ k _ ih => exact r.hidden_trans ih (steps k)

include cover in
theorem test : risk table = false ↔ r.PreservesProgress := by
  rw [← Bool.not_eq_true,iff_loop cover,r.progress_iff,wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro acyclic
    constructor
    rintro ⟨f,steps⟩
    let g : ℕ → Point table := fun i => ⟨f i,start cover (steps i)⟩
    obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have same : f i = f j := congrArg Subtype.val eq
    apply acyclic
    rcases lt_or_gt_of_ne ne with smaller|larger
    · exact ⟨_,same ▸ (later steps smaller : r.Hidden (f j) (f i))⟩
    · exact ⟨_,same ▸ (later steps larger : r.Hidden (f i) (f j))⟩
  rintro none ⟨x,edge⟩
  exact none.false ⟨fun _ => x,fun _ => edge⟩

end Cycle

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
