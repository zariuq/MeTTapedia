module

public import Mettapedia.Coalgebra.StreamCycle
public import Mettapedia.SetTheory.Hyperuniverse.StreamResolution

/-!
# Closing finite observations of streams by a repeated pair of states

Any distinction requiring at least as much apparatus after a delay
can be searched on a complete traversed period plus its transient
prefix. Specialize to membership observations of labelled hypersets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.StreamResolution

open StreamFinality StreamGSLT StreamCycle
open Mettapedia.SetTheory.Hyperuniverse.StreamResolution

universe u v w

variable {L : Type u} (p : Coalgebra.{u,v} L) (q : Coalgebra.{u,w} L)
    (x : p.Carrier) (y : q.Carrier)

theorem before_repeat (D : ℕ → L → L → Prop)
    (earlier : ∀ i j a b, i ≤ j → D j a b → D i a b)
    {i j : ℕ} (lt : i < j) (hit : pairAt p q x y i = pairAt p q x y j) :
    (∃ k, D k (unfold p x k) (unfold q y k)) ↔
      ∃ k < j, D k (unfold p x k) (unfold q y k) := by
  refine ⟨?_,fun ⟨k,_,e⟩ => ⟨k,e⟩⟩
  rintro ⟨k,e⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < j
    · exact ⟨k,small,e⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    obtain ⟨a,b⟩ := Prod.mk.inj hit
    rw [← after p x,← after q y,← a,← b,after,after] at e
    exact ih (i+r) (by omega) (earlier _ _ _ _ (by omega) e)

open Mettapedia.SetTheory.Hyperuniverse (shadowAt)

variable (readout : L → ℕ)

/-- At the first state return the witnesses already seen determine
every horizon, even if neither output sequence has been fully read. -/
theorem membership {i j : ℕ} (lt : i < j)
    (hit : pairAt p q x y i = pairAt p q x y j) (d : ℕ) :
    shadowAt (stream.{u} (readout ∘ unfold p x)) d ≠
      shadowAt (stream.{u} (readout ∘ unfold q y)) d ↔
      ∃ k < j, readout (unfold p x k) ≠ readout (unfold q y k) ∧
        3*(k+1) + min (readout (unfold p x k)) (readout (unfold q y k)) < d := by
  rw [detects]
  exact before_repeat p q x y (fun k a b => readout a ≠ readout b ∧
    3*(k+1) + min (readout a) (readout b) < d)
    (fun _ _ _ _ _ h => ⟨h.1,by have := h.2; omega⟩) lt hit

/-- Transient coincidences of output values do not suffice. -/
abbrev countdown : Coalgebra.{0,0} ℕ :=
  ⟨ℕ,fun n => if n = 0 then 1 else 0,Nat.pred⟩

theorem same_early :
    (∀ i < 2, unfold countdown 2 i = unfold countdown 3 i) ∧
      unfold countdown 2 2 ≠ unfold countdown 3 2 ∧
      shadowAt (stream.{0} (unfold countdown 2)) 10 ≠
        shadowAt (stream.{0} (unfold countdown 3)) 10 := by
  refine ⟨?_,by decide,(detects ..).mpr ⟨2,by decide,by decide⟩⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> rfl

end Mettapedia.Coalgebra.StreamResolution
