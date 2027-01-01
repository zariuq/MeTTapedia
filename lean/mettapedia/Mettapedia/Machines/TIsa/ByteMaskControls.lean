module

public import Mettapedia.Machines.TIsa.ByteMask

/-! # Tests of lane order, presence and width for a single mask operation -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.ByteMask.Controls

open Cells CellEffects

def sample (k : ℕ) : Word := if k = 1 then 0x107 else 0x108

/-- Two selected occurrences of the same location require only one
stored cell. The old value at the destination is one of the inputs.
At positions zero and two its low byte is seven. -/
theorem shared_read :
    (profile [ByteMask.compare [1,2,1] 1 7]).theory.rewrites
      (encode {1,2} sample)
      (encode {1,2} (Function.update sample 1 5)) := by
  apply (one_step _ _ _ _ _ _).mpr
  refine ⟨by decide,by decide,?_⟩
  have mask : pack 7 ([1,2,1].map sample) = 5 := by decide
  rw [write,mask]

theorem reordered :
    pack 7 ([2,1,1].map sample) = 6 ∧ pack 7 ([1,2,1].map sample) = 5 := by decide

theorem missing :
    ¬ ∃ out : Multiset (Cell ℕ), (profile [ByteMask.compare [1,2,1] 1 7]).theory.rewrites
      (encode {1} sample) out := by
  rw [enabled]
  decide

theorem too_wide (keys : Finset ℕ) (before : ℕ → Word) :
    ¬ ∃ out : Multiset (Cell ℕ), (profile [ByteMask.compare (List.range 65) 65 7]).theory.rewrites
      (encode keys before) out := by
  rw [enabled, List.length_range]
  omega

/-- This includes the last legal lane, whose bit has unsigned weight 2^63. -/
theorem broadcast (n : ℕ) (fits : n ≤ 64) :
    (profile [ByteMask.compare (List.range n) n 7]).theory.rewrites
      (encode (Finset.range (n+1)) (fun _ => 7))
      (encode (Finset.range (n+1)) (Function.update (fun _ => 7) n
        (pack 7 ((List.range n).map (fun _ => 7))))) ∧
    ∀ i < n, (pack 7 ((List.range n).map (fun _ => 7))).getLsbD i = true := by
  constructor
  · apply (one_step _ _ _ _ _ _).mpr
    refine ⟨by simpa,?_,rfl⟩
    intro k h
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_range, Finset.mem_range] at *
    omega
  · intro i hi
    rw [bit _ _ (fun _ => 7) (by simpa) (by simpa using hi)]
    rfl

theorem widths :
    (pack 7 ((List.range 16).map (fun _ => 7))).getLsbD 15 ∧
    (pack 7 ((List.range 32).map (fun _ => 7))).getLsbD 31 ∧
    (pack 7 ((List.range 64).map (fun _ => 7))).getLsbD 63 :=
  ⟨(broadcast 16 (by decide)).2 15 (by decide),
   (broadcast 32 (by decide)).2 31 (by decide),
   (broadcast 64 (by decide)).2 63 (by decide)⟩

end Mettapedia.Machines.TIsa.ByteMask.Controls
