module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixCount
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTrials

/-!
# A sharp family on an installed retry rule

For a fixed source and receiving word, every positive composition of
the receiving length occurs. Each cut gives a different record even
though the ordered source and receiving events do not change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Count
variable {x : State A} (e : Firing A) (here : Edge A x x e)

theorem repeats (n : ℕ) :
    authentic (Retry.ticks e here n) = List.replicate n e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (e :: ·) ih

include here in
theorem full_cut (n j : ℕ) (h : j < n) :
    ∃ b, blockAt (A := A) e.val.start e.val.finish
      ((List.replicate n e).take (j+1)) = some b := by
  obtain ⟨l,r⟩ := Prod.mk.inj here.down
  have eq : ((List.replicate n e).take (j+1)) = List.replicate (j+1) e := by
    rw [List.take_replicate,min_eq_left h]
  erw [eq,l,r]
  let b : Block A x x := ⟨Retry.ticks e here (j+1),by rw [Retry.length];omega⟩
  refine ⟨b,(block_iff ..).mpr ?_⟩
  rw [← repeats e here (j+1)]
  rfl

include here in
theorem attain (k m : ℕ) :
    (choices (id : State A → State A) (List.replicate k e) (List.replicate m e)).length =
      partitions k m := by
  induction k generalizing m with
  | zero => cases m <;> simp [choices,partitions,List.replicate_succ]
  | succ k ih =>
    rw [List.replicate_succ,total,partitions,List.length_replicate]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i mem
    obtain ⟨b,h⟩ := full_cut e here m i (List.mem_range.mp mem)
    unfold sectionAt
    erw [h]
    simp [ih]

theorem maximum (k m : ℕ) :
    (plans (id : State A → State A) (Retry.history e here k)
      (Retry.history e here m)).length = m.choose k := by
  have ok : endpoints (id : State A → State A) (Retry.history e here k) (Retry.history e here m) :=
    (endpoints_iff ..).mpr ⟨rfl,rfl⟩
  rw [plans,ite_eq_left ok]
  change (choices (id : State A → State A) (authentic (Retry.ticks e here (k+1)))
    (authentic (Retry.ticks e here (m+1)))).length = _
  rw [repeats,repeats,attain e here,binomial]

theorem retry (n : ℕ) :
    2^n ≤ (plans (id : State Trials.L → State Trials.L) (Trials.h n) (Trials.h (2*n))).length := by
  exact (many n).trans (by rw [binomial];exact (maximum Retry.pulse (x := Retry.retry) ⟨rfl⟩ n (2*n)).ge)

end Count

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
