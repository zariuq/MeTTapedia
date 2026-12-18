module

public import Mettapedia.GSLT.Dynamics.DemandIdentification
public import Mettapedia.Computability.SquareExperiments

/-!
# The cost of the missing bit

A separate monitor sees one token per source occurrence. It sends its
final report, not its state history, to the consumer of the pair bag.
No code for the hidden strategy is supplied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification

open Mettapedia.Computability.FiniteIteration Mettapedia.Computability.SquareExperiments
open Multiset

variable {α : Type} {T : Type*}

theorem bounded_iff (x : α) (N : ℕ) (f : ℕ → T) :
    IdentifiesOn (fun b : Multiset α => b.card ≤ N) (f ∘ card) ↔
      Separates N.sqrt f := by
  rw [identifiesOn_iff]
  simp only [Function.comp_apply,card_replicate]
  constructor
  · intro test n hn le
    exact (test x n hn (Nat.le_sqrt.mp le) (le.trans (Nat.sqrt_le_self N))).symm
  · intro sep _ n hn big _
    exact (sep n hn (Nat.le_sqrt.mpr big)).symm

theorem optimal (x : α) (N d : ℕ) :
    (∃ (p : Probe) (read : p.State → Bool), size p ≤ d ∧
      IdentifiesOn (fun b : Multiset α => b.card ≤ N) (read ∘ run p ∘ card)) ↔
        memory N.sqrt ≤ d := by
  simp only [memory_le,CanReport,← Function.comp_assoc,bounded_iff x]

/-- Even an arbitrary final report cannot work for all sizes when
computed by a fixed one-pass finite device. -/
theorem finite_fails (x : α) (p : Probe) (read : p.State → T) :
    ¬ Identifies (read ∘ run p ∘ (card : Multiset α → ℕ)) := by
  intro enough
  obtain ⟨n,many,_,same⟩ := never p read
  have wrong := (identifies_iff _).mp enough x n many
  simp only [Function.comp_apply,card_replicate] at wrong
  exact wrong same.symm

theorem finite_example :
    memory (Nat.sqrt 784) = 30 ∧ memory (Nat.sqrt 25) = 7 := by
  rw [show (784 : ℕ) = 28*28 by decide, show (25 : ℕ) = 5*5 by decide, Nat.sqrt_eq, Nat.sqrt_eq]
  exact ⟨odd_orbit.2.2,small.2.2.2.1⟩

end Mettapedia.GSLT.Dynamics.DemandIdentification
