module

public import Mettapedia.GSLT.Core.PrefixTopology

/-! # Infinite runs generated solely by finite-prefix vetoes

Over a discrete stream alphabet, a run survives when its every finite word
passes. Such finite-prefix tests represent exactly the closed sets of infinite runs.
The empty word can veto all runs. Eventual truth exhibits the loss from
trying to enforce arbitrary infinite-run acceptance by finite vetoes.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.HistoryResolver.InfiniteRuns
open Set PrefixTopology
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

def survives (keep : List A → Prop) (x : Nat → A) : Prop := ∀ n, keep (word x n)

/-- A property of infinite streams is enforceable by finite-prefix vetoes
if and only if every violating stream eventually has a bad prefix. -/
theorem finite_veto_iff_closed (P : Set (Nat → A)) :
    (∃ keep : List A → Prop, ∀ x, survives keep x ↔ x ∈ P) ↔ IsClosed P := by
  rw [closed_iff_negative]
  constructor
  · rintro ⟨keep,exactAt⟩ x outside
    have denied : ¬ ∀ n, keep (word x n) := fun h => outside ((exactAt x).mp h)
    obtain ⟨n,rejected⟩ := Classical.not_forall.mp denied
    refine ⟨n,(no_iff ..).mpr ?_⟩
    intro y agree member
    have equal : word y n = word x n := by
      have h := (Mettapedia.Logic.StreamPrefix.completes_iff y (word x n)).mp
        ((completes_word x y n).mpr agree)
      simpa only [Mettapedia.Logic.StreamPrefix.prefix_length] using h
    exact rejected (equal ▸ ((exactAt y).mpr member n))
  · intro detect
    let keep := fun u => ∃ y ∈ P, Completes u y
    refine ⟨keep, fun x => ⟨?_,?_⟩⟩
    · intro allowed
      by_contra outside
      obtain ⟨n,bad⟩ := detect x outside
      obtain ⟨y,member,same⟩ := allowed n
      exact (no_iff ..).mp bad ((completes_word x y n).mp same) member
    · intro member n
      exact ⟨x,member,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _)⟩

/-- Arbitrarily late success must remain possible. Every finite all-false
prefix can therefore pass, admitting the infinite all-false run as well. -/
theorem eventual_truth_has_no_finite_veto :
    ¬ ∃ keep : List Bool → Prop, ∀ x, survives keep x ↔ x ∈ Controls.EventuallyTrue :=
  fun realizable => Controls.eventual_not_closed ((finite_veto_iff_closed _).mp realizable)

end Mettapedia.GSLT.HistoryResolver.InfiniteRuns
