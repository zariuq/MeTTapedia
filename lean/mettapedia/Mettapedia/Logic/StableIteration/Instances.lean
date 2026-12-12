module

public import Mettapedia.Logic.StableIteration
public import Mettapedia.Logic.ASP.Checker
public import Mettapedia.GSLT.Parsing.FiniteHornSaturation
public import Mettapedia.Logic.LP.HypotheticalPropositional
public import Mettapedia.GSLT.Logic.KripkeFixedPoint
public import Mettapedia.Machines.CapturedBindingProjection

/-!
# Seven stabilization theorems, one bounded ascent

Each of these was proved on its own; each is `StableIteration` with its own measure:

* `ASP.iterate_fixed_of_measure` (`asp_iterate_fixed_of_measure`) and `ASP.Finset.iterate_card_fixed`
  (`asp_iterate_card_fixed`): monotone iterations.
* `LP.saturate_fixed` (`chainer_saturate_fixed`): forward chaining over a finite atom type.
* `FiniteHornSaturation.saturate_fixed` (`support_saturate_fixed`): forward chaining inside an explicit finite
  support, with no finite atom type.
* `HypotheticalPropositional.iterate_union_stable` (`union_stable`): an inflationary iteration that adds only atoms of
  a bound, from any start, with no monotonicity.
* `KripkeTruth.System.stage_stable` (`kripke_stage_stable`): once a stage of the jump is fixed it stays fixed.
* `CapturedBindingProjection.saturate_fixed` (`captured_saturate_fixed`): reachability saturation over a finite key
  type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.StableIteration.Instances

open Mettapedia.Logic.StableIteration

/-! ## Answer-set checking -/

theorem asp_iterate_fixed_of_measure {β : Type*} [PartialOrder β] {f : β → β} (mono : Monotone f) {p : β}
    (start : p ≤ f p) (μ : β → ℕ) (B : ℕ) (grows : ∀ k, f^[k] p < f^[k + 1] p → μ (f^[k] p) < μ (f^[k + 1] p))
    (bound : ∀ k, μ (f^[k] p) ≤ B) : f (f^[B] p) = f^[B] p :=
  fixed_of_boundedAscent (ascends_of_monotone mono start) μ B grows bound

theorem asp_iterate_card_fixed {β : Type*} [DecidableEq β] {f : Finset β → Finset β} (mono : Monotone f)
    (H : Finset β) (bound : ∀ I, f I ⊆ H) : f (f^[H.card] ∅) = f^[H.card] ∅ :=
  finset_fixed (ascends_of_monotone mono (Finset.empty_subset _)) H fun k => by
    cases k with
    | zero => exact Finset.empty_subset _
    | succ k => rw [Function.iterate_succ_apply']; exact bound _

/-! ## Forward chaining -/

section Chaining

open Mettapedia.Logic.LP

variable {α : Type*} [DecidableEq α]

theorem iterate_eq (P : PropProgram α) (facts : Finset α) (n : ℕ) : iterate P facts n = (step P)^[n] facts := by
  exact Mettapedia.Logic.LP.iterate_eq_function_iterate P facts n

theorem chaining_ascends (P : PropProgram α) (facts : Finset α) : Ascends (step P) facts :=
  ascends_of_inflationary (step_inflationary P) facts

/-- **Forward chaining over a finite atom type is fixed at its saturation.** -/
theorem chainer_saturate_fixed [Fintype α] (P : PropProgram α) (facts : Finset α) :
    step P (saturate P facts) = saturate P facts := by
  exact Mettapedia.Logic.LP.saturate_fixed P facts

open Mettapedia.GSLT.Parsing.FiniteHornSaturation in
/-- **Forward chaining inside a finite support is fixed at its saturation**, with no finite atom type. -/
theorem support_saturate_fixed (P : PropProgram α) (facts : Finset α) :
    step P (Mettapedia.GSLT.Parsing.FiniteHornSaturation.saturate P facts) =
      Mettapedia.GSLT.Parsing.FiniteHornSaturation.saturate P facts := by
  exact Mettapedia.GSLT.Parsing.FiniteHornSaturation.saturate_fixed P facts

end Chaining

/-! ## Inflationary iteration inside a bound -/

section Union

variable {Atom : Type*} [DecidableEq Atom]

/-- **`HypotheticalPropositional.iterate_union_stable`**: an inflationary iteration adding only atoms of `bound`
stops after `|bound| + 1` rounds, from any start and without monotonicity. -/
theorem union_stable (add : Finset Atom → Finset Atom) (bound : Finset Atom) (inside : ∀ set, add set ⊆ bound)
    (start : Finset Atom) :
    add ((fun set => set ∪ add set)^[bound.card + 1] start) ⊆ (fun set => set ∪ add set)^[bound.card + 1] start := by
  exact finset_union_stable add bound inside start (Nat.le_succ _)

end Union

/-! ## The Kripke jump -/

section Kripke

open Mettapedia.GSLT.KripkeTruth

variable {Judgment : Type*} {Base : Type*} (system : System Judgment Base)

theorem stage_eq_iterate (n : ℕ) : system.stage n = system.jump^[n] Valuation.bottom := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **`KripkeTruth.System.stage_stable`**: once a stage of the jump is fixed it stays fixed. -/
theorem kripke_stage_stable {n : ℕ} (fixed : system.stage (n + 1) = system.stage n) :
    ∀ m, n ≤ m → system.stage m = system.stage n := by
  exact system.stage_stable fixed

end Kripke

/-! ## Reachability saturation -/

section Captured

open Mettapedia.Machines.CapturedBindingProjection

variable {Key : Type} [DecidableEq Key] [Fintype Key]

omit [Fintype Key] in
theorem captured_saturate_eq (edges : Key → Finset Key) (seed : Finset Key) (n : ℕ) :
    saturate edges seed n = (expand edges)^[n] seed := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **`CapturedBindingProjection.saturate_fixed`**: reachability saturation is fixed after as many rounds as keys. -/
theorem captured_saturate_fixed (edges : Key → Finset Key) (seed : Finset Key) :
    expand edges (saturate edges seed (Fintype.card Key)) = saturate edges seed (Fintype.card Key) := by
  have fixed := finset_fixed (ascends_of_inflationary (known_subset_expand edges) seed) Finset.univ
    fun _ => Finset.subset_univ _
  rw [Finset.card_univ] at fixed
  rw [captured_saturate_eq]
  exact fixed

end Captured

end Mettapedia.Logic.StableIteration.Instances
