module

public import Mettapedia.Machines.BranchLocalNeed.LocalSteps
public import Mettapedia.GSLT.Distinction.OrderedSimulation

/-!
# Resuming the ordered frontier with local control steps

The language-specific local transitions of an extension consume fuel just
as protocol transitions do. The retained object is a list of whole machine
occurrences, not a list of successful answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.NeedLocalSteps

open NeedReference Mettapedia.GSLT.Distinction

variable {Origin Local Resume Rule Value StableFault RetryableFault Effect : Type*}
  (ext : Extension Origin Local Resume Rule Value StableFault RetryableFault Effect)

def ordered : OrderedSystem (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :=
  ⟨step ext, isHalted⟩

/-- A local interception changes no world component. Thus an
instruction invariant of the reference protocol survives every
interception policy, including one installed only for a single step. -/
theorem advance_preserves_world
    {P : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (law : WorldInstructionInvariant P)
    {x y : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (holds : P x.world) (hy : y ∈ advance ext x) : P y.world := by
  unfold advance at hy
  split at hy
  · rw [List.mem_singleton.mp hy]
    exact holds
  · rcases successor_world_eq_or_reference ext x hy with same|edge
    · rwa [same]
    · exact step_preserves_world law ext.reference _ _ holds edge

theorem frontier_preserves_world
    {P : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (law : WorldInstructionInvariant P) (n : ℕ)
    (xs : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (ok : ∀ x ∈ xs, P x.world) :
    ∀ x ∈ runFrontier ext n xs, P x.world := by
  induction n generalizing xs with
  | zero => exact ok
  | succ n ih =>
    rw [runFrontier]
    split
    · exact ok
    apply ih
    intro x h
    obtain ⟨parent,hp,step⟩ := List.mem_flatMap.mp h
    exact advance_preserves_world ext law (ok _ hp) step

theorem ordered_advance (m : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    (ordered ext).advance m = advance ext m := by
  simp only [OrderedSystem.advance, ordered, advance]
  cases step ext m <;> rfl

theorem ordered_run (fuel : ℕ)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)) :
    (ordered ext).runFrontier fuel states = runFrontier ext fuel states := by
  induction fuel generalizing states with
  | zero => rfl
  | succ fuel ih =>
    simp only [OrderedSystem.runFrontier, runFrontier, ih,
      show (ordered ext).halted = isHalted from rfl, funext (ordered_advance ext)]

theorem runFrontier_add (before after : ℕ)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)) :
    runFrontier ext (before + after) states = runFrontier ext after (runFrontier ext before states) := by
  simp only [← ordered_run, OrderedSystem.runFrontier_add]

theorem runFrontier_halted (fuel : ℕ)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (halted : states.all isHalted = true) : runFrontier ext fuel states = states := by
  rw [← ordered_run]
  exact (ordered ext).runFrontier_halted fuel states halted

theorem ordered_inert (m : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (halted : (ordered ext).halted m = true) : (ordered ext).step m = [] := by
  obtain ⟨_, control, _⟩ := m
  cases control <;> first | rfl | cases halted

theorem runFrontier_append (fuel : ℕ)
    (xs ys : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)) :
    runFrontier ext fuel (xs ++ ys) = runFrontier ext fuel xs ++ runFrontier ext fuel ys := by
  simp only [← ordered_run, OrderedSystem.runFrontier_append _ (ordered_inert ext)]

/-- A completed block may be put aside while its neighbors continue,
including under a different service. The block stays at its original
position. This does not authorize emitting it before an unfinished prefix. -/
theorem retain_block (fuel : ℕ)
    (xs done ys : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (halted : done.all isHalted = true) :
    runFrontier ext fuel (xs ++ done ++ ys) =
      runFrontier ext fuel xs ++ done ++ runFrontier ext fuel ys := by
  rw [runFrontier_append, runFrontier_append, runFrontier_halted ext fuel done halted]

/-- Agreement up to a cut suffices for replacing its prefix, for any
later extension. In particular later transitions need not agree with the
ones that produced the retained state. -/
theorem replace_prefix
    (other later : Extension Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (before after : ℕ)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (same : ∀ i < before, ∀ m ∈ runFrontier ext i states, step ext m = step other m) :
    runFrontier later after (runFrontier ext before states) =
      runFrontier later after (runFrontier other before states) := by
  suffices eq : runFrontier ext before states = runFrontier other before states by rw [eq]
  induction before with
  | zero => rfl
  | succ n ih =>
    rw [runFrontier_add ext n 1, runFrontier_add other n 1, ← ih (fun i hi => same i (by omega))]
    simp only [runFrontier]
    split
    · rfl
    · simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro m hm
      simp only [advance, same n (by omega) m hm]

end Mettapedia.Machines.BranchLocalNeed.NeedLocalSteps
