module

public import Mettapedia.Languages.Micromath.InstructionSemantics

/-! A Micromath inference reads all its premises in the old state. A target
may overwrite a cited slot as long as that slot has no surviving observer. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathSlotReuse

open Mettapedia.Languages.Micromath
open InstructionSemantics

def reads : Inference → List Nat
  | .subst1 i j k l | .subst2 i j k l => [i, j, k, l]
  | _ => []

def locate (slot : Nat → Nat) : Inference → Inference
  | .subst1 i j k l => .subst1 (slot i) (slot j) (slot k) (slot l)
  | .subst2 i j k l => .subst2 (slot i) (slot j) (slot k) (slot l)
  | op => op

theorem result_locate (op : Inference) (slot : Nat → Nat) (s t : State)
    (same : ∀ i ∈ reads op, s.slot i = t.slot (slot i)) :
    op.result s.slot = (locate slot op).result t.slot := by
  cases op with
  | proj1 | proj2 | refl => rfl
  | subst1 i j k l | subst2 i j k l =>
    simp only [Inference.result, locate]
    rw [same i (by simp [reads]), same j (by simp [reads]),
      same k (by simp [reads]), same l (by simp [reads])]

def observe (s : State) (dest : Nat) (keep : List Nat) : Nat × Claim × List Claim :=
  (s.frontier, s.slot dest, keep.map s.slot)

private theorem kept_after_write (slot : Nat → Nat) (s t : State)
    (dest dest' : Nat) (keep : List Nat) (claim : Claim)
    (retained : ∀ i ∈ keep, s.slot i = t.slot (slot i))
    (free : ∀ i ∈ keep, i ≠ dest ∧ slot i ≠ dest') :
    keep.map (Function.update s.slot dest claim) =
      keep.map (Function.update t.slot dest' claim ∘ slot) := by
  apply List.map_congr_left
  intro i hi
  simp [Function.update_of_ne (free i hi).1, Function.update_of_ne (free i hi).2,
    retained i hi]

/-- Execute the same inference with different slot addresses. Success and
refusal agree, and success retains the result and all the surviving values
in order. The destination can be one of the slots read by the inference. -/
theorem infer_reuse (op : Inference) (slot : Nat → Nat) (s t : State)
    (dest dest' : Nat) (keep : List Nat)
    (frontier : s.frontier = t.frontier)
    (premises : ∀ i ∈ reads op, s.slot i = t.slot (slot i))
    (retained : ∀ i ∈ keep, s.slot i = t.slot (slot i))
    (free : ∀ i ∈ keep, i ≠ dest ∧ slot i ≠ dest') :
    (step s (.infer op dest)).map (fun next => observe next dest keep) =
    (step t (.infer (locate slot op) dest')).map
      (fun next => observe next dest' (keep.map slot)) := by
  simp only [step]
  rw [← result_locate op slot s t premises]
  cases op.result s.slot with
  | none => rfl
  | some claim =>
    simp only [Option.map_some, observe, Function.update_self, frontier,
      List.map_map, Option.some.injEq, Prod.mk.injEq, true_and]
    exact kept_after_write slot s t dest dest' keep claim retained free

theorem define_reuse (f x y : Symbol) (slot : Nat → Nat) (s t : State)
    (dest dest' : Nat) (keep : List Nat)
    (frontier : s.frontier = t.frontier)
    (retained : ∀ i ∈ keep, s.slot i = t.slot (slot i))
    (free : ∀ i ∈ keep, i ≠ dest ∧ slot i ≠ dest') :
    (step s (.define f x y dest)).map (fun next => observe next dest keep) =
    (step t (.define f x y dest')).map (fun next => observe next dest' (keep.map slot)) := by
  by_cases ok : f ≤ t.frontier ∧ x ≤ t.frontier ∧ y ≤ t.frontier
  · simp only [step, frontier, ok, ↓reduceIte, Option.map_some, observe,
      Function.update_self, List.map_map, Option.some.injEq, Prod.mk.injEq, true_and]
    exact kept_after_write slot s t dest dest' keep _ retained free
  · simp [step, frontier, ok]

theorem opaque_reuse (slot : Nat → Nat) (s t : State) (keep : List Nat)
    (frontier : s.frontier = t.frontier)
    (retained : ∀ i ∈ keep, s.slot i = t.slot (slot i)) :
    (step s .opaque).map (fun next => (next.frontier, keep.map next.slot)) =
    (step t .opaque).map (fun next => (next.frontier, (keep.map slot).map next.slot)) := by
  simp only [step, Option.map_some, frontier, List.map_map,
    Option.some.injEq, Prod.mk.injEq, true_and]
  exact List.map_congr_left retained

private def exampleState (offset : Nat) : State :=
  ⟨1, fun i => if i = offset + 1 then projectionFirst 1 0
       else if i = offset + 2 then projectionSecond 17 19
       else if i = offset + 3 then projectionFirst 17 19 else reflexivity 5⟩

example :
    (step (exampleState 0) (.infer (.subst1 1 2 3 2) 5)).map
      (fun next => observe next 5 [4]) =
    (step (exampleState 10) (.infer (.subst1 11 12 13 12) 12)).map
      (fun next => observe next 12 [14]) := by decide

example :
    (step (exampleState 0) (.infer (.subst1 1 2 3 2) 5)).map
      (fun next => observe next 5 [2]) ≠
    (step (exampleState 10) (.infer (.subst1 11 12 13 12) 12)).map
      (fun next => observe next 12 [12]) := by decide

end Mettapedia.Logic.TierZero.Adequacy.MicromathSlotReuse
