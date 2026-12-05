module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Forall2

/-! Successful optional traversal preserves ordered input/output relations
and every projection respected by each individual result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.List

universe u v w

theorem option_mapM_forall₂ {α : Type u} {β : Type v} (emit : α → Option β) (inputs : List α) (outputs : List β)
    (read : inputs.mapM emit = some outputs) :
    List.Forall₂ (fun input output => emit input = some output) inputs outputs := by
  induction inputs generalizing outputs with
  | nil =>
      have same : [] = outputs := by simpa using read
      subst outputs
      exact .nil
  | cons first rest ih =>
      cases firstRead : emit first with
      | none => simp [List.mapM_cons, firstRead] at read
      | some head =>
        cases restRead : rest.mapM emit with
        | none => simp [List.mapM_cons, firstRead, restRead] at read
        | some tail =>
          have same : head :: tail = outputs := by simpa [List.mapM_cons, firstRead, restRead] using read
          subst outputs
          exact .cons firstRead (ih tail restRead)

/-- A successful traversal assigns each output to its input occurrence,
including the shared out-of-bounds case. -/
theorem option_mapM_getElem? {α : Type u} {β : Type v} (emit : α → Option β)
    {inputs : List α} {outputs : List β} (read : inputs.mapM emit = some outputs) (i : Nat) :
    inputs[i]?.bind emit = outputs[i]? := by
  have graph := option_mapM_forall₂ emit inputs outputs read
  by_cases source : i < inputs.length
  · have target : i < outputs.length := graph.length_eq ▸ source
    rw [List.getElem?_eq_getElem source, List.getElem?_eq_getElem target, Option.bind_some]
    exact graph.get source target
  · have sourceEnd := Nat.le_of_not_gt source
    have targetEnd : outputs.length ≤ i := graph.length_eq ▸ sourceEnd
    simp [List.getElem?_eq_none sourceEnd, List.getElem?_eq_none targetEnd]

theorem option_mapM_input {α : Type u} {β : Type v} (emit : α → Option β) (inputs : List α)
    {outputs : List β} (read : inputs.mapM emit = some outputs) (input : α) (member : input ∈ inputs) :
    ∃ output, emit input = some output := by
  have graph := option_mapM_forall₂ emit inputs outputs read
  clear read
  induction graph with
  | nil => cases member
  | @cons first head rest tail computed graph ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨head, computed⟩
      · exact ih later

theorem option_mapM_origin {α : Type u} {β : Type v} (emit : α → Option β) (inputs : List α) (outputs : List β)
    (read : inputs.mapM emit = some outputs) (output : β) (member : output ∈ outputs) :
    ∃ input ∈ inputs, emit input = some output := by
  have graph := option_mapM_forall₂ emit inputs outputs read
  clear read
  induction graph with
  | nil => cases member
  | @cons first head rest tail computed graph ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨first, List.mem_cons_self, computed⟩
      · obtain ⟨input, present, result⟩ := ih later
        exact ⟨input, List.mem_cons_of_mem first present, result⟩

/-- A projection law on the actual input occurrences lifts through every successful traversal. -/
theorem option_mapM_projection_on {α : Type u} {β : Type v} {γ : Type w}
    (emit : α → Option β) (inputs : List α) (outputs : List β)
    (inputKey : α → γ) (outputKey : β → γ) (read : inputs.mapM emit = some outputs)
    (preserved : ∀ input ∈ inputs, ∀ output, emit input = some output → outputKey output = inputKey input) :
    outputs.map outputKey = inputs.map inputKey := by
  have graph := option_mapM_forall₂ emit inputs outputs read
  clear read
  induction graph with
  | nil => rfl
  | @cons first head rest tail computed graph ih =>
      rw [List.map_cons, List.map_cons, preserved first List.mem_cons_self head computed]
      rw [ih (fun input member => preserved input (List.mem_cons_of_mem first member))]

theorem option_mapM_projection {α : Type u} {β : Type v} {γ : Type w}
    (emit : α → Option β) (inputs : List α) (outputs : List β)
    (inputKey : α → γ) (outputKey : β → γ) (read : inputs.mapM emit = some outputs)
    (preserved : ∀ input output, emit input = some output → outputKey output = inputKey input) :
    outputs.map outputKey = inputs.map inputKey :=
  option_mapM_projection_on emit inputs outputs inputKey outputKey read
    (fun input _ output computed => preserved input output computed)

theorem option_mapM_exists {α : Type u} {β : Type v} (emit : α → Option β) (inputs : List α)
    (each : ∀ input ∈ inputs, ∃ output, emit input = some output) :
    ∃ outputs, inputs.mapM emit = some outputs := by
  induction inputs with
  | nil => exact ⟨[], rfl⟩
  | cons first rest ih =>
      obtain ⟨head, computed⟩ := each first List.mem_cons_self
      obtain ⟨tail, remaining⟩ := ih (fun input present => each input (List.mem_cons_of_mem first present))
      exact ⟨head :: tail, by simp [List.mapM_cons, computed, remaining]⟩

/-- A finite traversal has a common allowance when each entry eventually
succeeds. This concerns existence of results, not stability of their values. -/
theorem option_mapM_eventually {α : Type u} {β : Type v} (emit : Nat → α → Option β) (inputs : List α)
    (each : ∀ input ∈ inputs, ∃ lower, ∀ allowance, lower ≤ allowance → ∃ output, emit allowance input = some output) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ outputs, inputs.mapM (emit allowance) = some outputs := by
  induction inputs with
  | nil => exact ⟨0, fun _ _ => ⟨[], rfl⟩⟩
  | cons first rest ih =>
    obtain ⟨m, ready⟩ := each first List.mem_cons_self
    obtain ⟨n, later⟩ := ih (fun a member => each a (List.mem_cons_of_mem _ member))
    refine ⟨max m n, fun allowance enough => ?_⟩
    obtain ⟨head, computed⟩ := ready allowance (Nat.le_trans (Nat.le_max_left _ _) enough)
    obtain ⟨tail, remaining⟩ := later allowance (Nat.le_trans (Nat.le_max_right _ _) enough)
    exact ⟨head :: tail, by simp [List.mapM_cons, computed, remaining]⟩

#print axioms option_mapM_forall₂
#print axioms option_mapM_getElem?
#print axioms option_mapM_input
#print axioms option_mapM_origin
#print axioms option_mapM_projection_on
#print axioms option_mapM_projection
#print axioms option_mapM_exists

end Mettapedia.Data.List
