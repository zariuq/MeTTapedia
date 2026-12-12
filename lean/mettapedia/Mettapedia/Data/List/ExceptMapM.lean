module

public import Mathlib.Data.List.Basic

/-! A successful ordered exception traversal retains an input origin for
every output occurrence. No injectivity or distinctness is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.List

theorem mapM_success_forall₂ {α β ε : Type} (emit : α → Except ε β) (inputs : List α) (outputs : List β)
    (read : inputs.mapM emit = .ok outputs) : List.Forall₂ (fun input output => emit input = .ok output) inputs outputs := by
  induction inputs generalizing outputs with
  | nil =>
    have same : [] = outputs := by simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using read
    subst outputs
    exact .nil
  | cons first rest ih =>
    cases firstRead : emit first with
    | error reason => simp only [List.mapM_cons, firstRead, bind, Except.bind] at read; cases read
    | ok head =>
      cases restRead : rest.mapM emit with
      | error reason => simp only [List.mapM_cons, firstRead, restRead, bind, Except.bind] at read; cases read
      | ok tail =>
        have same : head :: tail = outputs := by
          simpa only [List.mapM_cons, firstRead, restRead, bind, Except.bind, pure, Except.pure, Except.ok.injEq] using read
        subst outputs
        exact .cons firstRead (ih tail restRead)

theorem mapM_success_origin {α β ε : Type} (emit : α → Except ε β) (inputs : List α) (outputs : List β)
    (read : inputs.mapM emit = .ok outputs) (output : β) (member : output ∈ outputs) :
    ∃ input ∈ inputs, emit input = .ok output := by
  have graph := mapM_success_forall₂ emit inputs outputs read
  clear read
  induction graph with
  | nil => cases member
  | @cons first head rest tail computed graph ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first, List.mem_cons_self, computed⟩
    · obtain ⟨input, present, result⟩ := ih later
      exact ⟨input, List.mem_cons_of_mem first present, result⟩

theorem mapM_narrow {A B E : Type} {first second : A → Except E B}
    {rawScope : A → Bool} {decodedScope : B → Bool} {inputs : List A} {outputs : List B}
    (read : inputs.mapM first = .ok outputs)
    (localProof : ∀ a b, first a = .ok b → rawScope a = decodedScope b ∧
      (decodedScope b = true → second a = .ok b)) :
    inputs.all rawScope = outputs.all decodedScope ∧
      (outputs.all decodedScope = true → inputs.mapM second = .ok outputs) := by
  have pair := Mettapedia.Data.List.mapM_success_forall₂ first inputs outputs read
  clear read
  induction pair with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | @cons a b xs ys read rest ih =>
    obtain ⟨same,narrow⟩ := localProof a b read
    refine ⟨by simp only [List.all_cons,same,ih.1],?_⟩
    intro stable
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp stable
    simp only [List.mapM_cons,narrow first,ih.2 tail,bind,Except.bind,pure,Except.pure]

#print axioms mapM_success_forall₂
#print axioms mapM_success_origin

end Mettapedia.Data.List
