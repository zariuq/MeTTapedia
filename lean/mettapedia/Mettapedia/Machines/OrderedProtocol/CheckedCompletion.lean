module

public import Mettapedia.Machines.OrderedProtocol

/-! Executable priority selection on a completed batch. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel

variable {Result : Type*}

def select (isError : Result → Bool) (batch : List Result) : List Result :=
  if batch.any (fun item => !isError item) then batch.filter (fun item => !isError item) else batch

theorem selects (isError : Result → Bool) (batch : List Result) :
    SuccessPriorityRel isError batch (select isError batch) := by
  unfold select
  split
  · rename_i success
    apply successes
    simpa using List.any_eq_true.mp success
  · rename_i noSuccess
    apply allErrors
    intro item member
    have exhausted : (batch.any fun value => !isError value) = false := by simpa using noSuccess
    simpa using List.any_eq_false.mp exhausted item member

theorem select_iff (isError : Result → Bool) (batch chosen : List Result) :
    SuccessPriorityRel isError batch chosen ↔ chosen = select isError batch :=
  ⟨fun licensed => licensed.functional (selects _ _), fun exactOutput => exactOutput ▸ selects _ _⟩

/-- Selection preserves an occurrence-wise correspondence when related
occurrences have the same error classification. -/
theorem select_related {Other : Type*} {R : Result → Other → Prop} {left : Result → Bool} {right : Other → Bool}
    {first : List Result} {second : List Other} (paired : List.Forall₂ R first second)
    (check : ∀ {a b}, R a b → left a = right b) :
    List.Forall₂ R (select left first) (select right second) := by
  have filters : List.Forall₂ R (first.filter (fun row => !left row)) (second.filter (fun row => !right row)) := by
    induction paired with
    | nil => exact .nil
    | @cons a b as bs pair _ ih =>
      simp only [List.filter_cons, check pair]
      split
      · exact .cons pair ih
      · exact ih
  have flags : (first.any fun row => !left row) = (second.any fun row => !right row) := by
    clear filters
    induction paired with
    | nil => rfl
    | cons pair _ ih => simp only [List.any_cons, check pair, ih]
  unfold select
  rw [flags]
  split
  · exact filters
  · exact paired

theorem transfer {Other : Type*} {R : Result → Other → Prop} {left : Result → Bool} {right : Other → Bool}
    {first chosen : List Result} {second : List Other} (source : SuccessPriorityRel left first chosen)
    (paired : List.Forall₂ R first second) (check : ∀ {a b}, R a b → left a = right b) :
    ∃ target, SuccessPriorityRel right second target ∧ List.Forall₂ R chosen target := by
  rw [(select_iff left first chosen).mp source]
  exact ⟨select right second, selects right second, select_related paired check⟩

end Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel
