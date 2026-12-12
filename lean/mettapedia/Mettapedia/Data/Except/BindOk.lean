module

@[expose] public section

/-! A bind of `Except` that succeeds: its first step succeeded, and so did its continuation. -/

set_option autoImplicit false

namespace Except

universe u v w

/-- **Inverting a successful bind**: the first step succeeded with some value, and the continuation
succeeds at that value. -/
theorem bind_eq_ok {α : Type u} {β : Type v} {ε : Type w} {step : Except ε α} {next : α → Except ε β} {value : β}
    (ran : step.bind next = .ok value) : ∃ middle, step = .ok middle ∧ next middle = .ok value := by
  cases step with
  | error error => cases ran
  | ok middle => exact ⟨middle, rfl, ran⟩

end Except
