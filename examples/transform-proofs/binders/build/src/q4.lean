example : ∀ x : Nat, ∃ y : Nat, ∀ x : Nat, y = x := fun x => ⟨x, fun x => rfl⟩
