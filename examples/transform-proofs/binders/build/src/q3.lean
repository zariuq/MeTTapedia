example : ∀ x : Nat, ∃ y : Nat, ∀ z : Nat, y = x := fun x => ⟨x, fun z => rfl⟩
