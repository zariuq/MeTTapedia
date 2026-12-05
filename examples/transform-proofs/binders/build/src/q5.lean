example (R : Nat → Nat → Prop) : (∃ y, ∀ x, R x y) → ∀ x, ∃ y, R x y := fun h x => h.elim (fun y k => ⟨y, k x⟩)
