example (R : Nat → Nat → Prop) : (∀ x, ∃ y, R x y) → ∃ y, ∀ x, R x y := fun h => ⟨y, fun x => (h x).elim (fun y k => k)⟩
