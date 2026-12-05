theorem lemK {D : Type} (t c : D) : (fun _ : D => t) c = t := rfl
example {D : Type} (g k : D → D) : ∀ y, (fun x : D => g x) (k y) = g y := fun y => lemK (g y) (k y)
