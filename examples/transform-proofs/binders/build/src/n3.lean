example {D : Type} (inv : D → D) (ax : ∀ x, inv (inv x) = x) (a b : D) : inv (inv (inv a)) = inv b := ax (inv a)
