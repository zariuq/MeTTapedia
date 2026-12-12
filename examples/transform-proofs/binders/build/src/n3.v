Section Neg.
Variable D : Type.
Definition n (inv : D -> D) (ax : forall x, inv (inv x) = x) (a b : D) : inv (inv (inv a)) = inv b := ax (inv a).
End Neg.
