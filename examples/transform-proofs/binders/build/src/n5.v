Section Neg.
Variable D : Type.
Definition n (h : D -> D -> D) : (fun x => h x x) = h x := eq_refl.
End Neg.
