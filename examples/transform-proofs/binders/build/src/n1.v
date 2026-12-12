Section Neg.
Variable D : Type.
Definition n (f : D -> D -> D) (g : D -> D) (a : D) : (fun x => f x x) (g a) = f (g a) a := eq_refl.
End Neg.
