Section Neg.
Variable D : Type.
Definition n (g k : D -> D) : forall y, (fun x : D => g x) (k y) = g y := fun y => (eq_refl : (fun _ : D => g y) (k y) = g y).
End Neg.
