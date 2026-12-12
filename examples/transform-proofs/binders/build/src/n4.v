Section Neg.
Variable D : Type.
Definition n (f g : D -> D) : (fun x => (fun y => g y) (f x)) = (fun x => g x) := eq_refl.
End Neg.
