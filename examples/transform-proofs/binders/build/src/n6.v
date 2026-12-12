Section Neg.
Variable D : Type.
Definition n (f g : D -> D -> D) (a b : D) (hyp : a = b) : (fun x => f a (g x a)) = (fun x => f a (g x b)) := @eq_rect D a (fun z => (fun x => f a (g x a)) = (fun x => f z (g x a))) eq_refl b hyp.
End Neg.
