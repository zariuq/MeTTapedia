Section Neg.
Variable D : Type.
Definition n (A : Type) (B : A -> Type) (C : forall w : A, B w -> Type) (x y : A) (hh : x = y) (u : forall v : B x, C x v) : forall v : B y, C y v := @eq_rect A x (fun w => forall v : B w, C x v) u y hh.
End Neg.
