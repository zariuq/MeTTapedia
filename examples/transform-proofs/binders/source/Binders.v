(* The seven binder proofs as Rocq checks them. *)
Section Proofs.
Variable D : Type.
Definition p1 (f : D -> D -> D) (g : D -> D) (a : D) : (fun x => f x x) (g a) = f (g a) (g a) := eq_refl.
Definition p2 (f : D -> D -> D) : (fun y => (fun x => fun y' => f x y') y) = (fun y => fun y' => f y y') := eq_refl.
Definition p2r (f : D -> D -> D) : (fun z => (fun x => fun z => f x z) z) = (fun z => fun y => f z y) := eq_refl.
Definition p3g (inv : D -> D) (ax : forall x, inv (inv x) = x) : forall y, inv (inv (inv y)) = inv y :=
  fun y => ax (inv y).
Definition p3 (inv : D -> D) (ax : forall x, inv (inv x) = x) (a : D) : inv (inv (inv a)) = inv a := p3g inv ax a.
Definition p4 (f g : D -> D) : (fun x => (fun y => g y) (f x)) = (fun x => g (f x)) := eq_refl.
Definition p5 (h : D -> D -> D) (a : D) : (fun x => h a x) = h a := eq_refl.
Definition p6 (f g : D -> D -> D) (a b : D) (hyp : a = b) : (fun x => f a (g x a)) = (fun x => f a (g x b)) :=
  @eq_rect D a (fun z => (fun x => f a (g x a)) = (fun x => f a (g x z))) eq_refl b hyp.
Definition lemK (t c : D) : (fun _ : D => t) c = t := eq_refl.
Definition p7a (a b : D) : (fun _ : D => a) b = a := lemK a b.
Definition p7b (g k : D -> D) : forall y, (fun _ : D => g y) (k y) = g y := fun y => lemK (g y) (k y).
Definition p10 (A : Type) (B : A -> Type) (C : forall w : A, B w -> Type) (x y : A) (hh : x = y)
  (u : forall v : B x, C x v) : forall v : B y, C y v := @eq_rect A x (fun w => forall v : B w, C w v) u y hh.
Definition p10r (A : Type) (B : A -> Type) (C : forall w : A, B w -> Type) (x y : A) (hh : x = y)
  (u : forall v : B x, C x v) : forall z : B y, C y z := @eq_rect A x (fun w => forall v : B w, C w v) u y hh.
End Proofs.
