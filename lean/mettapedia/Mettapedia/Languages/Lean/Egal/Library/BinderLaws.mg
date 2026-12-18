(** Binder congruence across equal domains, and the typing of an eta expansion: the images
    of Lean's congruence of abstractions and of products when the two domains are equal
    only by an equation, and of the membership of an eta-expanded function.
    Read after Library/FunctionEta.mg. **)

Theorem Lean_lam_cong : forall X X', X = X' -> forall F G:set -> set,
  (forall x :e X, F x = G x) -> (fun x :e X => F x) = (fun x :e X' => G x).
let X X'. assume HX: X = X'. let F G. assume H: forall x :e X, F x = G x.
rewrite <- HX.
exact lam_ext X F G H.
Qed.

Theorem Lean_Pi_cong : forall X X', X = X' -> forall Y Z:set -> set,
  (forall x :e X, Y x = Z x) -> (Pi_ x :e X, Y x) = (Pi_ x :e X', Z x).
let X X'. assume HX: X = X'. let Y Z. assume H: forall x :e X, Y x = Z x.
rewrite <- HX.
exact Pi_family_eq X Y Z H.
Qed.

Theorem Lean_eta_In : forall X, forall Y:set -> set, forall f :e (Pi_ x :e X, Y x),
  (fun x :e X => f x) :e (Pi_ x :e X, Y x).
let X Y f. assume Hf: f :e (Pi_ x :e X, Y x).
rewrite LeanEta X Y f Hf.
exact Hf.
Qed.
