(** Function eta: the image of Lean's eta rule.  A function is the set of the pairs
    (x, y) with y :e F x, and a member of Pi_ x :e X, Y x is a set of pairs whose first
    components lie in X, so a member of a product is the function of its own values.
    Read after Library/Typing.mg. **)

Theorem LeanEta : forall X, forall Y:set -> set, forall f :e (Pi_ x :e X, Y x),
  (fun x :e X => f x) = f.
let X Y f. assume Hf: f :e (Pi_ x :e X, Y x).
claim Lsub: f c= (Sigma_ x :e X, Union (Y x)).
{ exact PowerE (Sigma_ x :e X, Union (Y x)) f
    (SepE1 (Power (Sigma_ x :e X, Union (Y x))) (fun g => forall x :e X, g x :e Y x) f Hf). }
apply set_ext.
- let z. assume Hz: z :e (fun x :e X => f x).
  apply lamE X (fun x => f x) z Hz.
  let x. assume Hx. apply Hx.
  assume Hx1: x :e X. assume Hx2: exists y :e f x, z = setsum x y.
  apply Hx2.
  let y. assume Hy. apply Hy.
  assume Hy1: y :e f x. assume Hz1: z = setsum x y.
  rewrite Hz1.
  exact apE f x y Hy1.
- let z. assume Hz: z :e f.
  apply Sigma_E X (fun x => Union (Y x)) z (Lsub z Hz).
  let x. assume Hx. apply Hx.
  assume Hx1: x :e X. assume Hx2: exists y :e Union (Y x), z = setsum x y.
  apply Hx2.
  let y. assume Hy. apply Hy.
  assume _: y :e Union (Y x). assume Hz1: z = setsum x y.
  rewrite Hz1.
  apply lamI X (fun x => f x) x Hx1 y.
  prove y :e f x.
  apply apI f x y.
  rewrite <- Hz1. exact Hz.
Qed.
