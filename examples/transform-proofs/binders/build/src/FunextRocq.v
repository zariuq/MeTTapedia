(* Congruence under a binder from a pointwise equation: in Rocq it rests on an axiom. *)
Require Import FunctionalExtensionality.
Definition p4b (D : Type) (f g : D -> D) (hp : forall x, f x = g x) : (fun x => f x) = (fun x => g x) :=
  functional_extensionality _ _ hp.
Print Assumptions p4b.
