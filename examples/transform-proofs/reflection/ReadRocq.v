From Ltac2 Require Import Ltac2.
Definition once (A : Type) (B : A -> Type) (x y z : A) (p : x = y) (q : y = z) (u : B x) : B y :=
  @eq_rect A x B u y p.
Definition twice (A : Type) (B : A -> Type) (x y z : A) (p : x = y) (q : y = z) (u : B x) : B z :=
  @eq_rect A y B (@eq_rect A x B u y p) z q.

Ltac2 rec project t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel i => Message.of_int (Int.sub i 1)
  | Constr.Unsafe.App h args =>
    if Bool.and (Constr.equal h constr:(@eq_rect)) (Int.equal (Array.length args) 6)
    then let ports := List.fold_right (fun i rest =>
         Message.concat (Message.of_string " ") (Message.concat (project (Array.get args i)) rest))
         [0;2;1;4;5;3] (Message.of_string ")")
         in Message.concat (Message.of_string "(move") ports
    else Control.throw_invalid_argument "unexpected proof head"
  | _ => Control.throw_invalid_argument "outside the transport fragment"
  end.
Ltac2 rec body n t :=
  if Int.equal n 0 then project t
  else match Constr.Unsafe.kind t with
       | Constr.Unsafe.Lambda _ b => body (Int.sub n 1) b
       | _ => Control.throw_invalid_argument "expected the eight-parameter telescope"
       end.
Ltac2 Eval Message.print (Message.concat (Message.of_string "WIRE once ")
  (body 8 (eval unfold once in once))).
Ltac2 Eval Message.print (Message.concat (Message.of_string "WIRE twice ")
  (body 8 (eval unfold twice in twice))).
