From Ltac2 Require Import Ltac2.
From Corelib Require Import Classes.RelationClasses.
Definition selfCase (A : Type) (a : A) : a = a := @eq_refl A a.
Ltac2 port t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Rel n => Message.of_int (Int.sub n 1)
  | _ => Control.throw_invalid_argument "expected a variable"
  end.
Ltac2 rec peel t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda _ b => peel b
  | Constr.Unsafe.Prod _ b => peel b
  | _ => t
  end.
Ltac2 emit label ty pf :=
  match Constr.Unsafe.kind (peel ty) with
  | Constr.Unsafe.App eq args =>
    match Constr.Unsafe.kind (peel pf) with
    | Constr.Unsafe.App refl witness =>
      if Bool.and (Constr.equal eq constr:(@eq)) (Constr.equal refl constr:(@eq_refl))
      then Message.print (Message.concat (Message.of_string label)
        (Message.concat (port (Array.get args 1)) (Message.concat (Message.of_string " ")
        (Message.concat (port (Array.get args 2)) (Message.concat (Message.of_string ") (refl ")
        (Message.concat (port (Array.get witness 1)) (Message.of_string ")")))))))
      else Control.throw_invalid_argument "unexpected proof"
    | _ => Control.throw_invalid_argument "expected reflexivity"
    end
  | _ => Control.throw_invalid_argument "expected equality"
  end.
Ltac2 Eval emit "SOURCE selfCase (= " (Constr.type constr:(selfCase)) (eval unfold selfCase in selfCase).

(* Supply the ordinary carrier and element to the installed reflexivity
   instance. Unfold that instance to read its own proof constructor. *)
Ltac2 Eval
  let source := constr:(fun (A : Type) (a : A) => @eq_Reflexive A a) in
  let unfolded := eval cbv beta delta [eq_Reflexive] in $source in
  emit "SOURCE eq_Reflexive (= " (Constr.type source) unfolded.
