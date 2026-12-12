From Ltac2 Require Import Ltac2.
Fixpoint flipN (n : nat) (b : bool) : bool :=
  match n with
  | O => b
  | S k => if b then flipN k false else flipN k true
  end.
Definition odd : flipN 5 false = true := eq_refl.

Ltac2 rec numeral n :=
  if Constr.equal n constr:(O) then 0 else
  match Constr.Unsafe.kind n with
  | Constr.Unsafe.App h args =>
     if Bool.and (Constr.equal h constr:(S)) (Int.equal (Array.length args) 1)
     then Int.add 1 (numeral (Array.get args 0))
     else Control.throw_invalid_argument "expected numeral"
  | _ => Control.throw_invalid_argument "expected numeral"
  end.
Ltac2 boolean b :=
  if Constr.equal b constr:(true) then Message.of_string "true"
  else if Constr.equal b constr:(false) then Message.of_string "false"
  else Control.throw_invalid_argument "expected a boolean".
Ltac2 operand t :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App h args =>
    if Bool.and (Constr.equal h constr:(flipN)) (Int.equal (Array.length args) 2)
    then Message.concat (Message.of_string "(flipN ")
      (Message.concat (Message.of_int (numeral (Array.get args 0)))
       (Message.concat (Message.of_string " ")
        (Message.concat (boolean (Array.get args 1)) (Message.of_string ")"))))
    else Control.throw_invalid_argument "unknown application"
  | _ => boolean t
  end.
Ltac2 emit ty pf :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.App eq args =>
    match Constr.Unsafe.kind pf with
    | Constr.Unsafe.App refl witness =>
      if Bool.and (Constr.equal eq constr:(@eq)) (Constr.equal refl constr:(@eq_refl))
      then Message.print (Message.concat (Message.of_string "SOURCE odd (= ")
        (Message.concat (operand (Array.get args 1)) (Message.concat (Message.of_string " ")
        (Message.concat (operand (Array.get args 2)) (Message.concat (Message.of_string ") (refl ")
        (Message.concat (operand (Array.get witness 1)) (Message.of_string ")")))))))
      else Control.throw_invalid_argument "unexpected equality proof"
    | _ => Control.throw_invalid_argument "wrong proof shape"
    end
  | _ => Control.throw_invalid_argument "wrong goal shape"
  end.
Ltac2 Eval emit (Constr.type constr:(odd)) (eval unfold odd in odd).
