(** Level equivalence: the image of Lean's comparison of sorts.  Levels are read as natural
    numbers: max is their union, and imax is 0 at 0 and max elsewhere.  These equations read
    a closed level to its value, so two equivalent closed levels read to one number, and
    their sorts are one set (f_eq_i LeanSort).  Read after LeanInEgal.mg. **)

Theorem LeanLevelMax_0_l : forall b, LeanLevelMax 0 b = b.
let b. exact binunion_idl b.
Qed.

Theorem LeanLevelMax_0_r : forall a, LeanLevelMax a 0 = a.
let a. exact binunion_idr a.
Qed.

Theorem LeanLevelIMax_0 : forall a, LeanLevelIMax a 0 = 0.
let a. prove (if 0 = 0 then 0 else a :\/: 0) = 0.
apply If_i_1. reflexivity.
Qed.

Theorem LeanLevelIMax_S : forall a b, LeanLevelIMax a (ordsucc b) = LeanLevelMax a (ordsucc b).
let a b. prove (if ordsucc b = 0 then 0 else a :\/: ordsucc b) = a :\/: ordsucc b.
apply If_i_0. exact neq_ordsucc_0 b.
Qed.

Theorem LeanLevel_union_left : forall a b, b c= a -> a :\/: b = a.
let a b. assume H: b c= a.
rewrite binunion_com a b.
claim L: (b c= a) = (b :\/: a = a).
{ exact Subq_binunion_eq b a. }
rewrite <- L. exact H.
Qed.

Theorem LeanLevel_union_right : forall a b, a c= b -> a :\/: b = b.
let a b. assume H: a c= b.
claim L: (a c= b) = (a :\/: b = b).
{ exact Subq_binunion_eq a b. }
rewrite <- L. exact H.
Qed.

Theorem LeanLevel_ordsucc_Subq : forall a, nat_p a -> forall b, b :e ordsucc a -> ordsucc b c= ordsucc a.
let a. assume Ha: nat_p a. let b. assume Hb: b :e ordsucc a.
exact ordinal_ordsucc_In_Subq (ordsucc a) (ordinal_ordsucc a (nat_p_ordinal a Ha)) b Hb.
Qed.

Theorem LeanLevelMax_S_S : forall a, nat_p a -> forall b, nat_p b ->
  LeanLevelMax (ordsucc a) (ordsucc b) = ordsucc (LeanLevelMax a b).
let a. assume Ha: nat_p a. let b. assume Hb: nat_p b.
prove ordsucc a :\/: ordsucc b = ordsucc (a :\/: b).
apply ordinal_In_Or_Subq a b (nat_p_ordinal a Ha) (nat_p_ordinal b Hb).
- assume Hab: a :e b.
  claim Lab: a :\/: b = b.
  { exact LeanLevel_union_right a b (nat_trans b Hb a Hab). }
  rewrite Lab.
  exact LeanLevel_union_right (ordsucc a) (ordsucc b)
    (LeanLevel_ordsucc_Subq b Hb a (ordsuccI1 b a Hab)).
- assume Hba: b c= a.
  claim Lab: a :\/: b = a.
  { exact LeanLevel_union_left a b Hba. }
  rewrite Lab.
  claim Lb: b :e ordsucc a.
  { apply ordinal_trichotomy_or b a (nat_p_ordinal b Hb) (nat_p_ordinal a Ha).
    - assume H1: b :e a \/ b = a. apply H1.
      + assume H2: b :e a. exact ordsuccI1 a b H2.
      + assume H2: b = a. rewrite H2. exact ordsuccI2 a.
    - assume H1: a :e b. apply In_irref a. exact Hba a H1.
  }
  exact LeanLevel_union_left (ordsucc a) (ordsucc b) (LeanLevel_ordsucc_Subq a Ha b Lb).
Qed.
