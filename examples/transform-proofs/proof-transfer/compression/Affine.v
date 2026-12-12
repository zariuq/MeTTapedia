From Stdlib Require Import Lia.
Inductive AExpr := literal (n:nat) | coordinate (i:nat) | sumE (l r:AExpr).
Definition index0 (i:nat)(v:list nat) := nth i v O.
Fixpoint interpretE v e := match e with literal n=>n | coordinate i=>index0 i v | sumE l r=>plusR (interpretE v l) (interpretE v r) end.
Fixpoint offset e := match e with literal n=>n | coordinate _=>O | sumE l r=>plusR (offset l) (offset r) end.
Fixpoint basis i := match i with O=>1::nil | S j=>0::basis j end.
Fixpoint addWeights (xs ys:list nat) := match xs,ys with nil,r=>r | l,nil=>l | x::l,y::r=>plusR x y :: addWeights l r end.
Fixpoint weights e := match e with literal _=>nil | coordinate i=>basis i | sumE l r=>addWeights (weights l) (weights r) end.
Fixpoint dot (xs vs:list nat) := match xs,vs with x::l,v::r => x*v+dot l r | _,_ => 0 end.
Lemma dot_empty xs : dot xs nil=0. Proof. destruct xs; reflexivity. Qed.
Lemma dot_add xs : forall ys vs, dot (addWeights xs ys) vs = dot xs vs + dot ys vs.
Proof. induction xs; intros ys vs; destruct ys,vs; simpl; rewrite ?dot_empty, ?IHxs, ?plusR_add; nia. Qed.
Lemma dot_basis i : forall vs, dot (basis i) vs = index0 i vs.
Proof. induction i; destruct vs; simpl; rewrite ?dot_empty, ?IHi; unfold index0; simpl; lia. Qed.
Lemma eval_affine e : forall vs, interpretE vs e = offset e + dot (weights e) vs.
Proof. induction e; intro vs; simpl; rewrite ?dot_basis, ?dot_add, ?IHe1, ?IHe2, ?plusR_add; lia. Qed.
Lemma affineLT vs l r : weights l = weights r -> offset l = offset r ->
 interpretE vs l < interpretE vs r -> False.
Proof. intros Hw Hc; rewrite !eval_affine, Hw, Hc; lia. Qed.
Lemma affineLE vs l r : weights l = weights r -> offset l = S(offset r) ->
 interpretE vs l <= interpretE vs r -> False.
Proof. intros Hw Hc; rewrite !eval_affine, Hw, Hc; lia. Qed.
Definition geOfNotLt (x y:nat) : ~ x<y -> y<=x := proj1 (Nat.nlt_ge x y).
Definition ltOfNotGe (x y:nat) : ~ x<=y -> y<x := proj1 (Nat.nle_gt x y).
Lemma quotientDecrease (x k d:nat) (h:~x<=k) : Nat.div x (S(S d)) < x.
Proof. apply Nat.div_lt; lia. Qed.
