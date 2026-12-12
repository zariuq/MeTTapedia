Definition included (G D : context) := forall x A, G x = Some A -> D x = Some A.
Inductive syntax : tm -> Prop :=
| tmVar : forall x, syntax (Var x)
| tmApp : forall f a, syntax f -> syntax a -> syntax (App f a)
| tmAbs : forall x a b, syntax b -> syntax (Abs x a b).
Lemma change_type G t A B : has_type G t A -> A = B -> has_type G t B.
Proof. intros H ->. exact H. Qed.
Lemma change_term G t u A : has_type G t A -> t = u -> has_type G u A.
Proof. intros H <-. exact H. Qed.
Lemma subst_var_hit x v : v = subst x v (Var x).
Proof. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma subst_var_miss x y v : x <> y -> Var y = subst x v (Var y).
Proof. intro H. simpl. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma subst_app x v f a : App (subst x v f) (subst x v a) = subst x v (App f a).
Proof. reflexivity. Qed.
Lemma subst_shadow x v A b : Abs x A b = subst x v (Abs x A b).
Proof. simpl. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma subst_under x y v A b : x <> y ->
  Abs y A (subst x v b) = subst x v (Abs y A b).
Proof. intro H. simpl. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.
Ltac at_key key :=
  unfold included in *;
  repeat match goal with H : forall (k : nat) (a : ty), _ |- _ => specialize (H key) end;
  unfold update, empty in *;
  repeat match goal with
    | H : context[Nat.eqb ?a ?b] |- _ => let E := fresh "E" in destruct (Nat.eqb a b) eqn:E;
        [apply Nat.eqb_eq in E | apply Nat.eqb_neq in E]
    | |- context[Nat.eqb ?a ?b] => let E := fresh "E" in destruct (Nat.eqb a b) eqn:E;
        [apply Nat.eqb_eq in E | apply Nat.eqb_neq in E]
    end;
  try congruence; eauto.
