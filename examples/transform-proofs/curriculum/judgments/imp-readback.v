Inductive wf : nat -> Prop := WZ : wf 0 | WS : forall n, wf n -> wf (S n).
Lemma formed n : wf n. Proof. induction n; constructor; assumption. Qed.
Definition satisfies (P : assertion) (s : state) := P s.
Definition entails (P Q : assertion) := forall s, P s -> Q s.
Definition pre (Q : assertion) x a (s : state) := Q (update s x (aeval s a)).
Definition says a n (s : state) := aeval s a = n.
Definition use_triple P c Q s r (H : hoare P c Q) (R : ceval c s r) (B : P s) := H s r R B.
Definition use_entails P Q s (H : entails P Q) (B : P s) := H s B.
Definition eqN (x y : nat) := x = y.
Definition lookup (s : state) (x : nat) := s x.
Lemma eqb_zero : Nat.eqb 0 0 = true. Proof. reflexivity. Qed.
Lemma eqb_succ x y : Nat.eqb (S x) (S y) = Nat.eqb x y. Proof. reflexivity. Qed.
Lemma bit_chain (a b c : bool) : a = b -> b = c -> a = c. Proof. congruence. Qed.
Lemma same_slot s x y v : Nat.eqb x y = true -> lookup (update s x v) y = v.
Proof. unfold lookup, update. intro E. rewrite E. reflexivity. Qed.
Lemma open_pre Q x a s : satisfies (pre Q x a) s -> satisfies Q (update s x (aeval s a)).
Proof. trivial. Qed.
Lemma close_pre Q x a s : satisfies Q (update s x (aeval s a)) -> satisfies (pre Q x a) s.
Proof. trivial. Qed.
Lemma open_says a n s : satisfies (says a n) s -> aeval s a = n. Proof. trivial. Qed.
Lemma close_says a n s : aeval s a = n -> satisfies (says a n) s. Proof. trivial. Qed.
Lemma eval_slot s x : aeval s (AVar x) = lookup s x. Proof. reflexivity. Qed.
Lemma nat_chain (a b c : nat) : eqN a b -> eqN b c -> eqN a c. Proof. unfold eqN; congruence. Qed.
