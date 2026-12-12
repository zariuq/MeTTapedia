Lemma double_zero_equation : double O = O.
Proof. reflexivity. Qed.

Lemma double_succ_equation (k : nat) : double (S k) = S (S (double k)).
Proof. reflexivity. Qed.
