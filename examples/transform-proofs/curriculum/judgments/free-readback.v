Definition lookup (G : context) x := G x.
Definition contains (G : context) x := exists A, entry G x A.
Definition found G x A (H : entry G x A) : contains G x := ex_intro _ A H.
Definition agrees (G D : context) t := forall x, afi x t -> lookup G x = lookup D x.
Definition use_agrees G D t x (H : agrees G D t) (f : afi x t) := H x f.
Definition no_free x t := afi x t -> False.
Definition use_no_free x t (H : no_free x t) (f : afi x t) := H f.
Lemma change_entry G D x A : entry G x A -> lookup G x = lookup D x -> entry D x A.
Proof. unfold entry, lookup. congruence. Qed.
Lemma option_trans G D E x : lookup G x = lookup D x -> lookup D x = lookup E x -> lookup G x = lookup E x.
Proof. congruence. Qed.
Lemma option_sym G D x : lookup G x = lookup D x -> lookup D x = lookup G x.
Proof. congruence. Qed.
Lemma name_sym (x y : nat) : x <> y -> y <> x.
Proof. congruence. Qed.
