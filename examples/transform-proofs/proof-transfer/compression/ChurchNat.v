Section ChurchInduction.
  Variable A : Type.
  Variable zero : A.
  Variable succ : A -> A.
  Definition natural (n : A) :=
    forall P : A -> Prop, P zero -> (forall m, P m -> P (succ m)) -> P n.

  Definition zero_natural : natural zero := fun P z s => z.
  Definition succ_natural (n : A) (hn : natural n) : natural (succ n) :=
    fun P z s => s n (hn P z s).
  Definition two_natural : natural (succ (succ zero)) :=
    succ_natural _ (succ_natural _ zero_natural).
  Theorem nat_induction (P : A -> Prop) (z : P zero)
      (step : forall n, natural n -> P n -> P (succ n)) :
      forall n, natural n -> P n.
  Proof.
    intros n hn.
    apply (proj2 (hn (fun m => natural m /\ P m) (conj zero_natural z)
      (fun m h => conj (succ_natural m (proj1 h)) (step m (proj1 h) (proj2 h))))).
  Qed.
End ChurchInduction.
