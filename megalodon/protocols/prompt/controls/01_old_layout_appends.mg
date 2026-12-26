(** Negative control for Module 1: claims the earlier layout keeps the message
    at position 1 + m when a transcript chunk completes, as if the new chunk
    were appended. The new chunk takes the place of index chunk 0 there, so
    this document must not verify. *)

Section PromptOldLayoutControl.

Infix + 360 right := add_SNo.

Definition Msg : set -> set -> set := setsum.

Definition Layout : set -> set -> set -> set -> set -> (set -> set) -> (set -> set) -> (set -> set) -> (set -> set) -> prop :=
  fun k m n cur h Ix Tr Cur L =>
    L 0 = Msg 0 h
    /\ (forall i :e k, L (1 + i) = Msg 1 (Ix i))
    /\ (forall j :e m, L (1 + k + j) = Msg 2 (Tr j))
    /\ (forall i :e n, i /:e k -> L (1 + m + i) = Msg 1 (Ix i))
    /\ (forall r :e cur, L (1 + m + n + r) = Msg 3 (Cur r)).

Theorem old_layout_keeps_next_message :
  forall m :e omega, forall n cur cur2 h, forall Ix Tr Cur Tr2 Cur2 L L2 : set -> set,
  0 :e n -> Layout 0 m n cur h Ix Tr Cur L -> Layout 0 (m + 1) n cur2 h Ix Tr2 Cur2 L2 ->
  (forall j :e m, Tr2 j = Tr j) -> L2 (1 + m) = L (1 + m).
let m. assume Hm. let n cur cur2 h Ix Tr Cur Tr2 Cur2 L L2. assume Hn0 HL HL2 HTr.
apply HL. assume H4 H5. apply H4. assume H3 H44. apply H3. assume H2 H33.
apply HL2. assume G4 G5. apply G4. assume G3 G44. apply G3. assume G2 G33.
claim Hm1 : m :e ordsucc m. { exact ordsuccI2 m. }
claim Hm1b : m :e m + 1.
{ rewrite add_SNo_com m 1 (omega_SNo m Hm) SNo_1.
  rewrite <- ordinal_ordsucc_SNo_eq m (nat_p_ordinal m (omega_nat_p m Hm)).
  exact Hm1. }
claim Hafter : L2 (1 + 0 + m) = Msg 2 (Tr2 m). { exact G33 m Hm1b. }
claim Hbefore : L (1 + 0 + m) = Msg 2 (Tr m). { exact H33 m Hm1b. }
claim Heq : L2 (1 + 0 + m) = L (1 + 0 + m).
{ rewrite Hafter. rewrite Hbefore. rewrite HTr m Hm1b. reflexivity. }
claim H0m : 1 + 0 + m = 1 + m. { rewrite add_SNo_0L m (omega_SNo m Hm). reflexivity. }
rewrite <- H0m.
exact Heq.
Qed.

End PromptOldLayoutControl.
