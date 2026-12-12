Inductive member {A:Type} (x:A) : list A -> Prop :=
| m_here : forall xs, member x (x :: xs)
| m_there : forall y xs, member x xs -> member x (y :: xs).
Lemma to_member {A} (x:A) xs : In x xs -> member x xs.
Proof. induction xs as [|y ys IH]; simpl; intros h. contradiction.
 destruct h as [<-|h]. constructor. apply m_there, IH, h. Qed.
Lemma from_member {A} (x:A) xs : member x xs -> In x xs.
Proof. induction 1; simpl; tauto. Qed.
Inductive wfL {A:Type} : list A -> Prop :=
| WNil : wfL nil | WCons : forall a l, wfL l -> wfL (a::l).
Lemma allL {A} (l:list A) : wfL l. Proof. induction l; constructor; assumption. Qed.
Definition side {A} (x:A) l k := member x l \/ member x k.
Lemma in_left {A} (x:A) l k : member x l -> side x l k. Proof. left; assumption. Qed.
Lemma in_right {A} (x:A) l k : member x k -> side x l k. Proof. right; assumption. Qed.
Lemma cast_member {A} x (a b:list A) : member x a -> a=b -> member x b. Proof. intros h <-; exact h. Qed.
