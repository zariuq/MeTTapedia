Definition useTruthIff (P : Prop) (h : P <-> True) : P := proj2 h I.
Definition iffRefl (P : Prop) : P <-> P := iff_refl P.
Definition iffSym (P Q : Prop) (h : P <-> Q) : Q <-> P := iff_sym h.
Definition iffTrans (P Q R : Prop) (h1 : P <-> Q) (h2 : Q <-> R) : P <-> R :=
  iff_trans h1 h2.
Polymorphic Definition eqSelfIff (A : Type) (a : A) : (a = a) <-> True :=
  conj (fun _ => I) (fun _ => eq_refl).
Lemma addCancelIff (m k n : nat) : (plusR n m = plusR n k) <-> (m = k).
Proof. rewrite !plusR_add; apply Nat.add_cancel_l. Qed.
Polymorphic Definition congIff (A : Type) (x y : A) (f : A -> Prop) (e : x = y) :
  f x <-> f y :=
  match e in _ = z return f x <-> f z with eq_refl => iff_refl (f x) end.
Polymorphic Definition applyCongIff (A : Type) (f g : A -> Prop) (p : f = g) (x : A) :
  f x <-> g x :=
  match p in _ = h return f x <-> h x with eq_refl => iff_refl (f x) end.
Polymorphic Definition congrBothIff (A : Type) (f g : A -> Prop) (x y : A)
  (p : f = g) (q : x = y) : f x <-> g y :=
  match p in _ = h return f x <-> h y with
  | eq_refl =>
    match q in _ = z return f x <-> f z with eq_refl => iff_refl (f x) end
  end.
