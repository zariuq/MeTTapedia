Definition recExt (A : Type) (M : A -> Type) (m : A -> nat) (f : recStep A M m) : Prop :=
  forall (a : A) (g k : forall y, m y < m a -> M y),
    (forall y p, g y p = k y p) -> f a g = f a k.
Lemma unfoldMeasureExt (A : Type) (M : A -> Type) (m : A -> nat) (f : recStep A M m)
  (ext : recExt A M m f) (x : A) :
  fixMeasure A M m f x = f x (fun y _ => fixMeasure A M m f y).
Proof.
  unfold fixMeasure. exact (@Fix_eq A (ltof A m) (well_founded_ltof A m) M f ext x).
Qed.
Lemma dependentIfCong (A : Type) (P : Prop) (d : {P} + {~ P})
  (t1 t2 : P -> A) (e1 e2 : ~ P -> A)
  (ht : forall p : P, t1 p = t2 p) (he : forall n : ~ P, e1 n = e2 n) :
  dependentIf A P d t1 e1 = dependentIf A P d t2 e2.
Proof.
  destruct d as [p | n]; simpl; [exact (ht p) | exact (he n)].
Qed.
Lemma leftIfIff (A : Type) (P : Prop) (d : {P} + {~ P}) (t : P -> A) (e : ~ P -> A)
  (h : P <-> True) (ext : forall p q : P, t p = t q) :
  dependentIf A P d t e = t (useTruthIff P h).
Proof.
  destruct d as [p | n]; simpl.
  - exact (ext p (useTruthIff P h)).
  - exact (False_rect _ (n (useTruthIff P h))).
Qed.
Definition leReflIff (x : nat) : (x <= x) <-> True :=
  conj (fun _ => I) (fun _ => Nat.le_refl x).
Definition leUnique (m n : nat) (p q : m <= n) : p = q := le_unique m n p q.
Definition congP (P : Prop) (A : Type) (p q : P) (t : P -> A) (e : p = q) :
  t p = t q :=
  f_equal t e.
