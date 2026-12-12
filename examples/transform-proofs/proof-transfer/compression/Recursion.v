From Stdlib Require Import Arith.Wf_nat.
Definition inverseImage (A B:Type)(R:B->B->Prop)(m:A->B)(x y:A) := R (m x) (m y).
Definition recStep (A:Type)(M:A->Type)(m:A->nat) :=
  forall x, (forall y, m y < m x -> M y) -> M x.
Definition fixMeasure (A:Type)(M:A->Type)(m:A->nat)(f:recStep A M m) (x:A) : M x :=
  @Fix A (ltof A m) (well_founded_ltof A m) M f x.
Lemma unfoldMeasure (A:Type)(M:A->Type)(m:A->nat)(f:recStep A M m)(x:A) :
  fixMeasure A M m f x = f x (fun y _ => fixMeasure A M m f y).
Proof.
  unfold fixMeasure. apply Fix_eq. intros a g k same.
  apply f_equal. apply functional_extensionality_dep. intro y.
  apply functional_extensionality. exact (same y).
Qed.
Definition dependentIf (A:Type)(P:Prop)(d:{P}+{~P})(t:P->A)(e:~P->A):A :=
 match d with left p=>t p | right h=>e h end.
Lemma leftIfEq (A:Type)(P:Prop)(d:{P}+{~P})(t:P->A)(e:~P->A)(h:P=True):
 dependentIf A P d t e = t (useTruth P h).
Proof. destruct d as [p|n]; simpl. apply f_equal, proof_irrelevance. exact (False_rect _ (n (useTruth P h))). Qed.
Definition leReflTrue (x:nat) : (x<=x)=True :=
 propositional_extensionality _ _ (conj (fun _=>I) (fun _=>Nat.le_refl x)).
