From Stdlib Require Import Arith Bool List.
Fixpoint plusR n m := match m with O => n | S k => S (plusR n k) end.
Definition cong (A B : Type) (x y : A) (f:A->B) (p:x=y) := f_equal f p.
Definition J (A : Type) (x:A) (P:forall y:A,x=y->Prop) (b:P x eq_refl) (y:A) (p:x=y) : P y p.
Proof. destruct p; exact b. Defined.
Definition exCases (A:Type)(P:A->Prop)(M:(ex P)->Prop)(e:ex P)(f:forall x h,M (@ex_intro A P x h)) : M e :=
 match e as v return M v with ex_intro _ x h => f x h end.
Definition orCases (P Q:Prop)(M:(P \/ Q)->Prop)(o:P \/ Q)(l:forall p, M (@or_introl P Q p))(r:forall q,M (@or_intror P Q q)) : M o :=
 match o as v return M v with or_introl x => l x | or_intror x => r x end.
Definition boolCases (P:bool->Prop)(b:bool)(n:P false)(y:P true) : P b := match b as c return P c with true=>y|false=>n end.
Inductive VecT (A:Type) : nat -> Type := vnil : VecT A 0 | vcons : forall n, A -> VecT A n -> VecT A (S n).
Definition boolCasesT (P:bool->Type)(b:bool)(n:P false)(y:P true) : P b := match b as c return P c with true=>y|false=>n end.
Definition boolRecT (P:bool->Type)(n:P false)(y:P true)(b:bool) := boolCasesT P b n y.
Definition castR (P Q:Prop)(e:P=Q)(q:Q):P := match e in _ = T return T->P with eq_refl=>fun p=>p end q.
Definition addSucc (n m:nat) : plusR n (S m)=S(plusR n m) := eq_refl.
Definition addZero (n:nat) : plusR n 0=n := eq_refl.
Lemma zeroAdd (n:nat) : plusR 0 n=n. Proof. induction n; simpl; congruence. Qed.
Definition andCases (P Q:Prop)(M:(P /\ Q)->Prop)(e:P /\ Q)(f:forall p q, M (@conj P Q p q)) : M e :=
 match e as z return M z with conj p q => f p q end.
Definition dkIntro (P Q:Prop)(f:P->Q) := f.
Definition dkElim (P Q:Prop)(f:P->Q)(x:P) := f x.
Definition natCasesT (M:nat->Type)(n:nat)(z:M 0)(s:forall k,M (S k)):M n :=
 match n as k return M k with O=>z | S k=>s k end.
Fixpoint belowN (M:nat->Type)(n:nat) : Type :=
 match n with O=>unit | S k=>(M k * belowN M k)%type end.
Fixpoint histN (M:nat->Type)(f:forall n,belowN M n->M n)(k:nat):belowN M k :=
 match k as j return belowN M j with O=>tt | S n=>let past:=histN M f n in (f n past,past) end.
Definition brecN (M:nat->Type)(n:nat)(f:forall n, belowN M n->M n) := f n (histN M f n).
Definition listCasesT (A:Type)(M:list A->Type)(l:list A)(z:M nil)(s:forall x xs,M (x::xs)) : M l :=
 match l as v return M v with nil=>z|cons x xs=> s x xs end.
Fixpoint belowL (A:Type)(M:list A->Type)(l:list A):Type := match l with nil=>unit|cons _ xs=>(M xs * belowL A M xs)%type end.
Fixpoint histL (A:Type)(M:list A->Type)(f:forall l,belowL A M l->M l)(xs:list A):belowL A M xs :=
 match xs as l return belowL A M l with nil=>tt|cons _ t=>let past:=histL A M f t in (f t past,past) end.
Definition brecL (A:Type)(M:list A->Type)(xs:list A)(f:forall l,belowL A M l->M l) := f xs (histL A M f xs).
Fixpoint timesR n m := match m with O=>O | S k=>plusR (timesR n k) n end.
Definition castForward (P Q:Prop)(e:P=Q)(x:P):Q := match e in _ = T return T with eq_refl=>x end.
Lemma mulOne (n:nat) : timesR n 1 = n. Proof. apply zeroAdd. Qed.
Definition ifBit (A:Type)(b:bool)(yes no:A) := if b then yes else no.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Numbers.DecimalString.
Definition decimalN (n:nat) := NilZero.string_of_uint (Nat.to_uint n).
Lemma plusR_add a b : plusR a b = Nat.add a b.
Proof. induction b; simpl; [rewrite Nat.add_0_r| rewrite IHb, Nat.add_succ_r]; reflexivity. Qed.
Lemma addCommR a b : plusR a b = plusR b a.
Proof. rewrite !plusR_add; apply Nat.add_comm. Qed.
Polymorphic Definition bindO (A B:Type)(m:option A)(f:A->option B) := match m with Some a=>f a | None=>None end.
Polymorphic Definition optCases (A:Type)(M:option A->Prop)(m:option A)(n:M None)(s:forall a,M(Some a)) : M m :=
 match m as x return M x with None=>n|Some a=>s a end.
From Stdlib Require Import Logic.Classical_Prop Logic.PropExtensionality Logic.FunctionalExtensionality.
Definition subtypeProofEq (A:Type)(P:A->Prop)(x:A)(p q:P x) : @exist A P x p = @exist A P x q :=
  f_equal (fun h => @exist A P x h) (proof_irrelevance _ p q).
Definition contraD (P:Prop)(d:{P}+{~P})(f:(~P)->False) : P :=
 match d with left p=>p | right n=>False_ind _ (f n) end.
Definition useTruth (P:Prop)(e:P=True) : P := castR P True e I.
Definition eqSelfTrue (A:Type)(a:A) : (a=a)=True := propositional_extensionality _ _ (conj (fun _=>I) (fun _=>eq_refl)).
Definition nonemptyVector (A:Type)(n:nat)(P:VecT A (S n)->Type)(v:VecT A (S n))
  (branch:forall a t, P (@vcons A n a t)) : P v :=
  match v as t in VecT _ k return
    (match k as j return VecT A j -> Type with
     | O => fun _ => unit
     | S i => fun s => forall Q:VecT A (S i)->Type, (forall a xs, Q (@vcons A i a xs)) -> Q s
     end t) with
  | @vnil _ => tt
  | @vcons _ k a xs => fun Q f => f a xs
  end P branch.
Definition vectorMatch (A:Type)(P:forall n, VecT A n -> Type)(n:nat)(v:VecT A n)
  (z:unit->P O (@vnil A))(s:forall k a xs,P (S k) (@vcons A k a xs)) : P n v :=
  match v as t in VecT _ j return P j t with @vnil _=>z tt | @vcons _ k a xs=>s k a xs end.
Fixpoint vecBelow (A:Type)(P:forall n, VecT A n -> Type)(n:nat)(v:VecT A n) : Type :=
  match v with @vnil _ => unit | @vcons _ k a xs => (P k xs * vecBelow A P k xs)%type end.
Fixpoint vecHist (A:Type)(P:forall n, VecT A n -> Type)(f:forall k (xs:VecT A k), vecBelow A P k xs -> P k xs)
  (n:nat)(v:VecT A n) : vecBelow A P n v :=
  match v as t in VecT _ j return vecBelow A P j t with
  | @vnil _=>tt | @vcons _ k a xs=>let h:=vecHist A P f k xs in (f k xs h,h) end.
Definition vecBrec (A:Type)(P:forall n,VecT A n -> Type)(n:nat)(v:VecT A n)
  (f:forall k (xs:VecT A k), vecBelow A P k xs -> P k xs) := f n v (vecHist A P f n v).
Polymorphic Definition appendAssoc (A:Type)(x y z:list A) : (x ++ y) ++ z = x ++ (y ++ z) := eq_sym (app_assoc x y z).
Polymorphic Definition applyCong (A B:Type)(f g:A->B)(p:f=g)(x:A) : f x = g x :=
  f_equal (fun h => h x) p.
Polymorphic Definition congrBoth (A B:Type)(f g:A->B)(x y:A)(p:f=g)(q:x=y) : f x = g y :=
  eq_trans (applyCong A B f g p x) (f_equal g q).
Lemma succAdd (n m:nat) : plusR (S n) m = S (plusR n m).
Proof. induction m; simpl; congruence. Qed.
Lemma addCancelProp (m k n:nat) : (plusR n m = plusR n k) = (m=k).
Proof. apply propositional_extensionality; rewrite !plusR_add; apply Nat.add_cancel_l. Qed.
Definition casesOr (P Q R:Prop)(h:P \/ Q)(f:P->R)(g:Q->R) : R := or_ind f g h.
Lemma strictCases (a b:nat) (h:a<>b) : a<b \/ b<a.
Proof. destruct (Nat.lt_trichotomy a b) as [l | [e | r]]; tauto. Qed.
