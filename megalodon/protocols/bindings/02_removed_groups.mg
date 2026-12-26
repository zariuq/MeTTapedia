(** ============================================================================
   Binding groups under narrowing - Module 2: removed groups
   A frame may remove every variable of a group. A kept value's reference to
   any of them still stands for the group: for its value when it has one,
   and otherwise for one variable which every such reference shares, so that
   references to two equal variables stay equal.

   The rule decides by the group alone. A reference to a removed variable of
   group g becomes
     - g's kept representative, when g keeps a variable (Module 1);
     - g's value, when all of g is removed and g has a value;
     - g's chosen name, when all of g is removed and g has none.
   Then two references to variables of one group are replaced alike, in
   whatever order the variables are removed.
   The earlier rule decided per variable, in the order of removal: only the
   last variable removed from a group carried the group's value, and every
   other one kept its own name. Two references to one valued group then
   differ: one becomes the value, the other names a removed variable.

   Target: Bindings::apply_and_retain in HE's hyperon-atom matcher.
   Checked natively by CeTTa's Megalodon kernel against the standard Egal
   preamble. Zero document axioms. Zero admitted. Zero aby.
   ============================================================================ *)

Section BindingRetainRemovedGroups.

(** A group keeps a variable of the store. *)
Definition Survives : (set -> set -> prop) -> (set -> prop) -> set -> prop :=
  fun Group Kept g => exists v, Kept v /\ Group v g.

(** The replacement of a reference to group g: its kept representative, its
    value, or its chosen name. *)
Definition ReplaceIn : (set -> set -> prop) -> (set -> prop) -> (set -> set -> prop) ->
    (set -> set) -> (set -> set) -> set -> set -> prop :=
  fun Group Kept Val Rep Name g u =>
    (Survives Group Kept g /\ u = Rep g)
    \/ ((~ Survives Group Kept g /\ Val g u)
        \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ u = Name g)).

(** A reference to a variable is replaced as its group is. *)
Definition Replace : (set -> set -> prop) -> (set -> prop) -> (set -> set -> prop) ->
    (set -> set) -> (set -> set) -> set -> set -> prop :=
  fun Group Kept Val Rep Name w u =>
    exists g, Group w g /\ ReplaceIn Group Kept Val Rep Name g u.

(** The earlier rule, given which variable of the group was removed last. *)
Definition OldRemoved : (set -> prop) -> (set -> set -> prop) -> set -> set -> set -> prop :=
  fun Last Val g w u => (Last w -> Val g u) /\ (~ Last w -> u = w).

Theorem retain_group_replacement_is_unique :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall Val : set -> set -> prop,
  forall Rep Name : set -> set, forall g u v,
  (forall a b, Val g a -> Val g b -> a = b) ->
  ReplaceIn Group Kept Val Rep Name g u -> ReplaceIn Group Kept Val Rep Name g v -> u = v.
let Group Kept Val Rep Name g u v. assume Hfun H1 H2.
apply H1.
- assume H1s : Survives Group Kept g /\ u = Rep g.
  apply H1s. assume Hs Hu.
  apply H2.
  + assume H2s : Survives Group Kept g /\ v = Rep g.
    apply H2s. assume Hs2 Hv. rewrite Hu. rewrite Hv. reflexivity.
  + assume H2r : (~ Survives Group Kept g /\ Val g v)
                 \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g).
    apply FalseE. apply H2r.
    * assume H2v : ~ Survives Group Kept g /\ Val g v.
      apply H2v. assume Hns Hvv. exact Hns Hs.
    * assume H2n : (~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g.
      apply H2n. assume H2n1 Hv. apply H2n1. assume Hns Hnone. exact Hns Hs.
- assume H1r : (~ Survives Group Kept g /\ Val g u)
               \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ u = Name g).
  apply H1r.
  + assume H1v : ~ Survives Group Kept g /\ Val g u.
    apply H1v. assume Hns Hvu.
    apply H2.
    * assume H2s : Survives Group Kept g /\ v = Rep g.
      apply FalseE. apply H2s. assume Hs Hv. exact Hns Hs.
    * assume H2r : (~ Survives Group Kept g /\ Val g v)
                   \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g).
      apply H2r.
      { assume H2v : ~ Survives Group Kept g /\ Val g v.
        apply H2v. assume Hns2 Hvv. exact Hfun u v Hvu Hvv. }
      { assume H2n : (~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g.
        apply H2n. assume H2n1 Hv. apply H2n1. assume Hns2 Hnone.
        apply FalseE. exact Hnone u Hvu. }
  + assume H1n : (~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ u = Name g.
    apply H1n. assume H1n1 Hu. apply H1n1. assume Hns Hnone.
    apply H2.
    * assume H2s : Survives Group Kept g /\ v = Rep g.
      apply FalseE. apply H2s. assume Hs Hv. exact Hns Hs.
    * assume H2r : (~ Survives Group Kept g /\ Val g v)
                   \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g).
      apply H2r.
      { assume H2v : ~ Survives Group Kept g /\ Val g v.
        apply H2v. assume Hns2 Hvv. apply FalseE. exact Hnone v Hvv. }
      { assume H2n : (~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ v = Name g.
        apply H2n. assume H2n1 Hv. rewrite Hu. rewrite Hv. reflexivity. }
Qed.

(** Two references to variables of one group are replaced alike, whatever
    the order of removal. *)
Theorem retain_references_to_one_group_agree :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall Val : set -> set -> prop,
  forall Rep Name : set -> set, forall w1 w2 g u1 u2,
  (forall v g1 g2, Group v g1 -> Group v g2 -> g1 = g2) ->
  (forall a b, Val g a -> Val g b -> a = b) ->
  Group w1 g -> Group w2 g ->
  Replace Group Kept Val Rep Name w1 u1 -> Replace Group Kept Val Rep Name w2 u2 -> u1 = u2.
let Group Kept Val Rep Name w1 w2 g u1 u2. assume Hgroup Hfun Hw1 Hw2 H1 H2.
apply H1. let g1. assume H1g. apply H1g. assume Hw1g1 H1r.
apply H2. let g2. assume H2g. apply H2g. assume Hw2g2 H2r.
claim Heq1 : g1 = g. { exact Hgroup w1 g1 g Hw1g1 Hw1. }
claim Heq2 : g2 = g. { exact Hgroup w2 g2 g Hw2g2 Hw2. }
claim H1in : ReplaceIn Group Kept Val Rep Name g u1. { rewrite <- Heq1. exact H1r. }
claim H2in : ReplaceIn Group Kept Val Rep Name g u2. { rewrite <- Heq2. exact H2r. }
exact retain_group_replacement_is_unique Group Kept Val Rep Name g u1 u2 Hfun H1in H2in.
Qed.

(** Every reference to a group has a replacement. *)
Theorem retain_rule_replaces_every_reference :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall Val : set -> set -> prop,
  forall Rep Name : set -> set, forall g, exists u, ReplaceIn Group Kept Val Rep Name g u.
let Group Kept Val Rep Name g.
apply (xm (Survives Group Kept g)).
- assume Hs : Survives Group Kept g.
  witness (Rep g).
  prove (Survives Group Kept g /\ Rep g = Rep g)
        \/ ((~ Survives Group Kept g /\ Val g (Rep g))
            \/ ((~ Survives Group Kept g /\ (forall a, ~ Val g a)) /\ Rep g = Name g)).
  apply orIL. apply andI.
  + exact Hs.
  + reflexivity.
- assume Hns : ~ Survives Group Kept g.
  apply (xm (exists a, Val g a)).
  + assume Hex : exists a, Val g a.
    apply Hex. let a. assume Hva.
    witness a.
    prove (Survives Group Kept g /\ a = Rep g)
          \/ ((~ Survives Group Kept g /\ Val g a)
              \/ ((~ Survives Group Kept g /\ (forall b, ~ Val g b)) /\ a = Name g)).
    apply orIR. apply orIL. apply andI.
    * exact Hns.
    * exact Hva.
  + assume Hnex : ~ (exists a, Val g a).
    witness (Name g).
    prove (Survives Group Kept g /\ Name g = Rep g)
          \/ ((~ Survives Group Kept g /\ Val g (Name g))
              \/ ((~ Survives Group Kept g /\ (forall b, ~ Val g b)) /\ Name g = Name g)).
    apply orIR. apply orIR. apply andI.
    * apply andI.
      { exact Hns. }
      { let b. assume Hvb. apply Hnex. witness b. exact Hvb. }
    * reflexivity.
Qed.

(** A removed group with a value gives every reference that value. *)
Theorem retain_removed_group_gives_its_value :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall Val : set -> set -> prop,
  forall Rep Name : set -> set, forall g a u,
  (forall b c, Val g b -> Val g c -> b = c) -> ~ Survives Group Kept g -> Val g a ->
  ReplaceIn Group Kept Val Rep Name g u -> u = a.
let Group Kept Val Rep Name g a u. assume Hfun Hns Hva H.
claim Hin : ReplaceIn Group Kept Val Rep Name g a.
{ prove (Survives Group Kept g /\ a = Rep g)
        \/ ((~ Survives Group Kept g /\ Val g a)
            \/ ((~ Survives Group Kept g /\ (forall b, ~ Val g b)) /\ a = Name g)).
  apply orIR. apply orIL. apply andI.
  - exact Hns.
  - exact Hva. }
exact retain_group_replacement_is_unique Group Kept Val Rep Name g u a Hfun H Hin.
Qed.

(** The earlier rule splits a removed group with a value: the reference to
    the variable removed last becomes the value, and the reference to
    another variable of the group keeps that variable's name. *)
Theorem retain_old_rule_splits_a_removed_group :
  forall Last : set -> prop, forall Val : set -> set -> prop, forall g n m a un um,
  Last n -> ~ Last m -> Val g a -> (forall b, Val g b -> b = a) -> ~ (a = m) ->
  OldRemoved Last Val g n un -> OldRemoved Last Val g m um -> ~ (un = um).
let Last Val g n m a un um. assume Hln Hnlm Hva Hfun Ham Hon Hom.
assume Heq : un = um.
apply Hon. assume Hon1 Hon2.
apply Hom. assume Hom1 Hom2.
claim Hun : un = a. { exact Hfun un (Hon1 Hln). }
claim Hum : um = m. { exact Hom2 Hnlm. }
apply Ham.
rewrite <- Hun. rewrite <- Hum. exact Heq.
Qed.

End BindingRetainRemovedGroups.
