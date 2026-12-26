(** ============================================================================
   Binding groups under narrowing - Module 1
   A binding store groups variables known to be equal; a group may have a
   value. When an interpreter frame returns, the store keeps only the frame's
   variables and removes the others. A kept binding's value may refer to a
   removed variable, and that reference stands for the removed variable's
   group: with $n = $b = Z and $a = (plus $n Z), $a's value refers to the
   group of $n and $b.

   The rule: a reference to a removed variable whose group keeps a variable
   becomes a reference to a kept variable of that group. Then
     - every reference after narrowing names a kept variable;
     - it names the same group as before, so it keeps the group's value;
     - the rule applies to every removed variable whose group survives.
   The earlier rule left such a reference as it was. It named a variable no
   longer in the store, so the value lost the group, here the value Z.
   (Module 2 treats a removed variable whose whole group is removed.)

   Target: Bindings::apply_and_retain in HE's hyperon-atom matcher.
   Checked natively by CeTTa's Megalodon kernel against the standard Egal
   preamble. Zero document axioms. Zero admitted. Zero aby.
   ============================================================================ *)

Section BindingRetainGroups.

(** A group keeps a variable of the store. *)
Definition Survives : (set -> set -> prop) -> (set -> prop) -> set -> prop :=
  fun Group Kept g => exists v, Kept v /\ Group v g.

(** The rule: a reference to a kept variable stays, and a reference to a
    removed one becomes a kept variable of its group. *)
Definition NewRef : (set -> set -> prop) -> (set -> prop) -> set -> set -> prop :=
  fun Group Kept w u => (Kept w /\ u = w) \/ (~ Kept w /\ (exists g, Group w g /\ (Kept u /\ Group u g))).

(** The earlier rule: every reference stays as it was. *)
Definition OldRef : set -> set -> prop := fun w u => u = w.

(** A group is a function of its variable. *)
Definition Functional : (set -> set -> prop) -> prop :=
  fun Group => forall v g1 g2, Group v g1 -> Group v g2 -> g1 = g2.

Theorem retain_reference_names_a_kept_variable :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall w u,
  NewRef Group Kept w u -> Kept u.
let Group Kept w u. assume H.
apply H.
- assume H1 : Kept w /\ u = w. apply H1. assume Hw Hu. rewrite Hu. exact Hw.
- assume H2 : ~ Kept w /\ (exists g, Group w g /\ (Kept u /\ Group u g)).
  apply H2. assume Hnw Hex. apply Hex. let g. assume Hg.
  apply Hg. assume Hwg Hu. apply Hu. assume Hku Hug. exact Hku.
Qed.

Theorem retain_reference_keeps_its_group :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall w u g,
  Functional Group -> Group w g -> NewRef Group Kept w u -> Group u g.
let Group Kept w u g. assume Hfun Hwg H.
apply H.
- assume H1 : Kept w /\ u = w. apply H1. assume Hw Hu. rewrite Hu. exact Hwg.
- assume H2 : ~ Kept w /\ (exists g, Group w g /\ (Kept u /\ Group u g)).
  apply H2. assume Hnw Hex. apply Hex. let g2. assume Hg2.
  apply Hg2. assume Hwg2 Hu. apply Hu. assume Hku Hug2.
  claim Heq : g2 = g. { exact Hfun w g2 g Hwg2 Hwg. }
  rewrite <- Heq. exact Hug2.
Qed.

Theorem retain_rule_applies_to_every_surviving_group :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall w g,
  Group w g -> Survives Group Kept g -> exists u, NewRef Group Kept w u.
let Group Kept w g. assume Hwg Hsurv.
apply (xm (Kept w)).
- assume Hw : Kept w.
  witness w.
  prove (Kept w /\ w = w) \/ (~ Kept w /\ (exists g, Group w g /\ (Kept w /\ Group w g))).
  apply orIL. apply andI.
  + exact Hw.
  + reflexivity.
- assume Hnw : ~ Kept w.
  apply Hsurv. let v. assume Hv. apply Hv. assume Hkv Hvg.
  witness v.
  prove (Kept w /\ v = w) \/ (~ Kept w /\ (exists g, Group w g /\ (Kept v /\ Group v g))).
  apply orIR. apply andI.
  + exact Hnw.
  + witness g. apply andI.
    * exact Hwg.
    * apply andI.
      { exact Hkv. }
      { exact Hvg. }
Qed.

(** The earlier rule: a reference to a removed variable whose group survives
    names a variable outside the store. *)
Theorem retain_old_rule_leaves_a_dangling_reference :
  forall Group : set -> set -> prop, forall Kept : set -> prop, forall w g,
  ~ Kept w -> Group w g -> Survives Group Kept g -> exists u, OldRef w u /\ ~ Kept u.
let Group Kept w g. assume Hnw Hwg Hsurv.
witness w. apply andI.
- prove w = w. reflexivity.
- exact Hnw.
Qed.

End BindingRetainGroups.
