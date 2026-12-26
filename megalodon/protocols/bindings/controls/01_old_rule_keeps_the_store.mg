(** Negative control for Module 1: claims the earlier rule leaves every
    reference naming a kept variable. It leaves a removed variable's reference
    as it was, so this document must not verify. *)

Section BindingRetainOldRuleControl.

Definition OldRef : set -> set -> prop := fun w u => u = w.

Theorem old_rule_names_a_kept_variable :
  forall Kept : set -> prop, forall w u, OldRef w u -> Kept u.
let Kept w u. assume H.
claim Heq : u = w. { exact H. }
rewrite Heq.
exact Heq.
Qed.

End BindingRetainOldRuleControl.
