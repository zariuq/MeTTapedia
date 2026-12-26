(** Negative control for Module 2: claims the earlier rule replaces two
    references to one removed group alike. It gives the value only to the
    variable removed last, so this document must not verify. *)

Section BindingRetainOldRemovedControl.

Definition OldRemoved : (set -> prop) -> (set -> set -> prop) -> set -> set -> set -> prop :=
  fun Last Val g w u => (Last w -> Val g u) /\ (~ Last w -> u = w).

Theorem old_rule_keeps_groups_whole :
  forall Last : set -> prop, forall Val : set -> set -> prop, forall g n m a un um,
  Last n -> ~ Last m -> Val g a -> (forall b, Val g b -> b = a) ->
  OldRemoved Last Val g n un -> OldRemoved Last Val g m um -> un = um.
let Last Val g n m a un um. assume Hln Hnlm Hva Hfun Hon Hom.
apply Hon. assume Hon1 Hon2.
apply Hom. assume Hom1 Hom2.
claim Hun : un = a. { exact Hfun un (Hon1 Hln). }
claim Hum : um = m. { exact Hom2 Hnlm. }
rewrite Hun. rewrite Hum.
exact Hva.
Qed.

End BindingRetainOldRemovedControl.
