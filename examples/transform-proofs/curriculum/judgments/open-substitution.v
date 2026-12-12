(* PV05 uses named substitution. An open replacement can be captured. *)
Example open_replacement_changes_type :
  let F := TArrow TBase TBase in
  let G := update empty 1 F in
  let t := Abs 1 TBase (Var 0) in
  has_type (update G 0 F) t (TArrow TBase F) /\
  has_type G (Var 1) F /\
  ~ has_type G (subst 0 (Var 1) t) (TArrow TBase F).
Proof.
  cbn. split.
  - apply T_Abs. apply T_Var. reflexivity.
  - split.
    + apply T_Var. reflexivity.
    + intro H. inversion H; subst.
      match goal with V : has_type _ (Var _) _ |- _ => inversion V; subst end.
      match goal with E : _ = Some _ |- _ => cbn in E; discriminate end.
Qed.
