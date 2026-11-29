(* Two-form de Bruijn binders and Miller pattern matching over Transform frames.
   Conservative definitions and derived HOL proofs only; no axioms added.

   Separates:
   1. Body variables under a binder (ranging over terms in the extended scope
      `shift_ctx a`), conservatively admitting de Bruijn bodies such as `^0`
      as data.
   2. Parameterless 0-ary Miller holes (ranging over outer-scope terms `terms a`
      transported under the binder via `weaken a`), which have no model against
      the bound variable `bvar0 a` while admitting every outer-scope term.
   3. Second-order 1-ary Miller variables applied to `bvar0 a`, which admit
      every extended-scope body and are unique modulo extensional equality. *)

let tc_binder_frame = new_definition
 `tc_binder_frame (objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool)
                  eq (act:H->T->T) identity comp
                  (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
                  (bvar0:A->T) (lam:T->T) (inst:T->T->T) <=>
    tc_frames objects terms hom eq act identity comp /\
    (!a. objects a ==> objects (shift_ctx a)) /\
    (!a. objects a ==> hom a (shift_ctx a) (weaken a)) /\
    (!a b f. hom a b f ==> hom (shift_ctx a) (shift_ctx b) (lift_hom f)) /\
    (!a. objects a ==> terms (shift_ctx a) (bvar0 a)) /\
    (!a t. terms (shift_ctx a) t ==> terms a (lam t)) /\
    (!a f arg. terms a f /\ terms a arg ==> terms a (inst f arg)) /\
    (!a b f. hom a b f ==> act (lift_hom f) (bvar0 a) = bvar0 b) /\
    (!a b f t. hom a b f /\ terms (shift_ctx a) t ==>
       act f (lam t) = lam (act (lift_hom f) t)) /\
    (!a b f u v. hom a b f /\ terms a u /\ terms a v ==>
       act f (inst u v) = inst (act f u) (act f v)) /\
    (!a b f t. hom a b f /\ terms a t ==>
       act (lift_hom f) (act (weaken a) t) = act (weaken b) (act f t)) /\
    (!a u v. terms (shift_ctx a) u /\ terms (shift_ctx a) v /\
             eq (shift_ctx a) u v ==>
       eq a (lam u) (lam v)) /\
    (!a u v. terms (shift_ctx a) u /\ terms (shift_ctx a) v /\
             eq a (lam u) (lam v) ==>
       eq (shift_ctx a) u v) /\
    (!a t. terms a t ==> ~eq (shift_ctx a) (act (weaken a) t) (bvar0 a)) /\
    (!a t. terms (shift_ctx a) t ==>
       eq (shift_ctx a) (inst (act (weaken a) (lam t)) (bvar0 a)) t)`;;

let tc_eq_pair = new_definition
 `tc_eq_pair (x:T) (y:T) u v <=> u = x /\ v = y`;;

let tc_body_var_solvable = new_definition
 `tc_body_var_solvable (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
                       (act:H->T->T) (shift_ctx:A->A) (lam:T->T) (a:A) (target:T) <=>
    ?body b sigma.
      terms (shift_ctx a) body /\
      tc_models hom eq act a b sigma (tc_eq_pair (lam body) (lam target))`;;

let tc_miller0_solvable = new_definition
 `tc_miller0_solvable (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
                      (act:H->T->T) (weaken:A->H) (lam:T->T) (a:A) (target:T) <=>
    ?hole b sigma.
      terms a hole /\
      tc_models hom eq act a b sigma
        (tc_eq_pair (lam (act (weaken a) hole)) (lam target))`;;

let tc_miller1_solvable = new_definition
 `tc_miller1_solvable (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
                      (act:H->T->T) (weaken:A->H) (bvar0:A->T) (lam:T->T)
                      (inst:T->T->T) (a:A) (target:T) <=>
    ?fn b sigma.
      terms a fn /\
      tc_models hom eq act a b sigma
        (tc_eq_pair (lam (inst (act (weaken a) fn) (bvar0 a))) (lam target))`;;

let tc_bf_parts h =
  let xs = CONJUNCTS (REWRITE_RULE[tc_binder_frame; tc_frames] h) in
  Array.of_list xs;;

let TC_BODY_VAR_ADMITS_ALL_BODIES = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A) (target:T).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      terms (shift_ctx a) target
      ==> tc_body_var_solvable terms hom eq act shift_ctx lam a target`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, htarget = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    let t_lam = MATCH_MP p.(15) htarget in
    let obj_a = MATCH_MP p.(0) t_lam in
    let hom_id = MATCH_MP p.(2) obj_a in
    let act_id = MATCH_MP p.(5) t_lam in
    let eq_refl = MATCH_MP p.(7) t_lam in
    REWRITE_TAC[tc_body_var_solvable; tc_models; tc_eq_pair] THEN
    MAP_EVERY EXISTS_TAC [`target:T`; `a:A`; `(identity:A->H) a`] THEN
    REPEAT CONJ_TAC THENL [
      ACCEPT_TAC htarget;
      ACCEPT_TAC hom_id;
      REPEAT GEN_TAC THEN DISCH_THEN (fun heq ->
        let hu, hv = CONJ_PAIR heq in
        REWRITE_TAC[hu; hv; act_id] THEN ACCEPT_TAC eq_refl)
    ]));;

let TC_BODY_VAR_ADMITS_BVAR0 = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      objects a
      ==> tc_body_var_solvable terms hom eq act shift_ctx lam a (bvar0 a)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, hobj = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    let tbv = MATCH_MP p.(14) hobj in
    ACCEPT_TAC (MATCH_MP TC_BODY_VAR_ADMITS_ALL_BODIES (CONJ hbf tbv))));;

let TC_PARAMETERLESS_NO_MODEL = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      objects a
      ==> ~tc_miller0_solvable terms hom eq act weaken lam a (bvar0 a)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, hobj_a = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    REWRITE_TAC[tc_miller0_solvable; tc_models; tc_eq_pair] THEN
    DISCH_THEN (X_CHOOSE_THEN `hole:T` (X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `sigma:H` (fun hm ->
      let hhole, hmod = CONJ_PAIR hm in
      let hhom, hall = CONJ_PAIR hmod in
      let hpair_eq =
        MP (SPECL [`(lam:T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (hole:T))`;
                   `(lam:T->T) ((bvar0:A->T) (a:A))`] hall)
           (CONJ (REFL `(lam:T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (hole:T))`)
                 (REFL `(lam:T->T) ((bvar0:A->T) (a:A))`)) in
      let obj_b = CONJUNCT2 (MATCH_MP p.(1) hhom) in
      let wk_a = MATCH_MP p.(12) hobj_a in
      let wk_b = MATCH_MP p.(12) obj_b in
      let t_wka_hole = MATCH_MP p.(4) (CONJ wk_a hhole) in
      let t_bv_a = MATCH_MP p.(14) hobj_a in
      let t_shole = MATCH_MP p.(4) (CONJ hhom hhole) in
      let t_wkb_shole = MATCH_MP p.(4) (CONJ wk_b t_shole) in
      let t_bv_b = MATCH_MP p.(14) obj_b in
      let eq_l_wk = MATCH_MP p.(20) (CONJ hhom hhole) in
      let eq_l_bv = MATCH_MP p.(17) hhom in
      let eq_lam1 = MATCH_MP p.(18) (CONJ hhom t_wka_hole) in
      let eq_lam2 = MATCH_MP p.(18) (CONJ hhom t_bv_a) in
      let heq_lam_b = REWRITE_RULE[eq_lam1; eq_lam2; eq_l_wk; eq_l_bv] hpair_eq in
      let heq_body = MATCH_MP p.(22) (CONJ t_wkb_shole (CONJ t_bv_b heq_lam_b)) in
      let hneq = MATCH_MP p.(23) t_shole in
      ACCEPT_TAC (EQ_MP (EQF_INTRO hneq) heq_body)))))));;

let TC_PARAMETERLESS_ADMITS_CLOSED = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A) (c:T).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      terms a c
      ==> tc_miller0_solvable terms hom eq act weaken lam a (act (weaken a) c)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, hc = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    let obj_a = MATCH_MP p.(0) hc in
    let hom_id = MATCH_MP p.(2) obj_a in
    let wk_a = MATCH_MP p.(12) obj_a in
    let t_wk_c = MATCH_MP p.(4) (CONJ wk_a hc) in
    let t_lam = MATCH_MP p.(15) t_wk_c in
    let act_id = MATCH_MP p.(5) t_lam in
    let eq_refl = MATCH_MP p.(7) t_lam in
    REWRITE_TAC[tc_miller0_solvable; tc_models; tc_eq_pair] THEN
    MAP_EVERY EXISTS_TAC [`c:T`; `a:A`; `(identity:A->H) a`] THEN
    REPEAT CONJ_TAC THENL [
      ACCEPT_TAC hc;
      ACCEPT_TAC hom_id;
      REPEAT GEN_TAC THEN DISCH_THEN (fun heq ->
        let hu, hv = CONJ_PAIR heq in
        REWRITE_TAC[hu; hv; act_id] THEN ACCEPT_TAC eq_refl)
    ]));;

let TC_SECOND_ORDER_MILLER_ADMITS_ALL = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A) (target:T).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      terms (shift_ctx a) target
      ==> tc_miller1_solvable terms hom eq act weaken bvar0 lam inst a target`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, htarget = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    let t_lam = MATCH_MP p.(15) htarget in
    let obj_a = MATCH_MP p.(0) t_lam in
    let hom_id = MATCH_MP p.(2) obj_a in
    let wk_a = MATCH_MP p.(12) obj_a in
    let t_wk_lam = MATCH_MP p.(4) (CONJ wk_a t_lam) in
    let t_bv = MATCH_MP p.(14) obj_a in
    let t_inst = MATCH_MP p.(16) (CONJ t_wk_lam t_bv) in
    let t_lhs = MATCH_MP p.(15) t_inst in
    let act_lhs = MATCH_MP p.(5) t_lhs in
    let act_rhs = MATCH_MP p.(5) t_lam in
    let eq_beta = MATCH_MP p.(24) htarget in
    let eq_lam = MATCH_MP p.(21) (CONJ t_inst (CONJ htarget eq_beta)) in
    REWRITE_TAC[tc_miller1_solvable; tc_models; tc_eq_pair] THEN
    MAP_EVERY EXISTS_TAC [`(lam:T->T) (target:T)`; `a:A`; `(identity:A->H) a`] THEN
    REPEAT CONJ_TAC THENL [
      ACCEPT_TAC t_lam;
      ACCEPT_TAC hom_id;
      REPEAT GEN_TAC THEN DISCH_THEN (fun heq ->
        let hu, hv = CONJ_PAIR heq in
        REWRITE_TAC[hu; hv; act_lhs; act_rhs] THEN ACCEPT_TAC eq_lam)
    ]));;

let TC_SECOND_ORDER_MILLER_ADMITS_BVAR0 = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      objects a
      ==> tc_miller1_solvable terms hom eq act weaken bvar0 lam inst a (bvar0 a)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, hobj = CONJ_PAIR h in
    let p = tc_bf_parts hbf in
    let tbv = MATCH_MP p.(14) hobj in
    ACCEPT_TAC (MATCH_MP TC_SECOND_ORDER_MILLER_ADMITS_ALL (CONJ hbf tbv))));;

let TC_SECOND_ORDER_UNIQUE_UNDER_ETA = prove
 (`!(objects:A->bool) (terms:A->T->bool) (hom:A->A->H->bool) (eq:A->T->T->bool)
    (act:H->T->T) (identity:A->H) (comp:H->H->H)
    (shift_ctx:A->A) (weaken:A->H) (lift_hom:H->H)
    (bvar0:A->T) (lam:T->T) (inst:T->T->T) (a:A) (b:A) (sigma:H)
    (fn1:T) (fn2:T) (target:T).
      tc_binder_frame objects terms hom eq act identity comp
        shift_ctx weaken lift_hom bvar0 lam inst /\
      (!c u v. terms c u /\ terms c v /\
               eq (shift_ctx c) (inst (act (weaken c) u) (bvar0 c))
                                (inst (act (weaken c) v) (bvar0 c))
               ==> eq c u v) /\
      terms a fn1 /\ terms a fn2 /\ terms (shift_ctx a) target /\
      tc_models hom eq act a b sigma
        (tc_eq_pair (lam (inst (act (weaken a) fn1) (bvar0 a))) (lam target)) /\
      tc_models hom eq act a b sigma
        (tc_eq_pair (lam (inst (act (weaken a) fn2) (bvar0 a))) (lam target))
      ==> eq b (act sigma fn1) (act sigma fn2)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let hbf, h1 = CONJ_PAIR h in
    let heta, h2 = CONJ_PAIR h1 in
    let hfn1, h3 = CONJ_PAIR h2 in
    let hfn2, h4 = CONJ_PAIR h3 in
    let htarget, h5 = CONJ_PAIR h4 in
    let hmod1, hmod2 = CONJ_PAIR h5 in
    let p = tc_bf_parts hbf in
    let hhom, hall1 = CONJ_PAIR (REWRITE_RULE[tc_models; tc_eq_pair] hmod1) in
    let _, hall2 = CONJ_PAIR (REWRITE_RULE[tc_models; tc_eq_pair] hmod2) in
    let heq_m1 =
      MP (SPECL [`(lam:T->T) ((inst:T->T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (fn1:T)) ((bvar0:A->T) (a:A)))`;
                 `(lam:T->T) (target:T)`] hall1)
         (CONJ (REFL `(lam:T->T) ((inst:T->T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (fn1:T)) ((bvar0:A->T) (a:A)))`)
               (REFL `(lam:T->T) (target:T)`)) in
    let heq_m2 =
      MP (SPECL [`(lam:T->T) ((inst:T->T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (fn2:T)) ((bvar0:A->T) (a:A)))`;
                 `(lam:T->T) (target:T)`] hall2)
         (CONJ (REFL `(lam:T->T) ((inst:T->T->T) ((act:H->T->T) ((weaken:A->H) (a:A)) (fn2:T)) ((bvar0:A->T) (a:A)))`)
               (REFL `(lam:T->T) (target:T)`)) in
    let obj_a, obj_b = CONJ_PAIR (MATCH_MP p.(1) hhom) in
    let wk_a = MATCH_MP p.(12) obj_a in
    let wk_b = MATCH_MP p.(12) obj_b in
    let lhom = MATCH_MP p.(13) hhom in
    let t_bv_a = MATCH_MP p.(14) obj_a in
    let t_bv_b = MATCH_MP p.(14) obj_b in
    let t_wk_fn1 = MATCH_MP p.(4) (CONJ wk_a hfn1) in
    let t_wk_fn2 = MATCH_MP p.(4) (CONJ wk_a hfn2) in
    let t_inst1 = MATCH_MP p.(16) (CONJ t_wk_fn1 t_bv_a) in
    let t_inst2 = MATCH_MP p.(16) (CONJ t_wk_fn2 t_bv_a) in
    let t_sfn1 = MATCH_MP p.(4) (CONJ hhom hfn1) in
    let t_sfn2 = MATCH_MP p.(4) (CONJ hhom hfn2) in
    let t_ltgt = MATCH_MP p.(4) (CONJ lhom htarget) in
    let t_wkb_sfn1 = MATCH_MP p.(4) (CONJ wk_b t_sfn1) in
    let t_wkb_sfn2 = MATCH_MP p.(4) (CONJ wk_b t_sfn2) in
    let t_binst1 = MATCH_MP p.(16) (CONJ t_wkb_sfn1 t_bv_b) in
    let t_binst2 = MATCH_MP p.(16) (CONJ t_wkb_sfn2 t_bv_b) in
    let eq_lbv = MATCH_MP p.(17) hhom in
    let eq_lwk1 = MATCH_MP p.(20) (CONJ hhom hfn1) in
    let eq_lwk2 = MATCH_MP p.(20) (CONJ hhom hfn2) in
    let eq_linst1 = MATCH_MP p.(19) (CONJ lhom (CONJ t_wk_fn1 t_bv_a)) in
    let eq_linst2 = MATCH_MP p.(19) (CONJ lhom (CONJ t_wk_fn2 t_bv_a)) in
    let eq_lam1 = MATCH_MP p.(18) (CONJ hhom t_inst1) in
    let eq_lam2 = MATCH_MP p.(18) (CONJ hhom t_inst2) in
    let eq_lamt = MATCH_MP p.(18) (CONJ hhom htarget) in
    let heq_lam_b1 = REWRITE_RULE[eq_lam1; eq_lamt; eq_linst1; eq_lwk1; eq_lbv] heq_m1 in
    let heq_lam_b2 = REWRITE_RULE[eq_lam2; eq_lamt; eq_linst2; eq_lwk2; eq_lbv] heq_m2 in
    let heq_b1 = MATCH_MP p.(22) (CONJ t_binst1 (CONJ t_ltgt heq_lam_b1)) in
    let heq_b2 = MATCH_MP p.(22) (CONJ t_binst2 (CONJ t_ltgt heq_lam_b2)) in
    let heq_b2_sym = MATCH_MP p.(8) (CONJ t_binst2 (CONJ t_ltgt heq_b2)) in
    let heq_12 = MATCH_MP p.(9) (CONJ t_binst1 (CONJ t_ltgt (CONJ t_binst2 (CONJ heq_b1 heq_b2_sym)))) in
    ACCEPT_TAC (MATCH_MP heta (CONJ t_sfn1 (CONJ t_sfn2 heq_12)))));;

(* Concrete non-vacuous de Bruijn model over any shiftable scope index (z, s),
   e.g. natural numbers (0, SUC). Uses only pure higher-order logic (bool, ->). *)
let tc_shift_index = new_definition
 `tc_shift_index (z:N) (s:N->N) <=>
    (!n. ~(s n = z)) /\
    (!m n. s m = s n ==> m = n) /\
    (!n. n = z \/ ?k. n = s k)`;;

let tc_db_pred = new_definition
 `tc_db_pred (s:N->N) (n:N) : N = @k. s k = n`;;

let tc_db_eq = new_definition
 `tc_db_eq (a:bool) (u:(N->bool)->(N->bool)->bool) v <=> u = v`;;

let tc_db_act = new_definition
 `tc_db_act (f:(N->bool)->(N->bool)) (t:(N->bool)->(N->bool)->bool) env p =
    t (f env) p`;;

let tc_db_id = new_definition
 `tc_db_id (a:bool) (env:N->bool) = env`;;

let tc_db_comp = new_definition
 `tc_db_comp (g:(N->bool)->(N->bool)) (f:(N->bool)->(N->bool)) env = f (g env)`;;

let tc_db_weaken = new_definition
 `tc_db_weaken (s:N->N) (a:bool) (env:N->bool) i = env (s i)`;;

let tc_db_lift = new_definition
 `tc_db_lift (z:N) (s:N->N) (f:(N->bool)->(N->bool)) (env:N->bool) i =
    if i = z then env z else f (\j. env (s j)) (tc_db_pred s i)`;;

let tc_db_bvar0 = new_definition
 `tc_db_bvar0 (z:N) (a:bool) (env:N->bool) (p:N->bool) = env z`;;

let tc_db_lam = new_definition
 `tc_db_lam (z:N) (s:N->N) (t:(N->bool)->(N->bool)->bool) (env:N->bool) (p:N->bool) =
    t (\i. if i = z then p z else env (tc_db_pred s i)) (\k. p (s k))`;;

let tc_db_inst = new_definition
 `tc_db_inst (z:N) (s:N->N) (f:(N->bool)->(N->bool)->bool)
             (arg:(N->bool)->(N->bool)->bool) (env:N->bool) (p:N->bool) =
    f env (\k. if k = z then arg env (\j. F) else p (tc_db_pred s k))`;;

let tc_db_const = new_definition
 `tc_db_const (c:bool) (env:N->bool) (p:N->bool) = c`;;

let TC_DB_BINDER_FRAME = prove
 (`!(z:N) (s:N->N).
     tc_shift_index z s
     ==> tc_binder_frame (\a:bool. T) (\a:bool t:(N->bool)->(N->bool)->bool. T)
           (\a:bool b:bool f:(N->bool)->(N->bool). T)
           tc_db_eq tc_db_act tc_db_id tc_db_comp
           (\a:bool. a) (tc_db_weaken s) (tc_db_lift z s)
           (tc_db_bvar0 z) (tc_db_lam z s) (tc_db_inst z s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tc_shift_index] THEN
  DISCH_THEN (fun hs ->
    let hneq, hinj, hsurj =
      CONJUNCT1 hs, CONJUNCT1 (CONJUNCT2 hs), CONJUNCT2 (CONJUNCT2 hs) in
    SUBGOAL_THEN `!k:N. tc_db_pred (s:N->N) (s k) = k` (fun hpred_s ->
      SUBGOAL_THEN `!n:N. ~(n = z) ==> (s:N->N) (tc_db_pred s n) = n` (fun hs_pred ->
        REWRITE_TAC[tc_binder_frame; tc_frames; tc_db_eq] THEN
        REPEAT CONJ_TAC THENL [
          REWRITE_TAC[tc_db_act; tc_db_id; FUN_EQ_THM];
          REWRITE_TAC[tc_db_act; tc_db_comp; FUN_EQ_THM];
          REPEAT GEN_TAC THEN DISCH_THEN (ACCEPT_TAC o SYM);
          REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REPEAT GEN_TAC THEN DISCH_THEN (fun h -> REWRITE_TAC[h]);
          REWRITE_TAC[tc_db_act; tc_db_lift; tc_db_bvar0; FUN_EQ_THM];
          REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          MAP_EVERY X_GEN_TAC [`env:N->bool`; `p:N->bool`] THEN
          REWRITE_TAC[tc_db_act; tc_db_lam] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          X_GEN_TAC `i:N` THEN REWRITE_TAC[tc_db_lift] THEN
          COND_CASES_TAC THEN REWRITE_TAC[] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          X_GEN_TAC `j:N` THEN REWRITE_TAC[hneq; hpred_s];
          REWRITE_TAC[tc_db_act; tc_db_inst; FUN_EQ_THM];
          REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          MAP_EVERY X_GEN_TAC [`env:N->bool`; `p:N->bool`] THEN
          REWRITE_TAC[tc_db_act; tc_db_weaken; tc_db_lift] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          X_GEN_TAC `i:N` THEN REWRITE_TAC[tc_db_weaken; tc_db_lift; hneq; hpred_s] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; tc_db_weaken];
          REPEAT GEN_TAC THEN DISCH_THEN (fun h -> REWRITE_TAC[h]);
          REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          MAP_EVERY X_GEN_TAC [`env:N->bool`; `p:N->bool`] THEN
          FIRST_X_ASSUM (MP_TAC o
            C AP_THM `(\k:N. if k = z then (env:N->bool) z else (p:N->bool) (tc_db_pred s k))` o
            C AP_THM `(\j:N. (env:N->bool) (s j))`) THEN
          REWRITE_TAC[tc_db_lam] THEN
          SUBGOAL_THEN
            `(\i:N. if i = z then (env:N->bool) z else env ((s:N->N) (tc_db_pred s i))) = env`
            (fun th -> REWRITE_TAC[th]) THENL
          [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:N` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[hs_pred]; ALL_TAC] THEN
          SUBGOAL_THEN
            `(\k:N. if (s:N->N) k = z then (env:N->bool) z else (p:N->bool) (tc_db_pred s (s k))) = p`
            (fun th -> REWRITE_TAC[th]) THEN
          REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:N` THEN REWRITE_TAC[hneq; hpred_s];
          REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          DISCH_THEN (fun th ->
            MP_TAC (SPECL [`\i:N. F`; `\k:N. F`] th) THEN
            MP_TAC (SPECL [`\i:N. i = (z:N)`; `\k:N. F`] th)) THEN
          SUBGOAL_THEN `tc_db_weaken (s:N->N) a (\i:N. i = z) = tc_db_weaken s a (\i:N. F)`
            (fun th -> REWRITE_TAC[tc_db_act; tc_db_bvar0; th] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]) THEN
          REWRITE_TAC[FUN_EQ_THM; tc_db_weaken; hneq];
          REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
          MAP_EVERY X_GEN_TAC [`env:N->bool`; `p:N->bool`] THEN
          REWRITE_TAC[tc_db_inst; tc_db_act; tc_db_weaken; tc_db_lam; tc_db_bvar0] THEN
          SUBGOAL_THEN
            `(\i:N. if i = z then (env:N->bool) z else env ((s:N->N) (tc_db_pred s i))) = env`
            (fun th -> REWRITE_TAC[th]) THENL
          [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:N` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[hs_pred]; ALL_TAC] THEN
          SUBGOAL_THEN
            `(\k:N. if (s:N->N) k = z then (env:N->bool) z else (p:N->bool) (tc_db_pred s (s k))) = p`
            (fun th -> REWRITE_TAC[th]) THEN
          REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:N` THEN REWRITE_TAC[hneq; hpred_s]
        ]) THEN
      X_GEN_TAC `n:N` THEN DISCH_TAC THEN
      DISJ_CASES_THEN2
        (fun h -> CONTR_TAC (MP (NOT_ELIM (ASSUME `~(n:N = z)`)) h))
        (X_CHOOSE_THEN `k:N` SUBST1_TAC)
        (SPEC `n:N` hsurj) THEN
      REWRITE_TAC[hpred_s]) THEN
    X_GEN_TAC `k:N` THEN REWRITE_TAC[tc_db_pred] THEN
    MATCH_MP_TAC hinj THEN
    ACCEPT_TAC (SELECT_RULE (EXISTS (`?x:N. (s:N->N) x = s k`, `k:N`) (REFL `(s:N->N) k`)))));;

let TC_DB_TWO_FORM_BINDER_CONTROLS = prove
 (`!(z:N) (s:N->N).
     tc_shift_index z s
     ==> tc_body_var_solvable (\a:bool t. T) (\a b f. T) tc_db_eq tc_db_act
           (\a:bool. a) (tc_db_lam z s) F (tc_db_bvar0 z F) /\
         ~tc_miller0_solvable (\a:bool t. T) (\a b f. T) tc_db_eq tc_db_act
           (tc_db_weaken s) (tc_db_lam z s) F (tc_db_bvar0 z F) /\
         tc_miller0_solvable (\a:bool t. T) (\a b f. T) tc_db_eq tc_db_act
           (tc_db_weaken s) (tc_db_lam z s) F
           (tc_db_act (tc_db_weaken s F) (tc_db_const T)) /\
         tc_miller1_solvable (\a:bool t. T) (\a b f. T) tc_db_eq tc_db_act
           (tc_db_weaken s) (tc_db_bvar0 z) (tc_db_lam z s) (tc_db_inst z s)
           F (tc_db_bvar0 z F)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    let bf = MATCH_MP TC_DB_BINDER_FRAME h in
    let obj_f = EQT_ELIM (BETA_CONV `(\a:bool. T) F`) in
    let term_c =
      EQT_ELIM
        ((RATOR_CONV BETA_CONV THENC BETA_CONV)
          `(\a:bool t:(N->bool)->(N->bool)->bool. T) F (tc_db_const T)`) in
    REPEAT CONJ_TAC THENL [
      ACCEPT_TAC (MATCH_MP TC_BODY_VAR_ADMITS_BVAR0 (CONJ bf obj_f));
      ACCEPT_TAC (MATCH_MP TC_PARAMETERLESS_NO_MODEL (CONJ bf obj_f));
      ACCEPT_TAC (MATCH_MP TC_PARAMETERLESS_ADMITS_CLOSED (CONJ bf term_c));
      ACCEPT_TAC (MATCH_MP TC_SECOND_ORDER_MILLER_ADMITS_BVAR0 (CONJ bf obj_f))
    ]));;
