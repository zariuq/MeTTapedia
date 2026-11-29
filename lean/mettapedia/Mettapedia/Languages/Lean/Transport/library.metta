; A library of lemmas from the grammar's posterior (after terms.metta and grammar.metta), for Lean
; to state from their occurrences (Lemmas.lean).
;
; Which fragments become lemmas is a decision under the posterior.  A proof fragment F has mean
; customers C over the samples (its uses in the N training theorems) and an expected R uses in a new
; theorem (the posterior mean of the Pitman-Yor predictive times the fragments a theorem brings);
; each use saves the fragment's SIZE less the citation's two nodes, and the lemma costs its size
; and its parameters.  F becomes a lemma when, over the training theorems and the TOTAL - N others
; the library serves, the expected saving exceeds the cost.
;
; A chosen lemma is handed to Lean as its occurrences in the training theorems, each written as a
; closed proof over the binders above it.  Lean generalizes them together, so each parameter's
; type and each universe come from Lean's own terms, and the kernel judges the lemma; every theorem
; is then rewritten in Lean to cite the lemmas and judged again.
; A lemma's name is its fragment's content: lemma_ and the first hexadecimal digits of its key.
;
;   (LibCandidate KEY TERM SIZE MEAN-CUSTOMERS MEAN-USES-PER-THEOREM)   from a sampler run
;   (LibPosterior D N)                                        the proof kind's d, training size
;   !(lib:choose TOTAL)             the lemmas worth having for TOTAL theorems: (LibLemma NAME TERM)
;   !(lib:occurrences THEOREMS)     their occurrences in THEOREMS: (LibOccAt NAME THEOREM BINDERS NODE)
;   !(lib:print-occurrences)        each lemma with its occurrences, as Lemmas.lean reads them
;   !(lib:print-split TRAIN HELD)   which theorems train and which are held out: (Split CLASS c)

;;; names by content

(= (lib:prefix $px_cs $px_k $px_acc) (if (== $px_k 0) $px_acc (lib:prefix (cdr-atom $px_cs) (- $px_k 1) (atom_concat $px_acc (car-atom $px_cs)))))
(= (lib:name-of $nm_key) (lib:prefix (atom_chars $nm_key) 10 lemma_))

;;; the decision

; The saving of one citation of a fragment, exactly: its own nodes, less the citation's two, a
; level argument per universe, an argument per variable it refers to outside itself, and for each
; hole the abstraction over each of its binders above it (one node and the binder's type; a type
; that is itself a hole counts one).  The holes' contents stand in the proof and in the citation
; alike.
(= (lib:overhead $ov_t $ov_st $ov_d $ov_acc)
   (if (term:expr? $ov_t)
       (let $ov_h (car-atom $ov_t)
         (if (== $ov_h hole)
             (if (== (term:h1 $ov_t) level) (+ $ov_acc 1) (+ $ov_acc (lib:stack-cost $ov_st 0)))
         (if (if (== (get-metatype $ov_h) Symbol) (term:binder? $ov_h) False)
             (let $ov_a1 (lib:overhead (term:h2 $ov_t) $ov_st $ov_d $ov_acc)
               (lib:overhead (term:h3 $ov_t) (cons-atom (lib:type-size (term:h2 $ov_t)) $ov_st) (+ $ov_d 1) $ov_a1))
             (lib:overhead-list $ov_t $ov_st $ov_d $ov_acc))))
       $ov_acc))
(= (lib:overhead-list $ol_xs $ol_st $ol_d $ol_acc)
   (if (== $ol_xs ()) $ol_acc (lib:overhead-list (cdr-atom $ol_xs) $ol_st $ol_d (lib:overhead (car-atom $ol_xs) $ol_st $ol_d $ol_acc))))
(= (lib:type-size $ts_t) (if (if (term:expr? $ts_t) (== (car-atom $ts_t) hole) False) 1 (term:size $ts_t)))
(= (lib:stack-cost $sc_st $sc_acc) (if (== $sc_st ()) $sc_acc (lib:stack-cost (cdr-atom $sc_st) (+ $sc_acc (+ 1 (car-atom $sc_st))))))
(= (lib:saving $sv_term $sv_size)
   (let* (((pr $sv_body (ws $sv_hs $sv_fs $sv_ls $sv_n)) (lib:nm $sv_term () (ws () () () 1))))
     (- (- (- $sv_size 2) (* 2 (term:length $sv_ls))) (+ (term:length $sv_fs) (lib:overhead $sv_term () 0 0)))))
; the lemma's own size: its value as it is written, a function of its parameters, each a binder and
; its type
(= (lib:cost $cs_term)
   (let* (((pr $cs_body (ws $cs_hs $cs_fs $cs_ls $cs_n)) (lib:nm $cs_term () (ws () () () 1))))
     (+ (term:size $cs_body) (lib:params-size (term:concat $cs_hs (lib:frees-in-order $cs_fs ())) 0))))
; the utility, as a number: (training uses + (TOTAL - N) expected uses per theorem) SAVING - COST
(= (lib:utility $ut_h $ut_d $ut_n $ut_term $ut_size $ut_c $ut_r)
   (let* (($ut_uses (+ $ut_c (* (- $ut_h $ut_n) $ut_r)))
          ($ut_save (lib:saving $ut_term $ut_size)))
     (if (> $ut_save 0) (- (* $ut_uses $ut_save) (lib:cost $ut_term)) -1)))
; a lemma, filed also under the rule of its root (LibLemmaAt RK NAME TERM): it can fit only at a
; node whose own rule is the same (holes stand for expressions, binder names are _ on both sides)
(= (lib:add-lemma $al_n $al_t)
   (let* (($al_rk (tsg:root-rk $al_t proof)) ($al_a (add-atom &self (LibLemma $al_n $al_t))))
     (add-atom &self (LibLemmaAt $al_rk $al_n $al_t))))
(= (lib:choose $ch_h)
   (let* (($ch_sentinel (add-atom &self (LibLemmaAt none none none)))
          (($ch_d $ch_n) (car-atom (collapse (match &self (LibPosterior $ch_d0 $ch_n0) ($ch_d0 $ch_n0)))))
          ($ch_cs (collapse (match &self (LibCandidate $ch_k $ch_t $ch_s $ch_c $ch_u) ($ch_k $ch_t $ch_s $ch_c $ch_u))))
          ($ch_x (lib:choose-each $ch_cs $ch_h $ch_d $ch_n))
          ($ch_m (term:length (collapse (match &self (LibLemma $ch_nm $ch_tt) $ch_nm)))))
     (println! (lib-chosen (lemmas $ch_m) (of (term:length $ch_cs))))))
(= (lib:choose-each $ce_cs $ce_h $ce_d $ce_n)
   (if (== $ce_cs ()) done
       (let* ((($ce_k $ce_t $ce_s $ce_c $ce_u) (car-atom $ce_cs))
              ($ce_v (lib:utility $ce_h $ce_d $ce_n $ce_t $ce_s $ce_c $ce_u))
              ($ce_name (lib:name-of $ce_k))
              ($ce_a (if (> $ce_v 0) (lib:add-lemma $ce_name $ce_t) done)))
         (lib:choose-each (cdr-atom $ce_cs) $ce_h $ce_d $ce_n))))

;;; matching a fragment at a proof node (de Bruijn), D the fragment's binders above, STACK their
;;; binders in the proof (innermost first): (ma HOLES FREES LEVELS), each list in reverse, or Fail

(= (lib:kind-ok? $ko_k $ko_t) (if (term:expr? $ko_t) (== (tsg:kind-of $ko_t) $ko_k) False))
(= (lib:mt $mt_p $mt_t $mt_d $mt_st $mt_acc)
   (if (== $mt_acc Fail) Fail
   (if (term:expr? $mt_p)
       (let $mt_h (car-atom $mt_p)
         (if (== $mt_h hole)
             (lib:mt-hole (term:h1 $mt_p) $mt_t $mt_st $mt_acc)
         (if (== $mt_h dbv) (lib:mt-dbv (term:h1 $mt_p) $mt_t $mt_d $mt_acc)
         (if (== $mt_h dbh) (lib:mt-dbh $mt_p $mt_t $mt_d $mt_st $mt_acc)
         (if (== $mt_h lvl) (lib:mt-lvl (term:h1 $mt_p) $mt_t $mt_acc)
         (if (if (term:expr? $mt_t) (== (term:length $mt_p) (term:length $mt_t)) False)
             (if (if (== (get-metatype $mt_h) Symbol) (term:binder? $mt_h) False)
                 (if (== $mt_h (car-atom $mt_t))
                     (let $mt_a1 (lib:mt (term:h2 $mt_p) (term:h2 $mt_t) $mt_d $mt_st $mt_acc)
                       (lib:mt (term:h3 $mt_p) (term:h3 $mt_t) (+ $mt_d 1)
                               (cons-atom (bd $mt_h (term:h1 $mt_t) (term:h2 $mt_t)) $mt_st) $mt_a1))
                     Fail)
                 (lib:mt-list $mt_p $mt_t $mt_d $mt_st $mt_acc))
             Fail))))))
       (if (== $mt_p $mt_t) $mt_acc Fail))))
(= (lib:mt-list $ml_ps $ml_ts $ml_d $ml_st $ml_acc)
   (if (== $ml_acc Fail) Fail
   (if (== $ml_ps ()) $ml_acc
       (lib:mt-list (cdr-atom $ml_ps) (cdr-atom $ml_ts) $ml_d $ml_st
                    (lib:mt (car-atom $ml_ps) (car-atom $ml_ts) $ml_d $ml_st $ml_acc)))))
(= (lib:mt-hole $mh_k $mh_t $mh_st $mh_acc)
   (let (ma $mh_hs $mh_fs $mh_ls) $mh_acc
     (if (== $mh_k level)
         (if (if (term:expr? $mh_t) (== (car-atom $mh_t) lvl) False) (ma $mh_hs $mh_fs (cons-atom (value (term:h1 $mh_t)) $mh_ls)) Fail)
         (if (lib:kind-ok? $mh_k $mh_t) (ma (cons-atom (hv $mh_k $mh_t $mh_st none) $mh_hs) $mh_fs $mh_ls) Fail))))
(= (lib:mt-lvl $mv_x $mv_t $mv_acc)
   (if (== (lvl $mv_x) $mv_t)
       (if (== (get-metatype $mv_x) Symbol)
           (let (ma $mv_hs $mv_fs $mv_ls) $mv_acc
             (if (term:member-of (name $mv_x) $mv_ls) $mv_acc (ma $mv_hs $mv_fs (cons-atom (name $mv_x) $mv_ls))))
           $mv_acc)
       Fail))
; a free reference of the fragment is a parameter: any value that does not reach into the fragment's
; binders, the same at every occurrence
(= (lib:free $fr_idx $fr_v $fr_acc)
   (let (ma $fr_hs $fr_fs $fr_ls) $fr_acc
     (let $fr_old (lib:lookup $fr_fs $fr_idx)
       (if (== $fr_old none) (ma $fr_hs (cons-atom (fv $fr_idx $fr_v) $fr_fs) $fr_ls)
           (if (== $fr_old $fr_v) $fr_acc Fail)))))
(= (lib:lookup $lk_fs $lk_i) (if (== $lk_fs ()) none (let (fv $lk_j $lk_v) (car-atom $lk_fs) (if (== $lk_j $lk_i) $lk_v (lib:lookup (cdr-atom $lk_fs) $lk_i)))))
(= (lib:mt-dbv $md_k $md_t $md_d $md_acc)
   (if (< $md_k $md_d)
       (if (== (dbv $md_k) $md_t) $md_acc Fail)
       (if (term:captures? $md_t $md_d 0) Fail (lib:free (- $md_k $md_d) (term:down $md_t $md_d 0) $md_acc))))
(= (lib:mt-dbh $mb_p $mb_t $mb_d $mb_st $mb_acc)
   (let* (($mb_k (term:h1 $mb_p)) ($mb_as (term:h2 $mb_p)))
     (if (if (term:expr? $mb_t) (== (car-atom $mb_t) dbh) False)
         (let $mb_k2 (term:h1 $mb_t)
           (if (< $mb_k $mb_d)
               (if (== $mb_k $mb_k2) (lib:mt $mb_as (term:h2 $mb_t) $mb_d $mb_st $mb_acc) Fail)
               (if (< $mb_k2 $mb_d) Fail
                   (lib:mt $mb_as (term:h2 $mb_t) $mb_d $mb_st (lib:free (- $mb_k $mb_d) (dbh (- $mb_k2 $mb_d) ()) $mb_acc)))))
         Fail)))

;;; a fragment's lemma in named form, for its cost: (pr TERM (ws HOLES FREES LEVELS NEXT)).  The
;;; binders in scope are (bv NAME TYPE), innermost first; a parameter is (hp NAME TYPE): a hole under
;;; binders is a function of them, so its type is a product over their types; an outside reference
;;; applied to K arguments is a function of K arguments, (fn IDX NAME K) while naming.

(= (lib:nth $nt_xs $nt_k) (if (== $nt_k 0) (car-atom $nt_xs) (lib:nth (cdr-atom $nt_xs) (- $nt_k 1))))
(= (lib:pname $pn_p $pn_i) (parse (format-args "{}_{}" ($pn_p $pn_i))))
(= (lib:vars $vs_env $vs_acc)
   (if (== $vs_env ()) $vs_acc (let (bv $vs_x $vs_t) (car-atom $vs_env) (lib:vars (cdr-atom $vs_env) (cons-atom (var $vs_x) $vs_acc)))))
; the product over the binders in scope, innermost wrapped first, so the outermost comes first
(= (lib:pi-over $po_env $po_t) (if (== $po_env ()) $po_t (let (bv $po_x $po_ty) (car-atom $po_env) (lib:pi-over (cdr-atom $po_env) (pi $po_x $po_ty $po_t)))))
; a function of K arguments of types left to Lean
(= (lib:arrows $ar_k $ar_i) (if (== $ar_k 0) (proof) (pi (lib:pname a $ar_i) (proof) (lib:arrows (- $ar_k 1) (+ $ar_i 1)))))
(= (lib:nm $nm_p $nm_env $nm_st)
   (if (term:expr? $nm_p)
       (let $nm_h (car-atom $nm_p)
         (if (== $nm_h hole)
             (lib:nm-hole (term:h1 $nm_p) $nm_env $nm_st)
         (if (== $nm_h dbv) (lib:nm-dbv (term:h1 $nm_p) $nm_env $nm_st)
         (if (== $nm_h dbh) (lib:nm-dbh (term:h1 $nm_p) (term:h2 $nm_p) $nm_env $nm_st)
         (if (== $nm_h lvl) (lib:nm-lvl $nm_p $nm_st)
         (if (if (== (get-metatype $nm_h) Symbol) (term:binder? $nm_h) False)
             (let* (((ws $nb_hs $nb_fs $nb_ls $nb_n) $nm_st)
                    ($nb_x (lib:pname v $nb_n))
                    ((pr $nb_T $nb_st1) (lib:nm (term:h2 $nm_p) $nm_env (ws $nb_hs $nb_fs $nb_ls (+ $nb_n 1))))
                    ((pr $nb_B $nb_st2) (lib:nm (term:h3 $nm_p) (cons-atom (bv $nb_x $nb_T) $nm_env) $nb_st1)))
               (pr (cons-atom $nm_h (cons-atom $nb_x (cons-atom $nb_T (cons-atom $nb_B ())))) $nb_st2))
             (lib:nm-list $nm_p $nm_env $nm_st)))))))
       (pr $nm_p $nm_st)))
(= (lib:nm-list $nl_xs $nl_env $nl_st)
   (if (== $nl_xs ()) (pr () $nl_st)
       (let* (((pr $nl_a $nl_st1) (lib:nm (car-atom $nl_xs) $nl_env $nl_st))
              ((pr $nl_r $nl_st2) (lib:nm-list (cdr-atom $nl_xs) $nl_env $nl_st1)))
         (pr (cons-atom $nl_a $nl_r) $nl_st2))))
(= (lib:nm-hole $nh_k $nh_env $nh_st)
   (let (ws $nh_hs $nh_fs $nh_ls $nh_n) $nh_st
     (if (== $nh_k level)
         (let $nh_u (lib:pname u $nh_n) (pr (lvl $nh_u) (ws $nh_hs $nh_fs (cons-atom $nh_u $nh_ls) (+ $nh_n 1))))
         (let* (($nh_m (lib:pname m $nh_n)) ($nh_args (lib:vars $nh_env ()))
                ($nh_ty (lib:pi-over $nh_env (proof)))
                ($nh_st2 (ws (cons-atom (hp $nh_m $nh_ty) $nh_hs) $nh_fs $nh_ls (+ $nh_n 1))))
           (if (== $nh_k proof)
               (pr (phyp $nh_m $nh_args) $nh_st2)
               (if (== $nh_args ()) (pr (var $nh_m) $nh_st2) (pr (apv (var $nh_m) $nh_args) $nh_st2)))))))
(= (lib:lookup-name $ln_fs $ln_i) (if (== $ln_fs ()) none (let (fn $ln_j $ln_v $ln_k) (car-atom $ln_fs) (if (== $ln_j $ln_i) $ln_v (lib:lookup-name (cdr-atom $ln_fs) $ln_i)))))
(= (lib:free-name $fn_idx $fn_k $fn_st)
   (let (ws $fn_hs $fn_fs $fn_ls $fn_n) $fn_st
     (let $fn_old (lib:lookup-name $fn_fs $fn_idx)
       (if (== $fn_old none)
           (let $fn_f (lib:pname f $fn_n) (pr $fn_f (ws $fn_hs (cons-atom (fn $fn_idx $fn_f $fn_k) $fn_fs) $fn_ls (+ $fn_n 1))))
           (pr $fn_old $fn_st)))))
(= (lib:nm-dbv $nv_k $nv_env $nv_st)
   (let $nv_d (term:length $nv_env)
     (if (< $nv_k $nv_d) (let (bv $nv_x $nv_t) (lib:nth $nv_env $nv_k) (pr (var $nv_x) $nv_st))
         (let (pr $nv_f $nv_st2) (lib:free-name (- $nv_k $nv_d) 0 $nv_st) (pr (var $nv_f) $nv_st2)))))
(= (lib:nm-dbh $nd_k $nd_as $nd_env $nd_st)
   (let* (($nd_d (term:length $nd_env))
          ((pr $nd_head $nd_st1) (if (< $nd_k $nd_d) (let (bv $nd_x $nd_t) (lib:nth $nd_env $nd_k) (pr $nd_x $nd_st))
                                     (lib:free-name (- $nd_k $nd_d) (term:length $nd_as) $nd_st)))
          ((pr $nd_args $nd_st2) (lib:nm-list $nd_as $nd_env $nd_st1)))
     (pr (phyp $nd_head $nd_args) $nd_st2)))
(= (lib:nm-lvl $nn_p $nn_st)
   (let $nn_x (term:h1 $nn_p)
     (if (== (get-metatype $nn_x) Symbol)
         (let (ws $nn_hs $nn_fs $nn_ls $nn_n) $nn_st
           (if (term:member-of $nn_x $nn_ls) (pr $nn_p $nn_st) (pr $nn_p (ws $nn_hs $nn_fs (cons-atom $nn_x $nn_ls) $nn_n))))
         (pr $nn_p $nn_st))))
(= (lib:frees-in-order $fo_fs $fo_acc)
   (if (== $fo_fs ()) $fo_acc
       (let (fn $fo_i $fo_f $fo_k) (car-atom $fo_fs) (lib:frees-in-order (cdr-atom $fo_fs) (cons-atom (hp $fo_f (lib:arrows $fo_k 1)) $fo_acc)))))
(= (lib:params-size $pz_ps $pz_acc) (if (== $pz_ps ()) $pz_acc (let (hp $pz_n $pz_t) (car-atom $pz_ps) (lib:params-size (cdr-atom $pz_ps) (+ $pz_acc (+ 1 (term:size $pz_t)))))))

;;; lemmas stated from their occurrences in Lean (Lemmas.lean): each node of a theorem's proof that a
;;; chosen lemma's fragment matches, with the binders above it in the proof, innermost first
;;;   (LibOccAt NAME THEOREM BINDERS NODE), each binder (bv NAME TYPE)
(= (lib:occurrences $oc_cs)
   (let $oc_s (add-atom &self (LibOccAt none none () none)) (lib:occurrences-of $oc_cs)))
(= (lib:occurrences-of $oo_cs)
   (if (== $oo_cs ()) done
       (let* (($oo_c (car-atom $oo_cs))
              ($oo_ps (collapse (match &self (TransportProof $oo_c $oo_x) $oo_x)))
              ($oo_r (if (== $oo_ps ()) done (lib:occ-node $oo_c (car-atom $oo_ps) ()))))
         (lib:occurrences-of (cdr-atom $oo_cs)))))
(= (lib:occ-node $on_c $on_t $on_env)
   (if (term:expr? $on_t)
       (let $on_m (if (== (get-metatype (car-atom $on_t)) Symbol)
                      (if (== (tsg:kind-of $on_t) proof) (lib:occ-try $on_c $on_t $on_env) done)
                      done)
         (lib:occ-children $on_c $on_t $on_env))
       done))
; the binders a proof or a term opens: a proof's abstraction, a term's abstraction and product; a cut
; is read for its body, as the readback writes it
(= (lib:occ-children $ok_c $ok_t $ok_env)
   (case $ok_t
     (((plam $ok_x $ok_T $ok_p)
       (let $ok_a (lib:occ-node $ok_c $ok_T $ok_env) (lib:occ-node $ok_c $ok_p (cons-atom (bv $ok_x $ok_T) $ok_env))))
      ((lam $ok_y $ok_U $ok_b)
       (let $ok_a2 (lib:occ-node $ok_c $ok_U $ok_env) (lib:occ-node $ok_c $ok_b (cons-atom (bv $ok_y $ok_U) $ok_env))))
      ((pi $ok_z $ok_A $ok_B)
       (let $ok_a3 (lib:occ-node $ok_c $ok_A $ok_env) (lib:occ-node $ok_c $ok_B (cons-atom (bv $ok_z $ok_A) $ok_env))))
      ((phave $ok_f $ok_h $ok_q) (lib:occ-node $ok_c $ok_q $ok_env))
      ($ok_other (lib:occ-list $ok_c $ok_t $ok_env)))))
(= (lib:occ-list $ol_c $ol_xs $ol_env)
   (if (== $ol_xs ()) done
       (let $ol_a (lib:occ-node $ol_c (car-atom $ol_xs) $ol_env) (lib:occ-list $ol_c (cdr-atom $ol_xs) $ol_env))))
(= (lib:occ-try $ot_c $ot_t $ot_env)
   (let* (($ot_rk (tsg:root-rk $ot_t proof))
          ($ot_ls (collapse (match &self (LibLemmaAt $ot_rk $ot_n $ot_p) (pr $ot_n $ot_p)))))
     (lib:occ-each $ot_ls $ot_c $ot_t $ot_env)))
(= (lib:occ-each $oe_ls $oe_c $oe_t $oe_env)
   (if (== $oe_ls ()) done
       (let* (((pr $oe_n $oe_p) (car-atom $oe_ls))
              ($oe_m (lib:mt $oe_p $oe_t 0 () (ma () () ())))
              ($oe_a (if (== $oe_m Fail) done (add-atom &self (LibOccAt $oe_n $oe_c $oe_env $oe_t)))))
         (lib:occ-each (cdr-atom $oe_ls) $oe_c $oe_t $oe_env))))
; each chosen lemma with its occurrences (in a fixed order), as Lemmas.lean reads them:
;   back_lemma_of «NAME» := [(«THEOREM» [LEVELS] K := fun (the K binders above) => NODE), ..]
(= (lib:print-occurrences)
   (lib:print-occurrences-of (msort (collapse (match &self (LibLemma $pn_n $pn_t) $pn_n)))))
(= (lib:print-occurrences-of $po_ns)
   (if (== $po_ns ()) done
       (let* (($po_n (car-atom $po_ns))
              ($po_os (msort (collapse (match &self (LibOccAt $po_n $po_c $po_e $po_t) ($po_c $po_e $po_t)))))
              ($po_x (if (== $po_os ()) done
                         (println! (format-args "back_lemma_of «{}» := [{}]"
                                                ((back:name $po_n) (back:join (lib:occ-texts $po_os) ", ")))))))
         (lib:print-occurrences-of (cdr-atom $po_ns)))))
(= (lib:occ-texts $ox_os)
   (if (== $ox_os ()) ()
       (let* ((($ox_c $ox_e $ox_t) (car-atom $ox_os))
              ($ox_ls (collapse (match &self (TransportLevels $ox_c $ox_l) $ox_l)))
              ($ox_levels (if (== $ox_ls ()) () (car-atom $ox_ls)))
              ($ox_text (format-args "(«{}» [{}] {} := {})"
                                     ((back:name $ox_c) (back:join (back:levels $ox_levels) ", ") (term:length $ox_e)
                                      (back:proof (lib:wrap-binders $ox_e $ox_t)))))
              ($ox_rest (lib:occ-texts (cdr-atom $ox_os))))
         (cons-atom $ox_text $ox_rest))))
; a node under its binders, innermost first, as one closed proof
(= (lib:wrap-binders $wb_e $wb_t)
   (if (== $wb_e ()) $wb_t
       (let (bv $wb_x $wb_T) (car-atom $wb_e) (lib:wrap-binders (cdr-atom $wb_e) (plam $wb_x $wb_T $wb_t)))))
; the split, for the sizes by class: (Split training c) and (Split held-out c)
(= (lib:print-split $ps_train $ps_held)
   (let $ps_a (lib:print-class training $ps_train) (lib:print-class held-out $ps_held)))
(= (lib:print-class $pc_k $pc_cs)
   (if (== $pc_cs ()) done
       (let $pc_x (println! (Split $pc_k (car-atom $pc_cs))) (lib:print-class $pc_k (cdr-atom $pc_cs)))))
