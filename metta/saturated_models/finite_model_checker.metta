; explicit finite-domain Tarskian model verifier and query engine.
;
; Mirrors Mettapedia.Logic.LP.ClauseModels (`Tables`, `check`, `check_iff`):
;   Checks a concrete finite interpretation:
;     (FiniteModelCert dom ctab ftab rtab)
;   against a first-order CNF problem:
;     (FOLProblem (FOLSig consts funcs rels) clauses)
;
; Verification obligations (zero trust in producer):
;   1. Well-formed signature (duplicate-free constants, functions with arity > 0,
;      relations with arity >= 0) and well-formed clauses over that signature.
;   2. Nonempty, duplicate-free finite domain `dom`.
;   3. Every constant `c` in signature has a unique entry in `ctab` mapped into `dom`.
;   4. Every function `(f ar)` has a unique table in `ftab`, with no duplicate input
;      tuples, covering every tuple in `dom^ar`, each mapped into `dom`.
;   5. Every relation `(r ar)` has a unique table in `rtab`, with no duplicate input
;      tuples, covering every tuple in `dom^ar`, each mapped to `True` or `False`.
;   6. Every clause `C` in `clauses` evaluates to `True` under all assignments
;      `vars(C) -> dom` (including the empty assignment for ground clauses).
;
; Requires trs_model.metta loaded in the same session.

; ============================================================================
; 1. Basic structural helpers
; ============================================================================

(= (fmod:is-bool $b)
   (if (== $b True) True (== $b False)))

(= (fmod:valid-rdecl ($r $ar))
   (if (trs:is-int $ar) (>= $ar 0) False))

(= (fmod:all-valid-rdecls $rs)
   (if (== $rs ()) True
       (let ($h $t) (decons-atom $rs)
         (if (fmod:valid-rdecl $h) (fmod:all-valid-rdecls $t) False))))

(= (fmod:all-valid-fdecls $fs)
   (if (== $fs ()) True
       (let ($h $t) (decons-atom $fs)
         (if (trs:valid-fdecl $h) (fmod:all-valid-fdecls $t) False))))

(= (fmod:folsig-valid (FOLSig $cs $fs $rs))
   (if (trs:nodup $cs)
       (if (trs:nodup (trs:map trs:fst $fs))
           (if (fmod:all-valid-fdecls $fs)
               (if (trs:nodup (trs:map trs:fst $rs))
                   (fmod:all-valid-rdecls $rs)
                   False)
               False)
           False)
       False))

(= (fmod:wf-term (FOLSig $cs $fs $rs) $t)
   (case $t
     (((Var $x) True)
      ((Const $c) (trs:mem $c $cs))
      ((App $f $args)
       (case (trs:assoc $f $fs)
         (((Some $ar)
           (if (== (trs:len $args) $ar)
               (fmod:wf-terms (FOLSig $cs $fs $rs) $args)
               False))
          ($other False))))
      ($other False))))

(= (fmod:wf-terms $sig $ts)
   (if (== $ts ()) True
       (let ($h $t) (decons-atom $ts)
         (if (fmod:wf-term $sig $h)
             (fmod:wf-terms $sig $t)
             False))))

(= (fmod:wf-atom $sig $atom)
   (case $atom
     (((Eq $s $t)
       (if (fmod:wf-term $sig $s) (fmod:wf-term $sig $t) False))
      ((Rel $r $args)
       (let (FOLSig $cs $fs $rs) $sig
         (case (trs:assoc $r $rs)
           (((Some $ar)
             (if (== (trs:len $args) $ar)
                 (fmod:wf-terms $sig $args)
                 False))
            ($other False)))))
      ($other False))))

(= (fmod:wf-lit $sig $lit)
   (case $lit
     (((Pos $a) (fmod:wf-atom $sig $a))
      ((Neg $a) (fmod:wf-atom $sig $a))
      ($other False))))

(= (fmod:wf-clause $sig $cl)
   (if (== $cl ()) True
       (let ($l $rest) (decons-atom $cl)
         (if (fmod:wf-lit $sig $l) (fmod:wf-clause $sig $rest) False))))

(= (fmod:wf-clauses $sig $cls)
   (if (== $cls ()) True
       (let ($c $rest) (decons-atom $cls)
         (if (fmod:wf-clause $sig $c) (fmod:wf-clauses $sig $rest) False))))

; ============================================================================
; 2. Variable extraction & total tuple generation
; ============================================================================

(= (fmod:lit-vars-acc $lit $acc)
   (case $lit
     (((Pos (Eq $s $t)) (trs:vars-acc $t (trs:vars-acc $s $acc)))
      ((Neg (Eq $s $t)) (trs:vars-acc $t (trs:vars-acc $s $acc)))
      ((Pos (Rel $r $args)) (trs:vars-list-acc $args $acc))
      ((Neg (Rel $r $args)) (trs:vars-list-acc $args $acc))
      ($other $acc))))

(= (fmod:clause-vars-acc $cl $acc)
   (if (== $cl ()) $acc
       (let ($l $rest) (decons-atom $cl)
         (fmod:clause-vars-acc $rest (fmod:lit-vars-acc $l $acc)))))

(= (fmod:clause-vars $cl) (fmod:clause-vars-acc $cl ()))

; ============================================================================
; 3. Table totality & determinism checks (no missing tuples, no duplicate keys)
; ============================================================================

(= (fmod:check-ctab $dom $cs $ctab)
   (if (not (trs:nodup (trs:map trs:fst $ctab)))
       False
       (fmod:check-ctab-keys $dom $cs $ctab)))

(= (fmod:check-ctab-keys $dom $cs $ctab)
   (if (== $cs ()) True
       (let ($c $rest) (decons-atom $cs)
         (case (trs:assoc $c $ctab)
           (((Some $v) (if (trs:mem $v $dom) (fmod:check-ctab-keys $dom $rest $ctab) False))
            (None False))))))

(= (fmod:check-ftab-tuples $dom $tuples $rows)
   (if (== $tuples ()) True
       (let ($tup $rest) (decons-atom $tuples)
         (case (trs:assoc $tup $rows)
           (((Some $v) (if (trs:mem $v $dom) (fmod:check-ftab-tuples $dom $rest $rows) False))
            (None False))))))

(= (fmod:check-ftab $dom $fs $ftab)
   (if (not (trs:nodup (trs:map trs:fst $ftab)))
       False
       (fmod:check-ftab-keys $dom $fs $ftab)))

(= (fmod:check-ftab-keys $dom $fs $ftab)
   (if (== $fs ()) True
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (trs:assoc $f $ftab)
           (((Some $rows)
             (if (trs:nodup (trs:map trs:fst $rows))
                 (if (fmod:check-ftab-tuples $dom (trs:tuples $dom $ar) $rows)
                     (fmod:check-ftab-keys $dom $rest $ftab)
                     False)
                 False))
            (None False))))))

(= (fmod:check-rtab-tuples $tuples $rows)
   (if (== $tuples ()) True
       (let ($tup $rest) (decons-atom $tuples)
         (case (trs:assoc $tup $rows)
           (((Some $v) (if (fmod:is-bool $v) (fmod:check-rtab-tuples $rest $rows) False))
            (None False))))))

(= (fmod:check-rtab $dom $rs $rtab)
   (if (not (trs:nodup (trs:map trs:fst $rtab)))
       False
       (fmod:check-rtab-keys $dom $rs $rtab)))

(= (fmod:check-rtab-keys $dom $rs $rtab)
   (if (== $rs ()) True
       (let (($r $ar) $rest) (decons-atom $rs)
         (case (trs:assoc $r $rtab)
           (((Some $rows)
             (if (trs:nodup (trs:map trs:fst $rows))
                 (if (fmod:check-rtab-tuples (trs:tuples $dom $ar) $rows)
                     (fmod:check-rtab-keys $dom $rest $rtab)
                     False)
                 False))
            (None False))))))

; ============================================================================
; 4. Evaluation of terms, literals, and clauses under finite assignments
; ============================================================================

; An enumerated binary table often already has row-major order. Take the
; shortcut only for a matching key. The certificate check above still
; establishes coverage and uniqueness, including for permuted tables.
(= (fmod:lookup $dom $rows $key)
   (case $key
     ((($i $j)
       (if (and (trs:is-int $i) (trs:is-int $j))
           (let $n (size-atom $dom)
             (if (and (and (>= $i 0) (< $i $n)) (and (>= $j 0) (< $j $n)))
                 (let $offset (+ (* $n $i) $j)
                   (if (< $offset (size-atom $rows))
                       (let ($k $v) (index-atom $rows $offset)
                         (if (== $k $key) (Some $v) (trs:assoc $key $rows)))
                       (trs:assoc $key $rows)))
                 (trs:assoc $key $rows)))
           (trs:assoc $key $rows)))
      ($else (trs:assoc $key $rows)))))

(= (fmod:eval-term (FiniteModelCert $dom $ctab $ftab $rtab) $env $t)
   (case $t
     (((Var $x)
       (case (trs:assoc $x $env)
         (((Some $v) (Some $v))
          (None None))))
      ((Const $c) (trs:assoc $c $ctab))
      ((App $f $args)
       (case (fmod:eval-terms (FiniteModelCert $dom $ctab $ftab $rtab) $env $args)
         (((Some $vals)
           (case (trs:assoc $f $ftab)
             (((Some $rows) (fmod:lookup $dom $rows $vals))
              (None None))))
          (None None))))
      ($other None))))

(= (fmod:eval-terms $model $env $ts)
   (if (== $ts ()) (Some ())
       (let ($h $t) (decons-atom $ts)
         (case (fmod:eval-term $model $env $h)
           (((Some $vh)
             (case (fmod:eval-terms $model $env $t)
               (((Some $vt) (Some (cons-atom $vh $vt)))
                (None None))))
            (None None))))))

(= (fmod:eval-atom $model $env $atom)
   (case $atom
     (((Eq $s $t)
       (case (fmod:eval-term $model $env $s)
         (((Some $vs)
           (case (fmod:eval-term $model $env $t)
             (((Some $vt) (Some (== $vs $vt)))
              (None None))))
          (None None))))
      ((Rel $r $args)
       (let (FiniteModelCert $dom $ctab $ftab $rtab) $model
         (case (fmod:eval-terms $model $env $args)
           (((Some $vals)
             (case (trs:assoc $r $rtab)
               (((Some $rows) (trs:assoc $vals $rows))
                (None None))))
            (None None)))))
      ($other None))))

(= (fmod:eval-lit $model $env $lit)
   (case $lit
     (((Pos $a) (fmod:eval-atom $model $env $a))
      ((Neg $a)
       (case (fmod:eval-atom $model $env $a)
         (((Some $b) (Some (not $b)))
          (None None))))
      ($other None))))

(= (fmod:clause-holds-at $model $env $cl)
   (if (== $cl ()) False
       (let ($l $rest) (decons-atom $cl)
         (case (fmod:eval-lit $model $env $l)
           (((Some True) True)
            ((Some False) (fmod:clause-holds-at $model $env $rest))
            (None False))))))

(= (fmod:clause-holds-all-envs $model $dom $vars $env $cl)
   (if (== $vars ())
       (fmod:clause-holds-at $model $env $cl)
       (let ($v $rest) (decons-atom $vars)
         (fmod:clause-holds-for-dom $model $dom $v $rest $env $cl $dom))))

(= (fmod:clause-holds-for-dom $model $dom $v $rest $env $cl $choices)
   (if (== $choices ()) True
       (let ($d $ds) (decons-atom $choices)
         (if (fmod:clause-holds-all-envs $model $dom $rest (cons-atom ($v $d) $env) $cl)
             (fmod:clause-holds-for-dom $model $dom $v $rest $env $cl $ds)
             False))))

(= (fmod:check-clauses $model $dom $cls)
   (if (== $cls ()) Ok
       (let ($cl $rest) (decons-atom $cls)
         (if (fmod:clause-holds-all-envs $model $dom (fmod:clause-vars $cl) () $cl)
             (fmod:check-clauses $model $dom $rest)
             (Err (ClauseFalsified $cl))))))

; ============================================================================
; 5. Main finite model verifier &  ground query API
; ============================================================================

(= (fmod:verify-certificate (FOLProblem $sig $clauses) (FiniteModelCert $dom $ctab $ftab $rtab))
   (let (FOLSig $cs $fs $rs) $sig
     (if (not (fmod:folsig-valid $sig))
         (Rejected InvalidSignature)
         (if (not (fmod:wf-clauses $sig $clauses))
             (Rejected MalformedClauses)
             (if (or (== $dom ()) (not (trs:nodup $dom)))
                 (Rejected InvalidDomain)
                 (if (not (fmod:check-ctab $dom $cs $ctab))
                     (Rejected InvalidConstTable)
                     (if (not (fmod:check-ftab $dom $fs $ftab))
                         (Rejected InvalidFuncTable)
                         (if (not (fmod:check-rtab $dom $rs $rtab))
                             (Rejected InvalidRelTable)
                             (case (fmod:check-clauses (FiniteModelCert $dom $ctab $ftab $rtab) $dom $clauses)
                               ((Ok (AcceptedFiniteModel (Size (trs:len $dom))))
                                ((Err $reason) (Rejected $reason))))))))))))

(= (fmod:query-ground-eq $model $s $t)
   (case (fmod:eval-term $model () $s)
     (((Some $vs)
       (case (fmod:eval-term $model () $t)
         (((Some $vt) (if (== $vs $vt) (GroundEqTrue $vs) (GroundEqFalse $vs $vt)))
          (None (QueryError BadRHS)))))
      (None (QueryError BadLHS)))))

(= (fmod:query-ground-rel $model $r $args)
   (case (fmod:eval-atom $model () (Rel $r $args))
     (((Some True) GroundRelTrue)
      ((Some False) GroundRelFalse)
      (None (QueryError BadRelQuery)))))
