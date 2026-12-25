; verifier and query engine for Non-Unit, Constructor,
; Regular Tree-Automaton (DTA), and AVATAR-Split Saturation Models.
;
; Mirrors Mettapedia/Logic/SaturatedModels/RegularQuotientModel.lean:
;   - Verifies a convergent TRS `R` (via trs_model.metta),
;   - Verifies declared constructors (functions & constants) never occur as LHS roots of `R`,
;   - Verifies a finite-state DTA homomorphism `δ* : TermModel R -> Q` respects every rule of `R`,
;   - Verifies every original input clause (including non-Horn disjunctions and AVATAR-split
;     problems) by one of 5 justifications:
;       ByPosEq         -- positive equality joinable in R
;       ByNegGroundEq   -- ground disequation with distinct R-normal forms
;       ByConsInj       -- f(args1) != f(args2) | arg1_i = arg2_i for verified constructor f
;       ByConsDisj      -- f(...) != g(...) or f(...) != c or c1 != c2 for distinct constructors
;       ByDTA           -- exhaustive check over all finite state assignments Q^{vars(C)}
;
; Requires trs_model.metta loaded in the same session.

; ============================================================================
; 1. Constructor Verification (never appears at root of any LHS in R)
; ============================================================================

(= (rqm:lhs-not-func $f $rules)
   (if (== $rules ()) True
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (case $l
           (((Var $x) False)
            ((App $g $args) (if (== $f $g) False (rqm:lhs-not-func $f $rest)))
            ($other (rqm:lhs-not-func $f $rest)))))))

(= (rqm:lhs-not-const $c $rules)
   (if (== $rules ()) True
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (case $l
           (((Var $x) False)
            ((Const $d) (if (== $c $d) False (rqm:lhs-not-const $c $rest)))
            ($other (rqm:lhs-not-const $c $rest)))))))

(= (rqm:valid-cfuncs $sig $rules $cfuncs)
   (if (== $cfuncs ()) True
       (let ($f $rest) (decons-atom $cfuncs)
         (case (trs:sig-arity $sig $f)
           (((Some $ar) (if (rqm:lhs-not-func $f $rules) (rqm:valid-cfuncs $sig $rules $rest) False))
            (None False))))))

(= (rqm:valid-cconsts $sig $rules $cconsts)
   (if (== $cconsts ()) True
       (let ($c $rest) (decons-atom $cconsts)
         (if (and (trs:sig-has-const $sig $c) (rqm:lhs-not-const $c $rules))
             (rqm:valid-cconsts $sig $rules $rest)
             False))))

; ============================================================================
; 2. Finite-State Deterministic Bottom-Up Tree Automaton (DTA)
;    (DTA states ctable ftable rtable)
;      ctable: ((c q) ...)
;      ftable: ((f (((q1 ... qk) qout) ...)) ...)
;      rtable: ((r (((q1 ... qk) Bool) ...)) ...)
; ============================================================================

(= (rqm:all-in $xs $dom)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (trs:mem $h $dom) (rqm:all-in $t $dom) False))))

(= (rqm:valid-ctable $states $cs $ctab)
   (if (== $cs ()) True
       (let ($c $rest) (decons-atom $cs)
         (case (trs:assoc $c $ctab)
           (((Some $q) (if (trs:mem $q $states) (rqm:valid-ctable $states $rest $ctab) False))
            (None False))))))

(= (rqm:check-ftable-tuples $states $tuples $rows)
   (if (== $tuples ()) True
       (let ($tup $rest) (decons-atom $tuples)
         (case (trs:assoc $tup $rows)
           (((Some $v) (if (trs:mem $v $states) (rqm:check-ftable-tuples $states $rest $rows) False))
            (None False))))))

(= (rqm:is-bool $b) (or (== $b True) (== $b False)))

(= (rqm:check-rtable-tuples $tuples $rows)
   (if (== $tuples ()) True
       (let ($tup $rest) (decons-atom $tuples)
         (case (trs:assoc $tup $rows)
           (((Some $v) (if (rqm:is-bool $v) (rqm:check-rtable-tuples $rest $rows) False))
            (None False))))))

(= (rqm:valid-ftable $states $fs $ftab)
   (if (== $fs ()) True
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (trs:assoc $f $ftab)
           (((Some $rows)
             (if (rqm:check-ftable-tuples $states (trs:tuples $states $ar) $rows)
                 (rqm:valid-ftable $states $rest $ftab)
                 False))
            (None False))))))

(= (rqm:valid-rtable $states $rs $rtab)
   (if (== $rs ()) True
       (let (($r $ar) $rest) (decons-atom $rs)
         (case (trs:assoc $r $rtab)
           (((Some $rows)
             (if (rqm:check-rtable-tuples (trs:tuples $states $ar) $rows)
                 (rqm:valid-rtable $states $rest $rtab)
                 False))
            (None False))))))

(= (rqm:valid-rsig $rs)
   (if (trs:nodup (trs:map trs:fst $rs))
       (rqm:valid-rdecls $rs)
       False))

(= (rqm:valid-rdecls $rs)
   (if (== $rs ()) True
       (let ($h $t) (decons-atom $rs)
         (if (trs:valid-fdecl $h) (rqm:valid-rdecls $t) False))))

(= (rqm:valid-dta (FOLSig $cs $fs $rs) (DTA $states $ctab $ftab $rtab))
   (if (and (not (== $states ())) (trs:nodup $states))
       (if (rqm:valid-ctable $states $cs $ctab)
           (if (rqm:valid-ftable $states $fs $ftab)
               (rqm:valid-rtable $states $rs $rtab)
               False)
           False)
       False))

; Evaluate term to state in Q under variable->state assignment $qenv
(= (rqm:eval-term (DTA $states $ctab $ftab $rtab) $qenv $t)
   (case $t
     (((Var $x) (case (trs:assoc $x $qenv) (((Some $q) $q) (None ErrMissingVar))))
      ((Const $c) (case (trs:assoc $c $ctab) (((Some $q) $q) (None ErrMissingConst))))
      ((App $f $args)
       (let $qargs (rqm:eval-terms (DTA $states $ctab $ftab $rtab) $qenv $args)
         (case (trs:assoc $f $ftab)
           (((Some $rows) (case (trs:assoc $qargs $rows) (((Some $q) $q) (None ErrMissingTuple))))
            (None ErrMissingFunc)))))
      ($other ErrBadTerm))))

(= (rqm:eval-terms $dta $qenv $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (rqm:eval-term $dta $qenv $h) (rqm:eval-terms $dta $qenv $t)))))

(= (rqm:eval-rel (DTA $states $ctab $ftab $rtab) $qenv $r $args)
   (let $qargs (rqm:eval-terms (DTA $states $ctab $ftab $rtab) $qenv $args)
     (case (trs:assoc $r $rtab)
       (((Some $rows) (case (trs:assoc $qargs $rows) (((Some $b) $b) (None False))))
        (None False)))))

; Enumerate all variable->state environments for a finite variable list
(= (rqm:zip-env $vs $qs)
   (if (== $vs ()) ()
       (let* ((($vh $vt) (decons-atom $vs))
              (($qh $qt) (decons-atom $qs)))
         (cons-atom ($vh $qh) (rqm:zip-env $vt $qt)))))

(= (rqm:all-envs $vars $states)
   (rqm:map-zip-env $vars (trs:tuples $states (trs:len $vars))))

(= (rqm:map-zip-env $vars $tups)
   (if (== $tups ()) ()
       (let ($t $rest) (decons-atom $tups)
         (cons-atom (rqm:zip-env $vars $t) (rqm:map-zip-env $vars $rest)))))

; Verify DTA respects every rule in R: ∀ qρ, eval-term(l) == eval-term(r)
(= (rqm:check-rule-envs $dta $l $r $envs)
   (if (== $envs ()) True
       (let ($env $rest) (decons-atom $envs)
         (if (== (rqm:eval-term $dta $env $l) (rqm:eval-term $dta $env $r))
             (rqm:check-rule-envs $dta $l $r $rest)
             False))))

(= (rqm:dta-respects-rules (DTA $states $ctab $ftab $rtab) $rules)
   (if (== $rules ()) True
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (let $vs (trs:vars-acc $r (trs:vars $l))
           (if (rqm:check-rule-envs (DTA $states $ctab $ftab $rtab) $l $r (rqm:all-envs $vs $states))
               (rqm:dta-respects-rules (DTA $states $ctab $ftab $rtab) $rest)
               False)))))

; ============================================================================
; 3. Clause Verification (TRS + Constructors + DTA + AVATAR)
; ============================================================================

(= (rqm:lit-vars $lit $acc)
   (case $lit
     (((Pos (Eq $s $t)) (trs:vars-acc $t (trs:vars-acc $s $acc)))
      ((Neg (Eq $s $t)) (trs:vars-acc $t (trs:vars-acc $s $acc)))
      ((Pos (Rel $r $args)) (trs:vars-list-acc $args $acc))
      ((Neg (Rel $r $args)) (trs:vars-list-acc $args $acc))
      ($other $acc))))

(= (rqm:clause-vars $cl $acc)
   (if (== $cl ()) $acc
       (let ($h $t) (decons-atom $cl)
         (rqm:clause-vars $t (rqm:lit-vars $h $acc)))))

(= (rqm:lit-holds-in-state $dta $env $lit)
   (case $lit
     (((Pos (Rel $r $args)) (rqm:eval-rel $dta $env $r $args))
      ((Neg (Rel $r $args)) (not (rqm:eval-rel $dta $env $r $args)))
      ((Neg (Eq $s $t)) (not (== (rqm:eval-term $dta $env $s) (rqm:eval-term $dta $env $t))))
      ($other False))))

(= (rqm:clause-holds-in-state $dta $env $cl)
   (if (== $cl ()) False
       (let ($h $t) (decons-atom $cl)
         (if (rqm:lit-holds-in-state $dta $env $h)
             True
             (rqm:clause-holds-in-state $dta $env $t)))))

(= (rqm:check-clause-dta-envs $dta $cl $envs)
   (if (== $envs ()) Ok
       (let ($env $rest) (decons-atom $envs)
         (if (rqm:clause-holds-in-state $dta $env $cl)
             (rqm:check-clause-dta-envs $dta $cl $rest)
             (Rejected (DTAClauseFailedAt $env $cl))))))

; Check constructor injectivity: clause contains (Neg (Eq (App f as) (App f bs)))
; and (Pos (Eq a_i b_i)) at some index i where f ∈ cfuncs.
(= (rqm:has-matching-pos-eq $cl $as $bs)
   (if (or (== $as ()) (== $bs ())) False
       (let* ((($ah $at) (decons-atom $as))
              (($bh $bt) (decons-atom $bs)))
         (if (or (trs:mem (Pos (Eq $ah $bh)) $cl) (trs:mem (Pos (Eq $bh $ah)) $cl))
             True
             (rqm:has-matching-pos-eq $cl $at $bt)))))

(= (rqm:check-cons-inj $cfuncs $cl $scan)
   (if (== $scan ()) (Rejected ConsInjNotWitnessed)
       (let ($lit $rest) (decons-atom $scan)
         (case $lit
           (((Neg (Eq (App $f $as) (App $g $bs)))
             (if (and (== $f $g) (and (trs:mem $f $cfuncs) (rqm:has-matching-pos-eq $cl $as $bs)))
                 Ok
                 (rqm:check-cons-inj $cfuncs $cl $rest)))
            ($other (rqm:check-cons-inj $cfuncs $cl $rest)))))))

; Check constructor disjointness: clause contains (Neg (Eq t1 t2)) with distinct constructors
(= (rqm:is-cons-disj-pair $cfuncs $cconsts $s $t)
   (case ($s $t)
     ((((App $f $as) (App $g $bs))
       (and (not (== $f $g)) (and (trs:mem $f $cfuncs) (trs:mem $g $cfuncs))))
      (((App $f $as) (Const $c))
       (and (trs:mem $f $cfuncs) (trs:mem $c $cconsts)))
      (((Const $c) (App $f $as))
       (and (trs:mem $f $cfuncs) (trs:mem $c $cconsts)))
      (((Const $c1) (Const $c2))
       (and (not (== $c1 $c2)) (and (trs:mem $c1 $cconsts) (trs:mem $c2 $cconsts))))
      ($other False))))

(= (rqm:check-cons-disj $cfuncs $cconsts $scan)
   (if (== $scan ()) (Rejected ConsDisjNotWitnessed)
       (let ($lit $rest) (decons-atom $scan)
         (case $lit
           (((Neg (Eq $s $t))
             (if (rqm:is-cons-disj-pair $cfuncs $cconsts $s $t)
                 Ok
                 (rqm:check-cons-disj $cfuncs $cconsts $rest)))
            ($other (rqm:check-cons-disj $cfuncs $cconsts $rest)))))))

(= (rqm:check-pos-eq-in-clause $rules $fuel $scan)
   (if (== $scan ()) (Rejected PosEqNotJoined)
       (let ($lit $rest) (decons-atom $scan)
         (case $lit
           (((Pos (Eq $s $t))
             (case (trs:joinable $rules $fuel $s $t)
               ((JoinOk Ok)
                ($other (rqm:check-pos-eq-in-clause $rules $fuel $rest)))))
            ($other (rqm:check-pos-eq-in-clause $rules $fuel $rest)))))))

(= (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $scan)
   (if (== $scan ()) (Rejected NegGroundEqNotSeparated)
       (let ($lit $rest) (decons-atom $scan)
         (case $lit
           (((Neg (Eq $s $t))
             (if (and (trs:wf-term $tsig False $s) (trs:wf-term $tsig False $t))
                 (case ((trs:norm $rules $fuel $s) (trs:norm $rules $fuel $t))
                   ((((NF $ns) (NF $nt))
                     (if (not (== $ns $nt)) Ok
                         (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $rest)))
                    ($other (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $rest))))
                 (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $rest)))
            ($other (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $rest)))))))

(= (rqm:wf-lit $tsig $rs $lit)
   (case $lit
     (((Pos (Eq $s $t)) (and (trs:wf-term $tsig True $s) (trs:wf-term $tsig True $t)))
      ((Neg (Eq $s $t)) (and (trs:wf-term $tsig True $s) (trs:wf-term $tsig True $t)))
      ((Pos (Rel $r $args))
       (case (trs:assoc $r $rs)
         (((Some $ar) (and (== (trs:len $args) $ar) (trs:wf-terms $tsig True $args)))
          (None False))))
      ((Neg (Rel $r $args))
       (case (trs:assoc $r $rs)
         (((Some $ar) (and (== (trs:len $args) $ar) (trs:wf-terms $tsig True $args)))
          (None False))))
      ($other False))))

(= (rqm:wf-clause $tsig $rs $cl)
   (if (== $cl ()) True
       (let ($h $t) (decons-atom $cl)
         (if (rqm:wf-lit $tsig $rs $h) (rqm:wf-clause $tsig $rs $t) False))))

(= (rqm:check-one-clause $tsig $rs $rules $cfuncs $cconsts $dta $fuel $cl $just)
   (if (not (rqm:wf-clause $tsig $rs $cl))
       (Rejected (MalformedClause $cl))
       (case $just
         ((ByPosEq (rqm:check-pos-eq-in-clause $rules $fuel $cl))
          (ByNegGroundEq (rqm:check-neg-ground-eq-in-clause $tsig $rules $fuel $cl))
          (ByConsInj (rqm:check-cons-inj $cfuncs $cl $cl))
          (ByConsDisj (rqm:check-cons-disj $cfuncs $cconsts $cl))
          (ByDTA
           (let (DTA $states $ctab $ftab $rtab) $dta
             (rqm:check-clause-dta-envs $dta $cl (rqm:all-envs (rqm:clause-vars $cl ()) $states))))
          ($other (Rejected (UnknownJustification $other)))))))

(= (rqm:check-clauses $tsig $rs $rules $cfuncs $cconsts $dta $fuel $clauses $justs $idx)
   (if (== $clauses ())
       (if (== $justs ()) Ok (Rejected ExtraJustifications))
       (if (== $justs ())
           (Rejected (MissingJustificationAt $idx))
           (let* ((($c $crest) (decons-atom $clauses))
                  (($j $jrest) (decons-atom $justs)))
             (case (rqm:check-one-clause $tsig $rs $rules $cfuncs $cconsts $dta $fuel $c $j)
               ((Ok (rqm:check-clauses $tsig $rs $rules $cfuncs $cconsts $dta $fuel $crest $jrest (+ $idx 1)))
                ($fail (Rejected (ClauseFailed $idx $fail)))))))))

; ============================================================================
; 4. Top-level Regular Quotient Model Verifier & Live Queries
; ============================================================================

(= (rqm:verify-certificate $prob $cert)
   (case ($prob $cert)
     ((((FOLProblem (FOLSig $cs $fs $rs) $clauses)
        (RegularQuotientCert $rules $term-cert $cfuncs $cconsts $dta $card-cert $justs $fuel))
       (if (not (if (trs:is-int $fuel) (>= $fuel 0) False))
           (Rejected InvalidFuel)
           (let $tsig (Sig $cs $fs)
             (if (not (and (trs:sig-valid $tsig) (rqm:valid-rsig $rs)))
                 (Rejected InvalidSignature)
                 (if (not (trs:wf-rules $tsig $rules))
                     (Rejected MalformedRules)
                     (if (not (trs:check-termination $tsig $term-cert $rules))
                         (Rejected TerminationFailed)
                         (case (trs:check-confluence $rules $fuel)
                           ((Ok
                             (if (not (and (rqm:valid-cfuncs $tsig $rules $cfuncs)
                                           (rqm:valid-cconsts $tsig $rules $cconsts)))
                                 (Rejected InvalidConstructors)
                                 (if (not (rqm:valid-dta (FOLSig $cs $fs $rs) $dta))
                                     (Rejected InvalidDTA)
                                     (if (not (rqm:dta-respects-rules $dta $rules))
                                         (Rejected DTADoesNotRespectTRS)
                                         (case (rqm:check-clauses $tsig $rs $rules $cfuncs $cconsts $dta $fuel $clauses $justs 0)
                                           ((Ok
                                             (case (trs:check-cardinality $tsig $rules $fuel $card-cert)
                                               (((InvalidFiniteCover $w) (Rejected (InvalidFiniteCover $w)))
                                                ((InvalidPumpingRay $w) (Rejected (InvalidPumpingRay $w)))
                                                ((InvalidCardinalityCert $w) (Rejected (InvalidCardinalityCert $w)))
                                                ($card-ok (AcceptedRegularQuotientModel $card-ok)))))
                                            ($fail $fail)))))))
                            ($fail (Rejected $fail))))))))))
      ($other (Rejected MalformedCertificate)))))

; Live queries inside a certified Regular Quotient Model (term NF + predicate truth)
(= (rqm:query-term $rules $fuel $t) (trs:norm $rules $fuel $t))

(= (rqm:query-atom $rules $dta $fuel (Rel $r $args))
   (let $nf-args (rqm:norm-args $rules $fuel $args)
     (rqm:eval-rel $dta () $r $nf-args)))

(= (rqm:norm-args $rules $fuel $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (case (trs:norm $rules $fuel $h)
           (((NF $nh) (cons-atom $nh (rqm:norm-args $rules $fuel $t)))
            ($other (cons-atom $h (rqm:norm-args $rules $fuel $t))))))))
