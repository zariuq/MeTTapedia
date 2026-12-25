; verifier and query engine for ground-ordered & AC
; term-rewriting models (handling unorientable equations such as commutativity,
; AC, commutative idempotent magmas, and semilattices).
;
; Mirrors Mettapedia/Logic/SaturatedModels/OrderedTRSModel.lean.
; Uses computable total ground LPO (`otrs:glpo-gt`) over closed ground terms,
; which is well-founded, total, context-compatible, contains strict subterms,
; and simultaneously orients:
;   - associativity:       m(m(u,v),w) > m(u,m(v,w))
;   - commutativity:       m(u,v) > m(v,u)           <=> u > v
;   - AC left-commutativity: m(u,m(v,w)) > m(v,m(u,w)) <=> u > v
;   - idempotence:         m(u,u) > u

; Requires trs_model.metta loaded in the same session.

; ============================================================================
; 1. Total ground LPO on closed terms
;    Prec list: earlier symbol has strictly GREATER precedence.
; ============================================================================

(= (otrs:glpo-ge $prec $s $t)
   (or (== $s $t) (otrs:glpo-gt $prec $s $t)))

(= (otrs:glpo-any-ge $prec $ss $t)
   (if (== $ss ()) False
       (let ($h $rest) (decons-atom $ss)
         (if (otrs:glpo-ge $prec $h $t) True (otrs:glpo-any-ge $prec $rest $t)))))

(= (otrs:glpo-all-gt $prec $s $ts)
   (if (== $ts ()) True
       (let ($h $rest) (decons-atom $ts)
         (if (otrs:glpo-gt $prec $s $h) (otrs:glpo-all-gt $prec $s $rest) False))))

(= (otrs:glpo-lex-gt $prec $ss $ts)
   (if (== $ss ()) False
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts)))
         (if (== $sh $th)
             (otrs:glpo-lex-gt $prec $st $tt)
             (otrs:glpo-gt $prec $sh $th)))))

(= (otrs:glpo-gt $prec $s $t)
   (if (== $s $t) False
       (case ((trs:term-head-args $s) (trs:term-head-args $t))
         ((((Sym $f $sargs) (Sym $g $targs))
           (if (otrs:glpo-any-ge $prec $sargs $t) True
               (if (trs:prec-gt $prec $f $g)
                   (otrs:glpo-all-gt $prec $s $targs)
                   (if (and (== $f $g) (== (trs:len $sargs) (trs:len $targs)))
                       (and (otrs:glpo-lex-gt $prec $sargs $targs)
                            (otrs:glpo-all-gt $prec $s $targs))
                       False))))
          ($other False)))))

; ============================================================================
; 2. Ground-ordered rewriting (oriented rules + symmetric ordered equations)
;    Equations: (OrdRule l r) [strictly oriented by LPO]
;             | (SymEq l r)   [fires l->r when lσ >_glpo rσ, or r->l when rσ >_glpo lσ]
; ============================================================================

(= (otrs:try-dir $prec $l $r $t)
   (case (trs:match $l $t ())
     (((Ok $env)
       (let $rhs (trs:subst $env $r)
         (if (otrs:glpo-gt $prec $t $rhs) (Stepped $rhs) NoStep)))
      (Fail NoStep))))

(= (otrs:step-root $prec $eqs $t)
   (if (== $eqs ()) NoStep
       (let ($e $rest) (decons-atom $eqs)
         (case $e
           (((OrdRule $l $r)
             (case (otrs:try-dir $prec $l $r $t)
               (((Stepped $u) (Stepped $u))
                (NoStep (otrs:step-root $prec $rest $t)))))
            ((SymEq $l $r)
             (case (otrs:try-dir $prec $l $r $t)
               (((Stepped $u) (Stepped $u))
                (NoStep
                 (case (otrs:try-dir $prec $r $l $t)
                   (((Stepped $u) (Stepped $u))
                    (NoStep (otrs:step-root $prec $rest $t))))))))
            ($other (otrs:step-root $prec $rest $t)))))))

(= (otrs:step-args $prec $eqs $args)
   (if (== $args ()) NoStep
       (let ($h $t) (decons-atom $args)
         (case (otrs:step $prec $eqs $h)
           (((Stepped $h2) (Stepped (cons-atom $h2 $t)))
            (NoStep
             (case (otrs:step-args $prec $eqs $t)
               (((Stepped $t2) (Stepped (cons-atom $h $t2)))
                (NoStep NoStep)))))))))

(= (otrs:step $prec $eqs $t)
   (case (otrs:step-root $prec $eqs $t)
     (((Stepped $u) (Stepped $u))
      (NoStep
       (case $t
         (((App $f $args)
           (case (otrs:step-args $prec $eqs $args)
             (((Stepped $args2) (Stepped (App $f $args2)))
              (NoStep NoStep))))
          ($other NoStep)))))))

(= (otrs:norm $prec $eqs $fuel $t)
   (if (<= $fuel 0)
       (case (otrs:step $prec $eqs $t)
         ((NoStep (NF $t))
          ((Stepped $u) (FuelExhausted $t))))
       (case (otrs:step $prec $eqs $t)
         ((NoStep (NF $t))
          ((Stepped $u) (otrs:norm $prec $eqs (- $fuel 1) $u))))))

(= (otrs:is-normal $prec $eqs $t)
   (== (otrs:step $prec $eqs $t) NoStep))

; Collect all single-step successors of a ground term (for ground-fork confluence auditing)
(= (otrs:all-steps-root $prec $eqs $t)
   (if (== $eqs ()) ()
       (let ($e $rest) (decons-atom $eqs)
         (let $tail (otrs:all-steps-root $prec $rest $t)
           (case $e
             (((OrdRule $l $r)
               (case (otrs:try-dir $prec $l $r $t)
                 (((Stepped $u) (cons-atom $u $tail))
                  (NoStep $tail))))
              ((SymEq $l $r)
               (let $t1 (case (otrs:try-dir $prec $r $l $t)
                          (((Stepped $v) (cons-atom $v $tail))
                           (NoStep $tail)))
                 (case (otrs:try-dir $prec $l $r $t)
                   (((Stepped $u) (cons-atom $u $t1))
                    (NoStep $t1)))))
              ($other $tail)))))))

(= (otrs:all-steps-args $prec $eqs $prefix $args)
   (if (== $args ()) ()
       (let* ((($h $rest) (decons-atom $args))
              ($hsteps (otrs:all-steps $prec $eqs $h))
              ($here (otrs:wrap-arg-steps $prefix $hsteps $rest))
              ($next (otrs:all-steps-args $prec $eqs (trs:append $prefix ($h)) $rest)))
         (trs:append $here $next))))

(= (otrs:wrap-arg-steps $prefix $hsteps $rest)
   (if (== $hsteps ()) ()
       (let ($h2 $tail) (decons-atom $hsteps)
         (cons-atom (trs:append $prefix (cons-atom $h2 $rest))
                    (otrs:wrap-arg-steps $prefix $tail $rest)))))

(= (otrs:wrap-app $f $arglists)
   (if (== $arglists ()) ()
       (let ($al $tail) (decons-atom $arglists)
         (cons-atom (App $f $al) (otrs:wrap-app $f $tail)))))

(= (otrs:all-steps $prec $eqs $t)
   (let $rsteps (otrs:all-steps-root $prec $eqs $t)
     (case $t
       (((App $f $args)
         (trs:append $rsteps (otrs:wrap-app $f (otrs:all-steps-args $prec $eqs () $args))))
        ($other $rsteps)))))

; ============================================================================
; 3. Well-formedness & Certified Ordered-Confluence Schemas
; ============================================================================

(= (otrs:wf-eq $sig $prec $e)
   (case $e
     (((OrdRule $l $r)
       (if (trs:wf-rule $sig (Rule $l $r))
           (trs:lpo-gt $prec $l $r)
           False))
      ((SymEq $l $r)
       (case ($l $r)
         ((((Var $x) $any) False)
          (($any (Var $y)) False)
          ($both
           (if (trs:wf-term $sig True $l)
               (if (trs:wf-term $sig True $r)
                   (if (trs:subset (trs:vars $l) (trs:vars $r))
                       (trs:subset (trs:vars $r) (trs:vars $l))
                       False)
                   False)
               False)))))
      ($other False))))

(= (otrs:wf-eqs $sig $prec $eqs)
   (if (== $eqs ()) True
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:wf-eq $sig $prec $h) (otrs:wf-eqs $sig $prec $t) False))))

; Check canonical alpha-normalized shapes for certified ground-ordered convergence families:
;   CommOnly(m):       { SymEq m(X,Y)=m(Y,X) }
;   CommIdem(m):       { SymEq m(X,Y)=m(Y,X), OrdRule m(X,X)->X }
;   ACComplete(m):     { OrdRule m(m(X,Y),Z)->m(X,m(Y,Z)),
;                        SymEq m(X,Y)=m(Y,X),
;                        SymEq m(X,m(Y,Z))=m(Y,m(X,Z)) }
;                      (+ optional identity m(e,X)->X & m(X,e)->X,
;                       + optional AC-idempotence m(X,X)->X & m(X,m(X,Y))->m(X,Y))

(= (otrs:is-comm-eq $m $e)
   (case $e
     (((SymEq (App $f ((Var $x) (Var $y))) (App $g ((Var $y2) (Var $x2))))
       (and (== $f $m) (and (== $g $m) (and (not (== $x $y)) (and (== $x $x2) (== $y $y2))))))
      ($other False))))

(= (otrs:is-idem-rule $m $e)
   (case $e
     (((OrdRule (App $f ((Var $x) (Var $x2))) (Var $x3))
       (and (== $f $m) (and (== $x $x2) (== $x $x3))))
      ($other False))))

(= (otrs:is-idem-right-rule $m $e)
   (case $e
     (((OrdRule (App $f ((Var $x) (App $g ((Var $x2) (Var $y)))))
                (App $h ((Var $x3) (Var $y2))))
       (and (== $f $m) (and (== $g $m) (and (== $h $m)
         (and (not (== $x $y)) (and (== $x $x2) (and (== $x $x3) (== $y $y2))))))))
      ($other False))))

(= (otrs:is-assoc-rule $m $e)
   (case $e
     (((OrdRule (App $f ((App $g ((Var $x) (Var $y))) (Var $z)))
                (App $h ((Var $x2) (App $k ((Var $y2) (Var $z2))))))
       (and (== $f $m) (and (== $g $m) (and (== $h $m) (and (== $k $m)
         (and (not (== $x $y)) (and (not (== $y $z)) (and (not (== $x $z))
           (and (== $x $x2) (and (== $y $y2) (== $z $z2)))))))))))
      ($other False))))

(= (otrs:is-lcomm-eq $m $e)
   (case $e
     (((SymEq (App $f ((Var $x) (App $g ((Var $y) (Var $z)))))
              (App $h ((Var $y2) (App $k ((Var $x2) (Var $z2))))))
       (and (== $f $m) (and (== $g $m) (and (== $h $m) (and (== $k $m)
         (and (not (== $x $y)) (and (not (== $y $z)) (and (not (== $x $z))
           (and (== $x $x2) (and (== $y $y2) (== $z $z2)))))))))))
      ($other False))))

(= (otrs:is-lid-rule $m $id $e)
   (case $e
     (((OrdRule (App $f ((Const $c) (Var $x))) (Var $x2))
       (and (== $f $m) (and (== $c $id) (== $x $x2))))
      ($other False))))

(= (otrs:is-rid-rule $m $id $e)
   (case $e
     (((OrdRule (App $f ((Var $x) (Const $c))) (Var $x2))
       (and (== $f $m) (and (== $c $id) (== $x $x2))))
      ($other False))))

(= (otrs:has-comm $m $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-comm-eq $m $h) True (otrs:has-comm $m $t)))))

(= (otrs:has-idem $m $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-idem-rule $m $h) True (otrs:has-idem $m $t)))))

(= (otrs:has-idem-right $m $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-idem-right-rule $m $h) True (otrs:has-idem-right $m $t)))))

(= (otrs:has-assoc $m $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-assoc-rule $m $h) True (otrs:has-assoc $m $t)))))

(= (otrs:has-lcomm $m $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-lcomm-eq $m $h) True (otrs:has-lcomm $m $t)))))

(= (otrs:has-lid $m $id $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-lid-rule $m $id $h) True (otrs:has-lid $m $id $t)))))

(= (otrs:has-rid $m $id $eqs)
   (if (== $eqs ()) False
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:is-rid-rule $m $id $h) True (otrs:has-rid $m $id $t)))))

(= (otrs:allowed-comm-idem $m $e)
   (or (otrs:is-comm-eq $m $e) (otrs:is-idem-rule $m $e)))

(= (otrs:all-allowed-comm-idem $m $eqs)
   (if (== $eqs ()) True
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:allowed-comm-idem $m $h) (otrs:all-allowed-comm-idem $m $t) False))))

(= (otrs:allowed-ac $m $id-opt $has-idem $e)
   (or (otrs:is-assoc-rule $m $e)
       (or (otrs:is-comm-eq $m $e)
           (or (otrs:is-lcomm-eq $m $e)
               (or (case $id-opt
                     (((Some $id) (or (otrs:is-lid-rule $m $id $e) (otrs:is-rid-rule $m $id $e)))
                      (None False)))
                   (if $has-idem
                       (or (otrs:is-idem-rule $m $e) (otrs:is-idem-right-rule $m $e))
                       False))))))

(= (otrs:all-allowed-ac $m $id-opt $has-idem $eqs)
   (if (== $eqs ()) True
       (let ($h $t) (decons-atom $eqs)
         (if (otrs:allowed-ac $m $id-opt $has-idem $h)
             (otrs:all-allowed-ac $m $id-opt $has-idem $t)
             False))))

; Ground-fork exhaustive check over a sample set of ground terms (extra defense against bugs)
(= (otrs:check-forks-on-list $prec $eqs $fuel $ref-nf $succs)
   (if (== $succs ()) Ok
       (let ($s $rest) (decons-atom $succs)
         (case (otrs:norm $prec $eqs $fuel $s)
           (((NF $ns)
             (if (== $ns $ref-nf)
                 (otrs:check-forks-on-list $prec $eqs $fuel $ref-nf $rest)
                 (GroundForkNotJoined $ref-nf $ns)))
            ($other (GroundForkFuelOut $s)))))))

(= (otrs:check-term-forks $prec $eqs $fuel $t)
   (let $succs (otrs:all-steps $prec $eqs $t)
     (if (== $succs ()) Ok
         (let ($first $rest) (decons-atom $succs)
           (case (otrs:norm $prec $eqs $fuel $first)
             (((NF $ref) (otrs:check-forks-on-list $prec $eqs $fuel $ref $rest))
              ($other (GroundForkFuelOut $first))))))))

(= (otrs:check-ground-forks $prec $eqs $fuel $terms)
   (if (== $terms ()) Ok
       (let ($t $rest) (decons-atom $terms)
         (case (otrs:check-term-forks $prec $eqs $fuel $t)
           ((Ok (otrs:check-ground-forks $prec $eqs $fuel $rest))
            ($fail $fail))))))

; Check ordered confluence certificate:
;   (CommSchema m)                -- Comm(m), optionally Idem(m), no other equations
;   (ACSchema m id-opt has-idem)  -- must include Assoc(m) + Comm(m) + LeftComm(m),
;                                    if id-opt=(Some e) must include Lid(m,e)+Rid(m,e),
;                                    if has-idem=True must include Idem(m)+IdemRight(m),
;                                    and no other equations.
(= (otrs:check-ordered-confluence $prec $eqs $schema $fuel $probe-terms)
   (let $schema-ok
     (case $schema
       (((CommSchema $m)
         (if (otrs:has-comm $m $eqs)
             (if (otrs:all-allowed-comm-idem $m $eqs)
                 Ok
                 (Rejected UncertifiedEqInCommSchema))
             (Rejected MissingCommEq)))
        ((ACSchema $m $id-opt $has-idem)
         (if (not (otrs:has-assoc $m $eqs))
             (Rejected (MissingACAssoc $m))
             (if (not (otrs:has-comm $m $eqs))
                 (Rejected (MissingACComm $m))
                 (if (not (otrs:has-lcomm $m $eqs))
                     (Rejected (MissingACLeftComm $m))
                     (let $id-ok
                       (case $id-opt
                         (((Some $id)
                           (and (otrs:has-lid $m $id $eqs)
                                (otrs:has-rid $m $id $eqs)))
                          (None True)))
                       (if (not $id-ok)
                           (Rejected (MissingACIdentity $m $id-opt))
                           (let $idem-ok
                             (if $has-idem
                                 (and (otrs:has-idem $m $eqs)
                                      (otrs:has-idem-right $m $eqs))
                                 True)
                             (if (not $idem-ok)
                                 (Rejected (MissingACIdem $m))
                                 (if (otrs:all-allowed-ac $m $id-opt $has-idem $eqs)
                                     Ok
                                     (Rejected UncertifiedEqInACSchema))))))))))
        ($other (Rejected (UnknownOrderedSchema $other)))))
     (case $schema-ok
       ((Ok (otrs:check-ground-forks $prec $eqs $fuel $probe-terms))
        ($fail $fail)))))

; ============================================================================
; 4. Axiom satisfaction & negated-goal separation
; ============================================================================

; Check an input positive equation is a direct substitution instance (in either orientation,
; including alpha-renaming) of some equation in $eqs, or ground-joinable.
(= (otrs:match-eq-instance $l $r $s $t)
   (case (trs:match-list ($l $r) ($s $t) ())
     (((Ok $env) True)
      (Fail
       (case (trs:match-list ($r $l) ($s $t) ())
         (((Ok $env2) True)
          (Fail False)))))))

(= (otrs:eq-mem $eqs $s $t)
   (if (== $eqs ()) False
       (let ($e $rest) (decons-atom $eqs)
         (let $hit
           (case $e
             (((OrdRule $l $r) (otrs:match-eq-instance $l $r $s $t))
              ((SymEq $l $r)   (otrs:match-eq-instance $l $r $s $t))
              ($other False)))
           (if $hit True (otrs:eq-mem $rest $s $t))))))

(= (otrs:check-pos-eqs $sig $prec $eqs $fuel $pos-eqs)
   (if (== $pos-eqs ()) Ok
       (let ((Eq $s $t) $rest) (decons-atom $pos-eqs)
         (if (and (trs:wf-term $sig True $s) (trs:wf-term $sig True $t))
             (if (otrs:eq-mem $eqs $s $t)
                 (otrs:check-pos-eqs $sig $prec $eqs $fuel $rest)
                 ; For closed ground equations, check ordered normal-form joinability
                 (if (and (trs:wf-term $sig False $s) (trs:wf-term $sig False $t))
                     (case ((otrs:norm $prec $eqs $fuel $s) (otrs:norm $prec $eqs $fuel $t))
                       ((((NF $ns) (NF $nt))
                         (if (== $ns $nt)
                             (otrs:check-pos-eqs $sig $prec $eqs $fuel $rest)
                             (Rejected (OrderedAxiomNotJoined $s $t $ns $nt))))
                        ($other (Rejected (OrderedAxiomFuelOut $s $t)))))
                     (Rejected (OpenAxiomNotInEqs $s $t))))
             (Rejected (MalformedAxiom $s $t))))))

(= (otrs:check-neg-eqs $sig $prec $eqs $fuel $neg-eqs)
   (if (== $neg-eqs ()) Ok
       (let ((Neq $s $t) $rest) (decons-atom $neg-eqs)
         (if (and (trs:wf-term $sig False $s) (trs:wf-term $sig False $t))
             (case ((otrs:norm $prec $eqs $fuel $s) (otrs:norm $prec $eqs $fuel $t))
               ((((NF $ns) (NF $nt))
                 (if (== $ns $nt)
                     (Rejected (GoalNotSeparated $s $t $ns))
                     (otrs:check-neg-eqs $sig $prec $eqs $fuel $rest)))
                ($other (Rejected (GoalFuelOut $s $t)))))
             (Rejected (NonGroundGoal $s $t))))))

; ============================================================================
; 5. Ordered Cardinality Certificates: OrderedFiniteCover vs. OrderedPumpingRay
; ============================================================================

(= (otrs:check-cover-elements $sig $prec $eqs $cover)
   (if (== $cover ()) True
       (let ($t $rest) (decons-atom $cover)
         (if (and (trs:wf-term $sig False $t) (otrs:is-normal $prec $eqs $t))
             (otrs:check-cover-elements $sig $prec $eqs $rest)
             False))))

(= (otrs:check-cover-consts $prec $eqs $fuel $cover $cs)
   (if (== $cs ()) Ok
       (let ($c $rest) (decons-atom $cs)
         (case (otrs:norm $prec $eqs $fuel (Const $c))
           (((NF $u)
             (if (trs:mem $u $cover)
                 (otrs:check-cover-consts $prec $eqs $fuel $cover $rest)
                 (Rejected (MissingConstNF $c $u))))
            ($other (Rejected (CoverFuelOut (Const $c)))))))))

(= (otrs:check-cover-tuples $prec $eqs $fuel $cover $f $tuples)
   (if (== $tuples ()) (Ok ())
       (let ($args $rest) (decons-atom $tuples)
         (case (otrs:norm $prec $eqs $fuel (App $f $args))
           (((NF $u)
             (if (trs:mem $u $cover)
                 (case (otrs:check-cover-tuples $prec $eqs $fuel $cover $f $rest)
                   (((Ok $rows) (Ok (cons-atom ($args $u) $rows)))
                    ($fail $fail)))
                 (Rejected (MissingAppNF (App $f $args) $u))))
            ($other (Rejected (CoverFuelOut (App $f $args)))))))))

(= (otrs:check-cover-funcs $prec $eqs $fuel $cover $fs)
   (if (== $fs ()) (Ok ())
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (otrs:check-cover-tuples $prec $eqs $fuel $cover $f (trs:tuples $cover $ar))
           (((Ok $rows)
             (case (otrs:check-cover-funcs $prec $eqs $fuel $cover $rest)
               (((Ok $tables) (Ok (cons-atom ($f $rows) $tables)))
                ($fail $fail))))
            ($fail $fail))))))

(= (otrs:check-finite-cover (Sig $cs $fs) $prec $eqs $fuel $cover)
   (if (and (not (== $cover ()))
            (and (trs:nodup $cover)
                 (otrs:check-cover-elements (Sig $cs $fs) $prec $eqs $cover)))
       (case (otrs:check-cover-consts $prec $eqs $fuel $cover $cs)
         ((Ok
           (case (otrs:check-cover-funcs $prec $eqs $fuel $cover $fs)
             (((Ok $tables) (CertifiedOrderedFinite (trs:len $cover) $cover $tables))
              ($fail $fail))))
          ($fail $fail)))
       (Rejected InvalidOrderedFiniteCover)))

; Ordered right-leaning pumping ray: (OrderedRightRay m c base)
; representing C^k[base] = m(c, m(c, ... m(c, base)...)).
; Certified normal for all k >= 0 under ground LPO whenever:
;   1. m has arity 2, c and base are valid constants (not identity e if AC+id),
;   2. c <=_prec base (so c <=_glpo base and c <_glpo m(c, t) for every t since m >_prec c),
;   3. Concrete iterates k = 0, 1, 2, 3 are all `otrs:is-normal` (catches idempotence on c=base,
;      identity rules on c=e, and any flip on m(c, base)),
;   4. Under CommSchema(m) or ACSchema(m, id-opt, False):
;      - No associativity redex (strictly right-associated: left child is always Const c),
;      - No commutativity flip at any depth: left child is (Const c), right child is either
;        (Const base) (checked at k=1) or (App m ...) which is strictly GREATER in glpo than (Const c)
;        because m >_prec c (checked explicitly),
;      - No left-commutativity flip: m(c, m(c, t)) has equal first two args c == c, so lcomm never flips.
;      - No idempotence redex: if has-idem, requires c != base and only CommSchema (not ACIdem,
;        where m(c, m(c, base)) -> m(c, base) reduces at k=2, caught by k=2 check anyway).
(= (otrs:check-prefix-normal $prec $eqs $ctx $base $k $limit)
   (if (> $k $limit) Ok
       (let $term (trs:ctx-iter $ctx $k $base)
         (if (otrs:is-normal $prec $eqs $term)
             (otrs:check-prefix-normal $prec $eqs $ctx $base (+ $k 1) $limit)
             (Rejected (OrderedRayReducibleAt $k $term))))))

(= (otrs:check-ordered-ray $sig $prec $eqs $schema $m $c $base)
   (if (and (== (trs:sig-arity $sig $m) (Some 2))
            (and (trs:sig-has-const $sig $c)
                 (and (trs:sig-has-const $sig $base)
                      (and (trs:prec-gt $prec $m $c)
                           (or (== $c $base) (trs:prec-gt $prec $base $c))))))
       (let $ctx (App $m ((Const $c) (Hole)))
         (case (otrs:check-prefix-normal $prec $eqs $ctx (Const $base) 0 4)
           ((Ok
             (case $schema
               (((CommSchema $sm)
                 (if (== $sm $m)
                     (CertifiedOrderedInfiniteQuotient $ctx (Const $base))
                     (Rejected RaySchemaSymbolMismatch)))
                ((ACSchema $sm $id-opt $has-idem)
                 (if (and (== $sm $m) (not $has-idem))
                     (CertifiedOrderedInfiniteQuotient $ctx (Const $base))
                     (Rejected RayUnsafeUnderACIdem)))
                ($other (Rejected RayUnsupportedSchema)))))
            ($fail $fail))))
       (Rejected InvalidOrderedRayParams)))

; ============================================================================
; 6. Top-level Ground-Ordered / AC Model Verifier & Live Queries
; ============================================================================

(= (otrs:verify-card $sig $prec $eqs $schema $fuel $card-cert)
   (case $card-cert
     (((OrderedFiniteCover $S)
       (case (otrs:check-finite-cover $sig $prec $eqs $fuel $S)
         (((Rejected $w) (Rejected $w))
          ($ok (AcceptedOrderedModel $ok)))))
      ((OrderedRightRay $m $c $base)
       (case (otrs:check-ordered-ray $sig $prec $eqs $schema $m $c $base)
         (((Rejected $w) (Rejected $w))
          ($ok (AcceptedOrderedModel $ok)))))
      (CardinalityUnknown (AcceptedOrderedModel CardinalityUnknown))
      ($other (Rejected (InvalidOrderedCardCert $other))))))

(= (otrs:verify-certificate $prob $cert)
   (case ($prob $cert)
     ((((Problem $sig $pos-eqs $neg-eqs)
        (OrderedTRSCert $prec $eqs $schema $card-cert $fuel $probe-terms))
       (if (not (if (trs:is-int $fuel) (>= $fuel 0) False))
           (Rejected InvalidFuel)
           (if (not (trs:sig-valid $sig))
               (Rejected InvalidSignature)
               (if (not (trs:lpo-valid-prec $sig $prec))
                   (Rejected InvalidPrecedence)
                   (if (not (otrs:wf-eqs $sig $prec $eqs))
                       (Rejected MalformedOrderedEqs)
                       (case (otrs:check-ordered-confluence $prec $eqs $schema $fuel $probe-terms)
                         ((Ok
                           (case (otrs:check-pos-eqs $sig $prec $eqs $fuel $pos-eqs)
                             ((Ok
                               (case (otrs:check-neg-eqs $sig $prec $eqs $fuel $neg-eqs)
                                 ((Ok (otrs:verify-card $sig $prec $eqs $schema $fuel $card-cert))
                                  ($fail $fail))))
                              ($fail $fail))))
                          ($fail $fail))))))))
      ($other (Rejected MalformedCertificate)))))

(= (otrs:eval $prec $eqs $fuel $t) (otrs:norm $prec $eqs $fuel $t))

(= (otrs:query-eq $prec $eqs $fuel $s $t)
   (case ((otrs:norm $prec $eqs $fuel $s) (otrs:norm $prec $eqs $fuel $t))
     ((((NF $ns) (NF $nt)) (if (== $ns $nt) (Equal $ns) (Distinct $ns $nt)))
      ($other FuelExhausted))))
