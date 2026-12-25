; ============================================================================
; quotient_cardinality.metta — Arbitrary-Size Finite Quotient Table
; & Exact Left-Linear Normal-Form DTA (NF-DTA) Certifier in CeTTa
;
; Mirrors Mettapedia.Logic.SaturatedModels.QuotientCardinality:
;   1. Arbitrary-size finite quotient table verification (no 16-element cap)
;      connecting directly to explicit ClauseModels.Tables (`finiteQuotient_equiv_fin`).
;   2. Exact left-linear Normal-Form DTA (`nfDTA_accepts_iff_isNormal`):
;      - Rejects nonlinear rules explicitly (`NonLinearRule`), matching
;        `nonlinear_nf_not_regular`.
;      - Exact productive accepting cycle verification (`nfDTA_infinite_of_productive_cycle`):
;        `base` and `C[base]` reach the exact same accepting pattern-subset state `Alive S`,
;        with `C != Hole` -> certifies `InfiniteQuotient` for all k >= 0 (never finite prefix).
;      - Exact acyclic finite enumeration (`nfDTA_height_le_of_rank`):
;        verifies strict rank increase on every accepting transition and counts exact |NF_R|!
;
; Requires `trs_model.metta` loaded first for list, term, and ground rewrite helpers.
; ============================================================================

; ============================================================================
; 1. Linear Pattern Checks & Subterm Bank Extraction
; ============================================================================

(= (qcard:append $xs $ys) (trs:append $xs $ys))
(= (qcard:mem $x $xs) (trs:mem $x $xs))
(= (qcard:len $xs) (trs:len $xs))
(= (qcard:nth $xs $i)
   (let ($h $t) (decons-atom $xs)
     (if (== $i 0) $h (qcard:nth $t (- $i 1)))))

(= (qcard:dedup $xs)
   (if (== $xs ()) ()
       (let ($h $t) (decons-atom $xs)
         (let $dt (qcard:dedup $t)
           (if (qcard:mem $h $dt) $dt (cons-atom $h $dt))))))

(= (qcard:vars-of $t)
   (case $t
     (((Var $x) ($x))
      ((Const $c) ())
      ((App $f $args) (qcard:vars-of-list $args))
      ($other ()))))

(= (qcard:vars-of-list $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (qcard:append (qcard:vars-of $h) (qcard:vars-of-list $t)))))

(= (qcard:has-dup $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (qcard:mem $h $t) True (qcard:has-dup $t)))))

(= (qcard:is-linear $t)
   (not (qcard:has-dup (qcard:vars-of $t))))

(= (qcard:all-left-linear $rules)
   (if (== $rules ()) True
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (if (qcard:is-linear $l)
             (qcard:all-left-linear $rest)
             False))))

(= (qcard:first-nonlinear $rules $idx)
   (if (== $rules ()) None
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (if (qcard:is-linear $l)
             (qcard:first-nonlinear $rest (+ $idx 1))
             (Some $idx $l)))))

; Alpha-canonicalize all variable names inside a linear pattern to `(Var _)`
; so pattern sets in `NF-DTA` states are compact and canonical.
(= (qcard:anon-vars $t)
   (case $t
     (((Var $x) (Var _))
      ((Const $c) (Const $c))
      ((App $f $args) (App $f (qcard:anon-vars-list $args)))
      ($other $other))))

(= (qcard:anon-vars-list $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (qcard:anon-vars $h) (qcard:anon-vars-list $t)))))

(= (qcard:subterms $t)
   (case $t
     (((Var $x) ((Var _)))
      ((Const $c) ((Const $c)))
      ((App $f $args)
       (cons-atom (qcard:anon-vars $t) (qcard:subterms-list $args)))
      ($other ()))))

(= (qcard:subterms-list $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (qcard:append (qcard:subterms $h) (qcard:subterms-list $t)))))

(= (qcard:lhs-pats $rules)
   (if (== $rules ()) ()
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (cons-atom (qcard:anon-vars $l) (qcard:lhs-pats $rest)))))

(= (qcard:all-subpats $rules)
   (qcard:dedup (qcard:all-subpats-raw $rules)))

(= (qcard:all-subpats-raw $rules)
   (if (== $rules ()) ()
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (qcard:append (qcard:subterms $l) (qcard:all-subpats-raw $rest)))))

; ============================================================================
; 2. Exact Bottom-Up Normal-Form DTA (`nfDTARun`)
;    State is either `Dead` (= none, contains redex) or `(Alive $matched)`
;    where `$matched` is the ordered sublist of `$pats` matching at root.
; ============================================================================

(= (qcard:any-lhs-in $lhss $matched)
   (if (== $lhss ()) False
       (let ($h $t) (decons-atom $lhss)
         (if (qcard:mem $h $matched) True (qcard:any-lhs-in $t $matched)))))

(= (qcard:filter-const-pats $pats $c)
   (if (== $pats ()) ()
       (let ($p $rest) (decons-atom $pats)
         (let $tail (qcard:filter-const-pats $rest $c)
           (case $p
             (((Var $_) (cons-atom $p $tail))
              ((Const $c2) (if (== $c $c2) (cons-atom $p $tail) $tail))
              ($other $tail)))))))

(= (qcard:nfdta-const $lhss $pats $c)
   (let $S (qcard:filter-const-pats $pats $c)
     (if (qcard:any-lhs-in $lhss $S) Dead (Alive $S))))

(= (qcard:all-alive $qs)
   (if (== $qs ()) True
       (let ($h $t) (decons-atom $qs)
         (case $h
           (((Alive $S) (qcard:all-alive $t))
            ($other False))))))

(= (qcard:match-args-in-states $ps $qs)
   (if (== $ps ()) (== $qs ())
       (if (== $qs ()) False
           (let ($p $pr) (decons-atom $ps)
             (let ((Alive $S) $qr) (decons-atom $qs)
               (if (qcard:mem $p $S)
                   (qcard:match-args-in-states $pr $qr)
                   False))))))

(= (qcard:filter-app-pats $pats $f $qs)
   (if (== $pats ()) ()
       (let ($p $rest) (decons-atom $pats)
         (let $tail (qcard:filter-app-pats $rest $f $qs)
           (case $p
             (((Var $_) (cons-atom $p $tail))
              ((App $g $ps)
               (if (and (== $g $f) (qcard:match-args-in-states $ps $qs))
                   (cons-atom $p $tail)
                   $tail))
              ($other $tail)))))))

(= (qcard:nfdta-func $lhss $pats $f $qs)
   (if (not (qcard:all-alive $qs))
       Dead
       (let $S (qcard:filter-app-pats $pats $f $qs)
         (if (qcard:any-lhs-in $lhss $S) Dead (Alive $S)))))

(= (qcard:nfdta-run $lhss $pats $t)
   (case $t
     (((Const $c) (qcard:nfdta-const $lhss $pats $c))
      ((App $f $args)
       (qcard:nfdta-func $lhss $pats $f (qcard:nfdta-run-list $lhss $pats $args)))
      ($other Dead))))

(= (qcard:nfdta-run-list $lhss $pats $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (qcard:nfdta-run $lhss $pats $h)
                    (qcard:nfdta-run-list $lhss $pats $t)))))

; ============================================================================
; 3. Ground Context Checking & Filling (matching `GroundCtx` in Lean)
; ============================================================================

(= (qcard:wf-ground-ctx $sig $ctx)
   (case $ctx
     (((Hole) True)
      ((App $f $args)
       (case (trs:sig-arity $sig $f)
         (((Some $ar)
           (and (== (qcard:len $args) $ar)
                (and (== (qcard:count-holes-list $args) 1)
                     (qcard:wf-ctx-args $sig $args))))
          ($other False))))
      ($other False))))

(= (qcard:sig-consts (Sig $cs $fs)) $cs)
(= (qcard:sig-funcs (Sig $cs $fs)) $fs)

(= (qcard:count-holes $t)
   (case $t
     (((Hole) 1)
      ((Const $c) 0)
      ((App $f $args) (qcard:count-holes-list $args))
      ($other 999))))

(= (qcard:count-holes-list $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (+ (qcard:count-holes $h) (qcard:count-holes-list $t)))))

(= (qcard:wf-ctx-args $sig $ts)
   (if (== $ts ()) True
       (let ($h $t) (decons-atom $ts)
         (let $hc (qcard:count-holes $h)
           (if (== $hc 0)
               (and (trs:wf-term $sig False $h) (qcard:wf-ctx-args $sig $t))
               (if (== $hc 1)
                   (and (qcard:wf-ground-ctx $sig $h) (qcard:wf-ctx-args $sig $t))
                   False))))))

(= (qcard:ctx-fill $ctx $u)
   (case $ctx
     (((Hole) $u)
      ((Const $c) (Const $c))
      ((App $f $args) (App $f (qcard:ctx-fill-list $args $u)))
      ($other $other))))

(= (qcard:ctx-fill-list $ts $u)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (qcard:ctx-fill $h $u) (qcard:ctx-fill-list $t $u)))))

; ============================================================================
; 4. Exact NF-DTA Acyclic Rank & Productive Cycle Verifier
; ============================================================================

(= (qcard:lookup-rank $ranks $S)
   (if (== $ranks ()) None
       (let (($S0 $r0) $rest) (decons-atom $ranks)
         (if (== $S0 $S) (Some $r0) (qcard:lookup-rank $rest $S)))))

; Cartesian product of a list of Alive states of length `ar`
(= (qcard:tuples $states $ar)
   (if (== $ar 0) (())
       (let $sub (qcard:tuples $states (- $ar 1))
         (qcard:tuples-prepend-all $states $sub))))

(= (qcard:tuples-prepend-all $states $sub)
   (if (== $states ()) ()
       (let ($s $rest) (decons-atom $states)
         (qcard:append (qcard:prepend-one $s $sub)
                       (qcard:tuples-prepend-all $rest $sub)))))

(= (qcard:prepend-one $s $tuples)
   (if (== $tuples ()) ()
       (let ($tup $rest) (decons-atom $tuples)
         (cons-atom (cons-atom $s $tup) (qcard:prepend-one $s $rest)))))

(= (qcard:alive-states-from-ranks $ranks)
   (if (== $ranks ()) ()
       (let (($S $rk) $rest) (decons-atom $ranks)
         (cons-atom (Alive $S) (qcard:alive-states-from-ranks $rest)))))

(= (qcard:all-children-lt $ranks $qs $rk-out)
   (if (== $qs ()) True
       (let ((Alive $Si) $rest) (decons-atom $qs)
         (case (qcard:lookup-rank $ranks $Si)
           (((Some $ri) (and (< $ri $rk-out) (qcard:all-children-lt $ranks $rest $rk-out)))
            ($other False))))))

(= (qcard:check-const-ranks $lhss $pats $ranks $consts)
   (if (== $consts ()) True
       (let ($c $rest) (decons-atom $consts)
         (case (qcard:nfdta-const $lhss $pats $c)
           ((Dead (qcard:check-const-ranks $lhss $pats $ranks $rest))
            ((Alive $S)
             (case (qcard:lookup-rank $ranks $S)
               (((Some $rk) (and (>= $rk 0) (qcard:check-const-ranks $lhss $pats $ranks $rest)))
                ($other False)))))))))

(= (qcard:check-func-tuples-rank $lhss $pats $ranks $f $tuples)
   (if (== $tuples ()) True
       (let ($qs $rest) (decons-atom $tuples)
         (case (qcard:nfdta-func $lhss $pats $f $qs)
           ((Dead (qcard:check-func-tuples-rank $lhss $pats $ranks $f $rest))
            ((Alive $Sout)
             (case (qcard:lookup-rank $ranks $Sout)
               (((Some $rk-out)
                 (if (qcard:all-children-lt $ranks $qs $rk-out)
                     (qcard:check-func-tuples-rank $lhss $pats $ranks $f $rest)
                     False))
                ($other False)))))))))

(= (qcard:check-funcs-ranks $lhss $pats $ranks $states $funcs)
   (if (== $funcs ()) True
       (let (($f $ar) $rest) (decons-atom $funcs)
         (let $tuples (qcard:tuples $states $ar)
           (if (qcard:check-func-tuples-rank $lhss $pats $ranks $f $tuples)
               (qcard:check-funcs-ranks $lhss $pats $ranks $states $rest)
               False)))))

(= (qcard:verify-left-linear-nfdta $sig $rules $claim)
   (if (not (qcard:all-left-linear $rules))
       (Rejected (NonLinearRule (qcard:first-nonlinear $rules 0)))
       (let* (($lhss (qcard:lhs-pats $rules))
              ($pats (qcard:all-subpats $rules)))
         (case $claim
           (((ProductiveCycle $ctx $base)
             (if (== $ctx (Hole))
                 (Rejected TrivialHoleContext)
                 (if (not (trs:wf-term $sig False $base))
                     (Rejected MalformedBaseTerm)
                     (if (not (qcard:wf-ground-ctx $sig $ctx))
                         (Rejected MalformedGroundContext)
                         (let* (($q0 (qcard:nfdta-run $lhss $pats $base))
                                ($q1 (qcard:nfdta-run $lhss $pats (qcard:ctx-fill $ctx $base))))
                           (case ($q0 $q1)
                             ((((Alive $S0) (Alive $S1))
                               (if (== $S0 $S1)
                                   (CertifiedInfiniteByNFDTA
                                     (PatternCount (qcard:len $pats))
                                     (CycleState $S0))
                                   (Rejected (CycleStateMismatch $S0 $S1))))
                              ($other (Rejected (CycleContainsRedex $q0 $q1))))))))))
            ((AcyclicFinite $ranks)
             (let $states (qcard:alive-states-from-ranks $ranks)
               (if (and (qcard:check-const-ranks $lhss $pats $ranks (qcard:sig-consts $sig))
                        (qcard:check-funcs-ranks $lhss $pats $ranks $states (qcard:sig-funcs $sig)))
                   (CertifiedFiniteByAcyclicNFDTA
                     (PatternCount (qcard:len $pats))
                     (ReachableStateCount (qcard:len $ranks)))
                   (Rejected InvalidAcyclicRank))))
            ($other (Rejected MalformedNFDTAClaim)))))))

; ============================================================================
; 5. Arbitrary-Size Finite Quotient Table Verifier (`FiniteQuotientCert`)
;    no 16-element cap. Checks:
;    - every rep is well-formed ground term & normal under $rules
;    - reps are pairwise distinct
;    - every constant c reduces to reps[const-tab(c)]
;    - every f(reps[i_1], ..., reps[i_k]) reduces to reps[func-tab(f, (i_1...i_k))]
; ============================================================================

(= (qcard:is-normal $rules $t)
   (trs:is-normal $rules $t))

(= (qcard:check-reps-wf-normal $sig $rules $reps)
   (if (== $reps ()) True
       (let ($r $rest) (decons-atom $reps)
         (if (and (trs:wf-term $sig False $r)
                  (qcard:is-normal $rules $r))
             (qcard:check-reps-wf-normal $sig $rules $rest)
             False))))

(= (qcard:lookup-assoc $tab $key)
   (if (== $tab ()) None
       (let (($k $v) $rest) (decons-atom $tab)
         (if (== $k $key) (Some $v) (qcard:lookup-assoc $rest $key)))))

(= (qcard:check-const-table $rules $reps $n $const-tab $fuel $consts)
   (if (== $consts ()) True
       (let ($c $rest) (decons-atom $consts)
         (case (qcard:lookup-assoc $const-tab $c)
           (((Some $idx)
             (if (and (>= $idx 0) (< $idx $n))
                 (let $target (qcard:nth $reps $idx)
                   (case (trs:norm $rules $fuel (Const $c))
                     (((NF $nf)
                       (if (== $nf $target)
                           (qcard:check-const-table $rules $reps $n $const-tab $fuel $rest)
                           False))
                      ($other False))))
                 False))
            ($other False))))))

(= (qcard:range $i $n)
   (if (>= $i $n) () (cons-atom $i (qcard:range (+ $i 1) $n))))

(= (qcard:idx-to-reps $reps $idxs)
   (if (== $idxs ()) ()
       (let ($i $rest) (decons-atom $idxs)
         (cons-atom (qcard:nth $reps $i) (qcard:idx-to-reps $reps $rest)))))

(= (qcard:check-func-tuples-table $rules $reps $n $f $ftab $fuel $tuples)
   (if (== $tuples ()) True
       (let ($tup $rest) (decons-atom $tuples)
         (case (qcard:lookup-assoc $ftab $tup)
           (((Some $out-idx)
             (if (and (>= $out-idx 0) (< $out-idx $n))
                 (let* (($target (qcard:nth $reps $out-idx))
                        ($term (App $f (qcard:idx-to-reps $reps $tup))))
                   (case (trs:norm $rules $fuel $term)
                     (((NF $nf)
                       (if (== $nf $target)
                           (qcard:check-func-tuples-table $rules $reps $n $f $ftab $fuel $rest)
                           False))
                      ($other False))))
                 False))
            ($other False))))))

(= (qcard:check-funcs-table $rules $reps $n $func-tab $fuel $funcs)
   (if (== $funcs ()) True
       (let (($f $ar) $rest) (decons-atom $funcs)
         (case (qcard:lookup-assoc $func-tab $f)
           (((Some $ftab)
             (let $tuples (qcard:tuples (qcard:range 0 $n) $ar)
               (if (qcard:check-func-tuples-table $rules $reps $n $f $ftab $fuel $tuples)
                   (qcard:check-funcs-table $rules $reps $n $func-tab $fuel $rest)
                   False)))
            ($other False))))))

(= (qcard:verify-finite-table $sig $rules $reps $const-tab $func-tab $fuel)
   (let $n (qcard:len $reps)
     (if (<= $n 0)
         (Rejected EmptyRepresentatives)
         (if (qcard:has-dup $reps)
             (Rejected DuplicateRepresentatives)
             (if (not (qcard:check-reps-wf-normal $sig $rules $reps))
                 (Rejected RepresentativeMalformedOrReducible)
                 (if (not (qcard:check-const-table $rules $reps $n $const-tab $fuel (qcard:sig-consts $sig)))
                     (Rejected ConstantTableMismatch)
                     (if (not (qcard:check-funcs-table $rules $reps $n $func-tab $fuel (qcard:sig-funcs $sig)))
                         (Rejected FunctionTableMismatch)
                         (CertifiedFiniteQuotientTable (Card $n) (TablesVerified True)))))))))

; ============================================================================
; 6. Sound Subterm-Closed Under-Approximation Irreducibility DTA Verifier
;    Mirrors `QuotientCardinality.orderedTermModel_infinite_of_underApproxDTA`.
;    Works for ARBITRARY NONLINEAR and UNORIENTED ordered rewrite systems.
;
;    Certificate format:
;      (UnderApproxDTA $accept-states $const-tab $func-tab)
;      (ProductiveCycle $ctx $base)
;    where missing entries in $const-tab / $func-tab map to `Dead` (not accepting).
;    Verifier independently:
;      1. Checks `SubtermClosed` on every accepting entry of $func-tab.
;      2. Checks every active LHS pattern (even nonlinear / both sides of unoriented eqs)
;         has no accepting valuation rho : Var(lhs) -> $accept-states reaching an accepting state.
;      3. Checks $ctx != (Hole), $base & $ctx well-formed,
;         run($base) = (Some $q) with $q in $accept-states, and run($ctx[$base]) = (Some $q).
; ============================================================================

(= (qcard:all-in $xs $set)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (qcard:mem $h $set) (qcard:all-in $t $set) False))))

(= (qcard:ua-subterm-closed $acc $ftab)
   (if (== $ftab ()) True
       (let (($f $qs $qout) $rest) (decons-atom $ftab)
         (if (qcard:mem $qout $acc)
             (if (qcard:all-in $qs $acc)
                 (qcard:ua-subterm-closed $acc $rest)
                 False)
             (qcard:ua-subterm-closed $acc $rest)))))

(= (qcard:ua-lookup-func $ftab $f $qs)
   (if (== $ftab ()) None
       (let (($f0 $qs0 $qout) $rest) (decons-atom $ftab)
         (if (and (== $f0 $f) (== $qs0 $qs))
             (Some $qout)
             (qcard:ua-lookup-func $rest $f $qs)))))

(= (qcard:ua-run $ctab $ftab $t)
   (case $t
     (((Const $c) (qcard:lookup-assoc $ctab $c))
      ((App $f $args)
       (case (qcard:ua-run-list $ctab $ftab $args)
         (((Some $qs) (qcard:ua-lookup-func $ftab $f $qs))
          ($other None))))
      ($other None))))

(= (qcard:ua-run-list $ctab $ftab $ts)
   (if (== $ts ()) (Some ())
       (let ($h $t) (decons-atom $ts)
         (case (qcard:ua-run $ctab $ftab $h)
           (((Some $qh)
             (case (qcard:ua-run-list $ctab $ftab $t)
               (((Some $qt) (Some (cons-atom $qh $qt)))
                ($other None))))
            ($other None))))))

; Partial evaluation of an open pattern under partial assignment $env = ((v q) ...):
; returns Dead (definitely cannot reach accepting state), Unknown (unbound var), or (State q).
(= (qcard:ua-peval $ctab $ftab $env $pat)
   (case $pat
     (((Var $x)
       (case (qcard:lookup-assoc $env $x)
         (((Some $q) (State $q))
          ($other Unknown))))
      ((Const $c)
       (case (qcard:lookup-assoc $ctab $c)
         (((Some $q) (State $q))
          ($other Dead))))
      ((App $f $args)
       (case (qcard:ua-peval-list $ctab $ftab $env $args)
         ((Dead Dead)
          (Unknown Unknown)
          ((States $qs)
           (case (qcard:ua-lookup-func $ftab $f $qs)
             (((Some $q) (State $q))
              ($other Dead)))))))
      ($other Dead))))

(= (qcard:ua-peval-list $ctab $ftab $env $ts)
   (if (== $ts ()) (States ())
       (let ($h $t) (decons-atom $ts)
         (case (qcard:ua-peval $ctab $ftab $env $h)
           ((Dead Dead)
            (Unknown
             (case (qcard:ua-peval-list $ctab $ftab $env $t)
               ((Dead Dead)
                ($other Unknown))))
            ((State $qh)
             (case (qcard:ua-peval-list $ctab $ftab $env $t)
               ((Dead Dead)
                (Unknown Unknown)
                ((States $qt) (States (cons-atom $qh $qt)))))))))))

(= (qcard:ua-pat-can-accept $acc $ctab $ftab $pat $vars $env)
   (case (qcard:ua-peval $ctab $ftab $env $pat)
     ((Dead False)
      ((State $q) (qcard:mem $q $acc))
      (Unknown
       (if (== $vars ()) False
           (let ($v $rest) (decons-atom $vars)
             (qcard:ua-try-var $acc $ctab $ftab $pat $v $rest $env $acc)))))))

(= (qcard:ua-try-var $acc $ctab $ftab $pat $v $rest $env $cands)
   (if (== $cands ()) False
       (let ($q $more) (decons-atom $cands)
         (if (qcard:ua-pat-can-accept $acc $ctab $ftab $pat $rest (cons-atom ($v $q) $env))
             True
             (qcard:ua-try-var $acc $ctab $ftab $pat $v $rest $env $more)))))

(= (qcard:ua-avoids-all $acc $ctab $ftab $lhss)
   (if (== $lhss ()) True
       (let ($lhs $rest) (decons-atom $lhss)
         (let $vs (qcard:dedup (qcard:vars-of $lhs))
           (if (qcard:ua-pat-can-accept $acc $ctab $ftab $lhs $vs ())
               False
               (qcard:ua-avoids-all $acc $ctab $ftab $rest))))))

(= (qcard:ua-first-hit $acc $ctab $ftab $lhss $idx)
   (if (== $lhss ()) None
       (let ($lhs $rest) (decons-atom $lhss)
         (let $vs (qcard:dedup (qcard:vars-of $lhs))
           (if (qcard:ua-pat-can-accept $acc $ctab $ftab $lhs $vs ())
               (Some $idx $lhs)
               (qcard:ua-first-hit $acc $ctab $ftab $rest (+ $idx 1)))))))

(= (qcard:verify-underapprox-dta $sig $active-lhss $dta $claim)
   (case $dta
     (((UnderApproxDTA $acc $ctab $ftab)
       (if (not (qcard:ua-subterm-closed $acc $ftab))
           (Rejected UnderApproxDTANotSubtermClosed)
           (if (not (qcard:ua-avoids-all $acc $ctab $ftab $active-lhss))
               (Rejected (UnderApproxDTAMatchesLHS (qcard:ua-first-hit $acc $ctab $ftab $active-lhss 0)))
               (case $claim
                 (((ProductiveCycle $ctx $base)
                   (if (== $ctx (Hole))
                       (Rejected TrivialHoleContext)
                       (if (not (trs:wf-term $sig False $base))
                           (Rejected MalformedBaseTerm)
                           (if (not (qcard:wf-ground-ctx $sig $ctx))
                               (Rejected MalformedGroundContext)
                               (let* (($q0 (qcard:ua-run $ctab $ftab $base))
                                      ($q1 (qcard:ua-run $ctab $ftab (qcard:ctx-fill $ctx $base))))
                                 (case ($q0 $q1)
                                   ((((Some $s0) (Some $s1))
                                     (if (and (qcard:mem $s0 $acc) (== $s0 $s1))
                                         (CertifiedInfiniteByUnderApproxDTA
                                           (AcceptStateCount (qcard:len $acc))
                                           (CycleState $s0))
                                         (Rejected (CycleStateMismatch $s0 $s1))))
                                    ($other (Rejected (CycleContainsDeadState $q0 $q1))))))))))
                  ($other (Rejected MalformedUnderApproxClaim)))))))
      ($other (Rejected MalformedUnderApproxDTA)))))
