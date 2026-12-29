; cyclic-consumer: Higher-order receiver consumer, distinct verdict lattice,
; resumable partial proof graphs with typed holes, live revision operations
; (add/retract/restore clauses, swap observer/binder keeping raw graph,
; dependency-local reuse), clocked-gate revision engine, and guarded recursion
; over function-valued arguments.
;
; Every exported name begins with `cyclic-consumer:`.
; never imports `cyclic-producer`.

!(import! &self cyclic-mu)
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)

; ------------------------------------------------------------------ helpers

(= (cyclic-consumer:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (cyclic-consumer:mem $x (cdr-atom $xs)))))

(= (cyclic-consumer:append $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (cyclic-consumer:append (cdr-atom $xs) $ys))))

(= (cyclic-consumer:add-uniq $x $xs)
   (if (cyclic-consumer:mem $x $xs) $xs (cons-atom $x $xs)))

(= (cyclic-consumer:union $xs $ys)
   (if (== $xs ()) $ys
     (cyclic-consumer:union (cdr-atom $xs) (cyclic-consumer:add-uniq (car-atom $xs) $ys))))

(= (cyclic-consumer:remove-all $x $xs)
   (if (== $xs ()) ()
     (if (== (car-atom $xs) $x)
       (cyclic-consumer:remove-all $x (cdr-atom $xs))
       (cons-atom (car-atom $xs) (cyclic-consumer:remove-all $x (cdr-atom $xs))))))

; -------------------------------------- higher-order consumer & verdict policy

; Default consumer policy: maps every distinct verdict kind to one of:
;   (Act ...), (AskMoreSearch ...), or (RequestDistinguishingObs ...)
(= (cyclic-consumer:default-policy $verdict)
   (case $verdict
     (((VerifiedSuccess $tag $a $b) (Act Certified $verdict))
      ((VerifiedSuccess $tag $a $b $c) (Act Certified $verdict))
      ((VerifiedSuccess $tag $a $b $c $d) (Act Certified $verdict))
      ((CheckedDisproof $tag $a $b) (Act Refuted $verdict))
      ((CheckedCountermodel $tag $a $b $c) (RequestDistinguishingObs CountermodelObserved $verdict))
      ((CheckedCountermodel $tag $a) (RequestDistinguishingObs CountermodelObserved $verdict))
      ((Split $tag $a) (RequestDistinguishingObs ResolveSplit $verdict))
      ((Split $tag $a $b) (RequestDistinguishingObs ResolveSplit $verdict))
      ((Split $tag $a $b $c) (RequestDistinguishingObs ResolveSplit $verdict))
      ((PartialGraph $holes $root $nodes) (AskMoreSearch FillTypedHoles $holes))
      ((ExhaustedBudget $tag $det) (AskMoreSearch IncreaseBudget $tag $det))
      ((ExhaustedBudget $tag $a $b) (AskMoreSearch IncreaseBudget $tag $a $b))
      ((VacuousAssumptions $tag $q) (RequestDistinguishingObs InspectVacuousContext $tag $q))
      ((InconsistentAssumptions $tag $q) (RequestDistinguishingObs InspectInconsistentContext $tag $q))
      ((StaleEvidence $tag $a $b) (AskMoreSearch RevalidateAgainstCurrentContext $verdict))
      ((MalformedEvidence $tag $det) (AskMoreSearch RejectMalformedEvidence $verdict))
      ((UnsupportedInput $det) (RequestDistinguishingObs ReformulateUnsupported $det))
      ((Refused $tag $a) (AskMoreSearch RepairRefusedCertificate $verdict))
      ((Refused $tag $a $b) (AskMoreSearch RepairRefusedCertificate $verdict))
      ((Refused $tag $a $b $c) (AskMoreSearch RepairRefusedCertificate $verdict))
      ((Refused $tag $a $b $c $d) (AskMoreSearch RepairRefusedCertificate $verdict))
      ($other (AskMoreSearch UnknownVerdict $other)))))

; Higher-order consumer: accepts a first-class observer (fn label (fn s ...))
; and a first-class policy (fn verdict ...), replays $pgraph without recompiling
; the checker, and returns (ConsumerDecision $verdict $action).
(= (cyclic-consumer:consume $lts $observer $phi $start $pgraph $policy)
   (let* (($verdict (cyclic-mu:verify-proof-graph $lts $observer $phi $start $pgraph))
          ($action (App $policy $verdict)))
     (ConsumerDecision $verdict $action)))

(= (cyclic-consumer:consume-default $lts $observer $phi $start $pgraph)
   (cyclic-consumer:consume $lts $observer $phi $start $pgraph
     (fn v (cyclic-consumer:default-policy v))))

; Swap observer while keeping the exact same raw proof graph & LTS.
(= (cyclic-consumer:swap-observer $lts $new-obs $phi $start $raw-pgraph)
   (cyclic-consumer:consume-default $lts $new-obs $phi $start $raw-pgraph))

; Swap binder / formula while keeping the exact same raw LTS, observer & graph.
(= (cyclic-consumer:swap-formula $lts $obs $new-phi $start $raw-pgraph)
   (cyclic-consumer:consume-default $lts $obs $new-phi $start $raw-pgraph))

; ----------------------------- resumable partial proof graphs with typed holes

; Each hole is (Hole $pos $expected-type-desc).
; Filling a hole merges the new active nodes, choices, and backlinks, removes
; the filled hole, and re-runs verification (staying PartialGraph if holes remain).
(= (cyclic-consumer:remove-hole $hpos $holes)
   (if (== $holes ()) ()
     (case (car-atom $holes)
       (((Hole $p $ty)
          (if (== $p $hpos)
            (cyclic-consumer:remove-hole $hpos (cdr-atom $holes))
            (cons-atom (Hole $p $ty) (cyclic-consumer:remove-hole $hpos (cdr-atom $holes)))))
        ($other (cons-atom $other (cyclic-consumer:remove-hole $hpos (cdr-atom $holes))))))))

(= (cyclic-consumer:fill-hole
     (ProofGraph $conv $root $active $choices $bls $holes)
     $hpos $add-active $add-choices $add-bls $new-holes)
   (ProofGraph $conv $root
     (cyclic-consumer:union $add-active $active)
     (cyclic-consumer:append $add-choices $choices)
     (cyclic-consumer:append $add-bls $bls)
     (cyclic-consumer:append $new-holes (cyclic-consumer:remove-hole $hpos $holes))))

(= (cyclic-consumer:resume-partial $lts $obs $phi $start $pgraph $hpos $add-act $add-ch $add-bl $new-holes)
   (let $pg1 (cyclic-consumer:fill-hole $pgraph $hpos $add-act $add-ch $add-bl $new-holes)
     (Resumed $pg1 (cyclic-mu:verify-proof-graph $lts $obs $phi $start $pg1))))

; ---------------------- live revision on Horn programs (dependency-local reuse)

(= (cyclic-consumer:add-clause $prog $clause)
   (if (cyclic-consumer:mem $clause $prog) $prog (cons-atom $clause $prog)))

(= (cyclic-consumer:retract-clause $prog $clause)
   (cyclic-consumer:remove-all $clause $prog))

(= (cyclic-consumer:restore-clause $prog $clause)
   (cyclic-consumer:add-clause $prog $clause))

; Partition obligations into SurvivingClauseInstances vs DirectlyInvalidated.
(= (cyclic-consumer:split-obligs-by-prog $new-prog $obligs $surv $invalid)
   (if (== $obligs ()) (ObligSplit $surv $invalid)
     (case (car-atom $obligs)
       (((Oblig $vid $r $qs $cl $qrho)
          (if (cyclic-consumer:mem $cl $new-prog)
            (cyclic-consumer:split-obligs-by-prog $new-prog (cdr-atom $obligs)
              (cons-atom $vid $surv) $invalid)
            (cyclic-consumer:split-obligs-by-prog $new-prog (cdr-atom $obligs)
              $surv (cons-atom $vid $invalid))))))))

; Collect predicates of all currently invalidated vertices.
(= (cyclic-consumer:invalid-rels $obligs $inv-vids $acc)
   (if (== $obligs ()) $acc
     (case (car-atom $obligs)
       (((Oblig $vid $r $qs $cl $qrho)
          (if (cyclic-consumer:mem $vid $inv-vids)
            (cyclic-consumer:invalid-rels (cdr-atom $obligs) $inv-vids (cyclic-consumer:add-uniq $r $acc))
            (cyclic-consumer:invalid-rels (cdr-atom $obligs) $inv-vids $acc)))))))

; Does obligation $u depend directly on any vertex in $inv-vids (via cedges)
; OR via a strict rank-drop premise whose predicate belongs to $inv-rels?
(= (cyclic-consumer:has-invalid-cedge $uid $cedges $inv-vids)
   (if (== $cedges ()) False
     (case (car-atom $cedges)
       (((CEdge $u $bi $v $d)
          (if (and (== $u $uid) (cyclic-consumer:mem $v $inv-vids))
            True
            (cyclic-consumer:has-invalid-cedge $uid (cdr-atom $cedges) $inv-vids)))
        ($other (cyclic-consumer:has-invalid-cedge $uid (cdr-atom $cedges) $inv-vids))))))

(= (cyclic-consumer:has-invalid-rankdrop $rmap $urel $body $inv-rels)
   (if (== $body ()) False
     (case (car-atom $body)
       (((Atom $br $bargs)
          (let* (($rh (case (cyclic-horn:rank-of $rmap $urel) (((Some $x) $x) (None 0))))
                 ($rb (case (cyclic-horn:rank-of $rmap $br) (((Some $x) $x) (None 0)))))
            (if (and (< $rb $rh) (cyclic-consumer:mem $br $inv-rels))
              True
              (cyclic-consumer:has-invalid-rankdrop $rmap $urel (cdr-atom $body) $inv-rels))))))))

(= (cyclic-consumer:trans-invalid-step $rmap $obligs $cedges $inv-vids $inv-rels $rem $acc)
   (if (== $rem ()) $acc
     (case (car-atom $rem)
       (((Oblig $vid $r $qs (Clause $hd $body) $qrho)
          (let $acc1
            (if (or (cyclic-consumer:mem $vid $acc)
                    (or (cyclic-consumer:has-invalid-cedge $vid $cedges $inv-vids)
                        (cyclic-consumer:has-invalid-rankdrop $rmap $r $body $inv-rels)))
              (cyclic-consumer:add-uniq $vid $acc)
              $acc)
            (cyclic-consumer:trans-invalid-step $rmap $obligs $cedges $inv-vids $inv-rels (cdr-atom $rem) $acc1)))))))

(= (cyclic-consumer:trans-invalid-fix $rmap $obligs $cedges $cur)
   (let* (($irels (cyclic-consumer:invalid-rels $obligs $cur ()))
          ($next (cyclic-consumer:trans-invalid-step $rmap $obligs $cedges $cur $irels $obligs $cur)))
     (if (== (size-atom $next) (size-atom $cur)) $cur
       (cyclic-consumer:trans-invalid-fix $rmap $obligs $cedges $next))))

(= (cyclic-consumer:filter-reusable $surv $trans-inv)
   (if (== $surv ()) ()
     (let $v (car-atom $surv)
       (if (cyclic-consumer:mem $v $trans-inv)
         (cyclic-consumer:filter-reusable (cdr-atom $surv) $trans-inv)
         (cons-atom $v (cyclic-consumer:filter-reusable (cdr-atom $surv) $trans-inv))))))

; Certified dependency handle: NEVER trusts unverified raw CyclicCert rows or scale 0.
(= (cyclic-consumer:certify-horn-handle $dta $prog $cert)
   (case (cyclic-horn:verify-cyclic-cert $dta $prog $cert)
     (((VerifiedSuccess CyclicCertChecked $nv $ne $sc)
        (CertifiedHornHandle $dta $prog $cert (VerifiedSuccess CyclicCertChecked $nv $ne $sc)))
      ($bad (Refused InvalidBaselineCertificate $bad)))))

; Sound dependency-local revalidation of a Horn certificate from $orig-prog to $new-prog:
;   1. Always verifies $cert against $orig-prog first (refuses scale <= 0, empty/uncovered certs,
;      deleted/redirected edges, malformed DTAs — no forgery via unverified handles!).
;   2. Reports THREE distinct sets honestly:
;        - SurvivingClauseInstances (clauses still present in $new-prog),
;        - ReusableProofVertices (surviving vertices with intact transitive dependency cone),
;        - InvalidatedVertices (direct + transitive).
;   3. Grants LocalRevalidationReused ONLY when all obligation clauses survive AND closure holds on $new-prog.
(= (cyclic-consumer:revalidate-horn-handle (CertifiedHornHandle $dta $orig-prog $cert $orig-v) $new-prog)
   (cyclic-consumer:revalidate-horn-local $dta $orig-prog $new-prog $cert))

(= (cyclic-consumer:revalidate-horn-local $dta $orig-prog $new-prog $cert)
   (case (cyclic-horn:verify-cyclic-cert $dta $orig-prog $cert)
     (((VerifiedSuccess CyclicCertChecked $nv $ne $sc)
        (case $cert
          (((CyclicCert $rmap $scale $pots $obligs $cedges)
             (case (cyclic-consumer:split-obligs-by-prog $new-prog $obligs () ())
               (((ObligSplit $surv $direct-inv)
                  (let* (($trans-inv (cyclic-consumer:trans-invalid-fix $rmap $obligs $cedges $direct-inv))
                         ($reusable (cyclic-consumer:filter-reusable $surv $trans-inv)))
                    (if (not (== $direct-inv ()))
                      (RevisionOutcome
                        (ProofRevokedNotNegated (DirectInvalid $direct-inv) (TransitiveInvalid $trans-inv))
                        (SurvivingClauseInstances (size-atom $surv) $surv)
                        (ReusableProofVertices (size-atom $reusable) $reusable)
                        (InvalidatedVertices (size-atom $trans-inv) $trans-inv))
                      (case (cyclic-horn:verify-closed $dta $new-prog)
                        (((VerifiedSuccess ClosedUnder $ns $np)
                           (RevisionOutcome
                             (VerifiedSuccess LocalRevalidationReused (size-atom $reusable) (size-atom $cedges))
                             (SurvivingClauseInstances (size-atom $surv) $surv)
                             (ReusableProofVertices (size-atom $reusable) $reusable)
                             (InvalidatedVertices 0 ())))
                         ($bad
                           (RevisionOutcome
                             (ProofRevokedNotNegated (ClosureBrokenByAddedClause $bad))
                             (SurvivingClauseInstances (size-atom $surv) $surv)
                             (ReusableProofVertices 0 ())
                             (InvalidatedVertices (size-atom $surv) $surv))))))))))))))
      ($bad (Refused InvalidBaselineCertificate $bad)))))

; ------------------------- clocked-gate-v1.json BTree runner & revision engine

; Exact BTree numeral and box encodings matching clocked-gate-v1.json:
;   0 = Leaf
;   n+1 = (Pair Leaf n)
;   B(g, w) = (Pair (Pair Leaf g) w)
(= (cyclic-consumer:bnum $n)
   (if (<= $n 0) Leaf (Pair Leaf (cyclic-consumer:bnum (- $n 1)))))

(= (cyclic-consumer:box $g $w)
   (Pair (Pair Leaf $g) $w))

(= (cyclic-consumer:pnum $n)
   (if (<= $n 0) PLeaf (PPair PLeaf (cyclic-consumer:pnum (- $n 1)))))

(= (cyclic-consumer:pbox $g $w)
   (PPair (PPair PLeaf $g) $w))

; Clocked-gate v1 transition rules parameterized by reset target $t.
(= (cyclic-consumer:clocked-gate-rules $t)
   ((BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 2) (PVar w))
           (cyclic-consumer:pbox (cyclic-consumer:pnum 0) (PVar w)))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 3) (PVar w))
           (cyclic-consumer:pbox (cyclic-consumer:pnum 10) (PVar w)))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 10) (PVar w))
           (cyclic-consumer:pbox (cyclic-consumer:pnum 3) (PVar w)))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 0) (cyclic-consumer:pnum 6))
           (cyclic-consumer:pbox (cyclic-consumer:pnum $t) (cyclic-consumer:pnum 4)))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 0) (cyclic-consumer:pnum 7))
           (cyclic-consumer:pbox (cyclic-consumer:pnum $t) (cyclic-consumer:pnum 5)))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 0) (cyclic-consumer:pnum 4))
           (cyclic-consumer:pnum 8))
    (BRule (cyclic-consumer:pbox (cyclic-consumer:pnum 0) (cyclic-consumer:pnum 5))
           (cyclic-consumer:pnum 9))))

; Deterministic budgeted run separating:
;   ReachedZero (out0=8), ReachedOne (out1=9),
;   SilentStuck (deadlock / no rule), SilentCycle (loop detected),
;   ExhaustedBudget (unfinished; more fuel may resolve — whereas once Stuck or Cycle,
;   more fuel is not more data).
(= (cyclic-consumer:run-gate-loop $rules $out0 $out1 $x $budget $steps $seen)
   (if (== $x $out0) (GateVerdict ReachedZero zero $steps)
     (if (== $x $out1) (GateVerdict ReachedOne one $steps)
       (if (cyclic-consumer:mem $x $seen) (GateVerdict SilentCycle silent $steps)
         (if (cyclic-horn:spent (- $budget $steps)) (GateVerdict ExhaustedBudget budget $steps $x)
           (case (cyclic-transfer:bstep $rules $x)
             ((Stuck (GateVerdict SilentStuck silent $steps))
              ((Stepped $y)
                (cyclic-consumer:run-gate-loop $rules $out0 $out1 $y $budget (+ $steps 1)
                  (cons-atom $x $seen))))))))))

(= (cyclic-consumer:run-clocked-gate $t $init-tree $budget)
   (cyclic-consumer:run-gate-loop
     (cyclic-consumer:clocked-gate-rules $t)
     (cyclic-consumer:bnum 8)
     (cyclic-consumer:bnum 9)
     $init-tree $budget 0 ()))

; ---------------------------- guarded recursion over function-valued arguments

; Higher-order guarded iterator:
;   $step is a first-class guarded functional (fn k (fn f (fn x ...))) that takes
;   the remaining guard count $k and a function-valued continuation $f : (fn x ...),
;   producing a new first-class function (fn x ...).
;   $base is the guard-0 fallback function (fn x ...).
;   No flattening to first order: closures pass directly as arguments and return values.
(= (cyclic-consumer:guarded-hof $guard $step $base)
   (if (cyclic-horn:spent $guard) $base
     (App (App $step $guard)
       (cyclic-consumer:guarded-hof (- $guard 1) $step $base))))

; Guarded higher-order observer transformer: transforms a first-class observer
; (fn s Bool) through $k guarded modal preimage steps on LTS $lts.
(= (cyclic-consumer:preimage-ex-step $lts $act)
   (fn k (fn f (fn s
     (or (App f s)
         (cyclic-consumer:any-satisfies f (cyclic-mu:lts-succs $lts s $act)))))))

(= (cyclic-consumer:any-satisfies $pred $ss)
   (if (== $ss ()) False
     (if (App $pred (car-atom $ss)) True
       (cyclic-consumer:any-satisfies $pred (cdr-atom $ss)))))

; Guarded k-step existential reachability as a higher-order function value.
(= (cyclic-consumer:guarded-reach-fn $lts $act $base-obs $k)
   (cyclic-consumer:guarded-hof $k (cyclic-consumer:preimage-ex-step $lts $act) $base-obs))
