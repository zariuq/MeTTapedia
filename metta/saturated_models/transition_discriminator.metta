;; Two transition systems:
;; 1. Request-Handler with alias equality, conditional dispatch, deadlock, unbounded delay,
;;    unfair starvation, weak-fairness eventuality, and priority-preemption permission break.
;; 2. Independent Second Instance: 3-Node Token-Ring Arbiter.

;; Request-ID equality coalescing retry tags: (req chan retryTag)
(= (req-eq (req $c1 $t1) (req $c2 $t2)) (== $c1 $c2))

;; Handler state: (hs p0 p1 ready countdown lastServed)
(= (hs-pending (req 0 $t) (hs $p0 $p1 $r $cd $ls)) $p0)
(= (hs-pending (req 1 $t) (hs $p0 $p1 $r $cd $ls)) $p1)
(= (hs-answered (req $c $t) (hs $p0 $p1 $r $cd $ls)) (== $ls (some $c)))

;; Single transition step under policy ($allowRefill0, $prioPreempt):
(= (hs-step $allowRefill $prio (hs $p0 $p1 $r $cd $ls) tick)
   (if (and $r (> $cd 0))
       (ok (hs $p0 $p1 $r (- $cd 1) none))
       disabled))
(= (hs-step $allowRefill $prio (hs $p0 $p1 $r $cd $ls) serve0)
   (if (and $r (and (== $cd 0) $p0))
       (ok (hs False $p1 $r 0 (some 0)))
       disabled))
(= (hs-step $allowRefill $prio (hs $p0 $p1 $r $cd $ls) serve1)
   (if (and $r (and (== $cd 0) (and $p1 (or (not $prio) (not $p0)))))
       (ok (hs $p0 False $r 0 (some 1)))
       disabled))
(= (hs-step $allowRefill $prio (hs $p0 $p1 $r $cd $ls) arrive0)
   (if (and $allowRefill (and $r (and (== $cd 0) (not $p0))))
       (ok (hs True $p1 $r 0 none))
       disabled))
(= (hs-step $allowRefill $prio (hs $p0 $p1 $r $cd $ls) idle)
   (if (or (not $r) (and (== $cd 0) (and (not $p0) (not $p1))))
       (ok (hs $p0 $p1 $r $cd none))
       disabled))

;; Check countdown delay: starting with countdown = $k, request (req 0 99) is answered at step $k+1
(= (run-countdown $k $st $steps)
   (if (hs-answered (req 0 99) $st)
       $steps
       (if (== $steps 100)
           timeout
           (let $act (if (> $k 0) tick serve0)
             (let (ok $nst) (hs-step False False $st $act)
               (run-countdown (- $k 1) $nst (+ $steps 1)))))))

;; Check serve1 enabledness at even vs odd states of starvation cycle:
(= (starve-even) (hs True True True 0 none))
(= (starve-odd)  (hs False True True 0 (some 0)))

(= (is-ok (ok $x)) True)
(= (is-ok disabled) False)

;; --- Independent Second Instance: 3-Node Token-Ring Arbiter ---
;; State: (rs token w0 w1 w2 granted)
(= (rs-waiting 0 (rs $tok $w0 $w1 $w2 $g)) $w0)
(= (rs-waiting 1 (rs $tok $w0 $w1 $w2 $g)) $w1)
(= (rs-waiting 2 (rs $tok $w0 $w1 $w2 $g)) $w2)

(= (rs-clear 0 (rs $tok $w0 $w1 $w2 $g)) (rs $tok False $w1 $w2 (some 0)))
(= (rs-clear 1 (rs $tok $w0 $w1 $w2 $g)) (rs $tok $w0 False $w2 (some 1)))
(= (rs-clear 2 (rs $tok $w0 $w1 $w2 $g)) (rs $tok $w0 $w1 False (some 2)))

(= (rs-next-tok 0) 1)
(= (rs-next-tok 1) 2)
(= (rs-next-tok 2) 0)

(= (rs-rr-step (rs $tok $w0 $w1 $w2 $g))
   (if (rs-waiting $tok (rs $tok $w0 $w1 $w2 $g))
       (rs-clear $tok (rs $tok $w0 $w1 $w2 $g))
       (rs (rs-next-tok $tok) $w0 $w1 $w2 none)))

(= (rs-find-grant $node $st $step $max)
   (let (rs $tok $w0 $w1 $w2 $g) $st
     (if (== $g (some $node))
         $step
         (if (>= $step $max)
             never
             (rs-find-grant $node (rs-rr-step $st) (+ $step 1) $max)))))

;; --- Execute All 6 Discriminator Checks ---
!(println! (alias-coalescing-ok (req-eq (req 0 1) (req 0 42))))
!(println! (sep1-deadlock-serve0-disabled
   (not (is-ok (hs-step False False (hs True False False 0 none) serve0)))))
!(println! (sep2-unbounded-delay-steps
   (list (run-countdown 0 (hs True False True 0 none) 0)
         (run-countdown 3 (hs True False True 3 none) 0)
         (run-countdown 10 (hs True False True 10 none) 0))))
!(println! (sep3-base-serve1-always-enabled-on-starve-cycle
   (and (is-ok (hs-step True False (starve-even) serve1))
        (is-ok (hs-step True False (starve-odd) serve1)))))
!(println! (sep5-prio-preempt-disables-serve1-at-even-breaks-weak-fairness
   (and (not (is-ok (hs-step True True (starve-even) serve1)))
        (is-ok (hs-step True True (starve-odd) serve1)))))
!(println! (instance2-token-ring-grants
   (list (rs-find-grant 0 (rs 0 True True True none) 0 10)
         (rs-find-grant 1 (rs 0 True True True none) 0 10)
         (rs-find-grant 2 (rs 0 True True True none) 0 10))))
