; cyclic-mu: Higher-order modal mu-calculus, observed transition systems,
; evaluation games, direct Tarski fixed-point reference evaluator, and
; producer-absent receiver verifiers for strategies, progress measures, and
; regular proof graphs.
;
; Native Relay higher-order syntax:
;   Formulas are quoted Relay ABTs with real (fn x ...) binders:
;     (tt), (ff), (obs LABEL), (pred (fn s ...)),
;     (neg PHI), (and PHI PSI), (or PHI PSI),
;     (dia ACT PHI), (box ACT PHI),
;     (mu (fn x BODY)), (nu (fn x BODY))
;   Observers are first-class Relay functions (fn label (fn s ...)).
;   Binder opening uses Relay's native capture-avoiding `ctx` substitution.
;   Every exported name begins with `cyclic-mu:`.

; ------------------------------------------------------------------ list helpers

(= (cyclic-mu:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (cyclic-mu:mem $x (cdr-atom $xs)))))

(= (cyclic-mu:append $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (cyclic-mu:append (cdr-atom $xs) $ys))))

(= (cyclic-mu:add-uniq $x $xs)
   (if (cyclic-mu:mem $x $xs) $xs (cons-atom $x $xs)))

(= (cyclic-mu:union $xs $ys)
   (if (== $xs ()) $ys
     (cyclic-mu:union (cdr-atom $xs) (cyclic-mu:add-uniq (car-atom $xs) $ys))))

(= (cyclic-mu:inter $xs $ys)
   (if (== $xs ()) ()
     (let $h (car-atom $xs)
       (if (cyclic-mu:mem $h $ys)
         (cons-atom $h (cyclic-mu:inter (cdr-atom $xs) $ys))
         (cyclic-mu:inter (cdr-atom $xs) $ys)))))

(= (cyclic-mu:diff $xs $ys)
   (if (== $xs ()) ()
     (let $h (car-atom $xs)
       (if (cyclic-mu:mem $h $ys)
         (cyclic-mu:diff (cdr-atom $xs) $ys)
         (cons-atom $h (cyclic-mu:diff (cdr-atom $xs) $ys))))))

(= (cyclic-mu:subset $xs $ys)
   (if (== $xs ()) True
     (if (cyclic-mu:mem (car-atom $xs) $ys)
       (cyclic-mu:subset (cdr-atom $xs) $ys)
       False)))

(= (cyclic-mu:set-eq $xs $ys)
   (and (cyclic-mu:subset $xs $ys) (cyclic-mu:subset $ys $xs)))

(= (cyclic-mu:assoc $k $pairs)
   (if (== $pairs ()) None
     (let $p (car-atom $pairs)
       (if (== (car-atom $p) $k) (Some (car-atom (cdr-atom $p)))
         (cyclic-mu:assoc $k (cdr-atom $pairs))))))

(= (cyclic-mu:max2 $a $b) (if (< $a $b) $b $a))

(= (cyclic-mu:is-odd $n)
   (if (< $n 2) (== $n 1) (cyclic-mu:is-odd (- $n 2))))

; ------------------------------------------------------- observed LTS operations

; LTS representation: (LTS $states $actions $edges)
; where $edges is a list of (Edge $src $act $dst).
(= (cyclic-mu:lts-states (LTS $ss $as $es)) $ss)
(= (cyclic-mu:lts-actions (LTS $ss $as $es)) $as)
(= (cyclic-mu:lts-edges (LTS $ss $as $es)) $es)

; Well-formedness check for an LTS: every edge endpoint must lie in $ss and every
; action in $as.
(= (cyclic-mu:check-edges-wf $ss $as $es)
   (if (== $es ()) Ok
     (case (car-atom $es)
       (((Edge $u $a $v)
          (if (not (cyclic-mu:mem $u $ss))
            (Refused MalformedLTS UnknownSourceState $u)
            (if (not (cyclic-mu:mem $v $ss))
              (Refused MalformedLTS UnknownTargetState $v)
              (if (not (cyclic-mu:mem $a $as))
                (Refused MalformedLTS UnknownEdgeAction $a)
                (cyclic-mu:check-edges-wf $ss $as (cdr-atom $es))))))
        ($bad (Refused MalformedLTS BadEdge $bad))))))

(= (cyclic-mu:check-lts-wf $lts)
   (case $lts
     (((LTS $ss $as $es)
        (if (== $ss ())
          (Refused MalformedLTS EmptyStateCarrier)
          (cyclic-mu:check-edges-wf $ss $as $es)))
      ($bad (Refused MalformedLTS ExpectedLTS $bad)))))

(= (cyclic-mu:lts-succs-acc $edges $s $a)
   (if (== $edges ()) ()
     (let* (($e (car-atom $edges))
            ($rest (cyclic-mu:lts-succs-acc (cdr-atom $edges) $s $a)))
       (case $e
         (((Edge $u $act $v)
            (if (and (== $u $s) (== $act $a)) (cyclic-mu:add-uniq $v $rest) $rest))
          ($other $rest))))))

(= (cyclic-mu:lts-succs (LTS $ss $as $es) $s $a)
   (cyclic-mu:lts-succs-acc $es $s $a))

(= (cyclic-mu:is-deadlock $lts $s $a)
   (== (cyclic-mu:lts-succs $lts $s $a) ()))

; Stuttering totalization: add (Edge s a s) iff (s, a) is deadlocked.
(= (cyclic-mu:stutter-edges-act $lts $ss $a $acc)
   (if (== $ss ()) $acc
     (let* (($s (car-atom $ss))
            ($acc1 (if (cyclic-mu:is-deadlock $lts $s $a)
                     (cyclic-mu:add-uniq (Edge $s $a $s) $acc)
                     $acc)))
       (cyclic-mu:stutter-edges-act $lts (cdr-atom $ss) $a $acc1))))

(= (cyclic-mu:stutter-edges-all $lts $ss $as $acc)
   (if (== $as ()) $acc
     (cyclic-mu:stutter-edges-all $lts $ss (cdr-atom $as)
       (cyclic-mu:stutter-edges-act $lts $ss (car-atom $as) $acc))))

(= (cyclic-mu:stutter-totalize (LTS $ss $as $es))
   (LTS $ss $as (cyclic-mu:stutter-edges-all (LTS $ss $as $es) $ss $as $es)))

; Helper: build a first-class observer (fn label (fn s ...)) from ((label states) ...)
(= (cyclic-mu:mk-obs $table)
   (fn label (fn s
     (case (cyclic-mu:assoc label $table)
       (((Some $set) (cyclic-mu:mem s $set))
        (None False))))))

; Evaluate an observer (fn label (fn s Bool)) on (label, state)
(= (cyclic-mu:holds $obs $label $s)
   (App (App $obs $label) $s))

; ---------------------------------------- native HOABT binder opening & compiler

; Native capture-avoiding binder opening via Relay's built-in `ctx`.
(= (cyclic-mu:open-binder $lam $val)
   (case $lam
     (((fn u (ctx $body u)) (Opened (ctx $body $val)))
      ((Closure $e (fn u (ctx $body u)) $m) (Opened (ctx $body $val)))
      ($other (NotBinder $other)))))

; Alpha-equivalence is built natively into Relay's `==` on quoted ABTs.
(= (cyclic-mu:alpha-eq $phi1 $phi2) (== $phi1 $phi2))

; Compile a native HO modal mu-calculus formula into a preorder node table:
;   Returns (Compiled $nodes $max-depth) or (CompileError $tag $detail).
; Each node is: (Node $addr $kind $depth $pol)
;   where $kind is one of:
;     (NTruth True|False)
;     (NObs $label)
;     (NPred $fn)
;     (NNeg $child)
;     (NAnd $l $r)
;     (NOr $l $r)
;     (NDia $act $child)
;     (NBox $act $child)
;     (NFix Mu|Nu $depth $child)
;     (NVar $binder-addr $binder-kind $binder-depth)
;
; Dual-probe ingress guard: guarantees NO surface formula can smuggle ANY internal
; constructor (BinderRef, BoundVar, SetConst, Node, NFix, NVar, etc.) even under
; nested binders. Two linear passes using distinct probes (ProbeA, ProbeB) ensure no
; single user-supplied syntax node can impersonate a bound variable.
(= (cyclic-mu:is-internal-head $h)
   (or (== $h BinderRef)
     (or (== $h BoundVar)
       (or (== $h SetConst)
         (or (== $h Node)
           (or (== $h NFix)
             (or (== $h NVar)
               (or (== $h NTruth)
                 (or (== $h NObs)
                   (or (== $h NPred)
                     (or (== $h NNeg)
                       (or (== $h NAnd)
                         (or (== $h NOr)
                           (or (== $h NDia)
                             (or (== $h NBox)
                               (== $h BindEntry))))))))))))))))

(= (cyclic-mu:reject-with $probe $other-probe $phi)
   (if (or (== $phi tt) (or (== $phi ff) (== $phi $probe)))
     Ok
     (if (== $phi $other-probe)
       (CompileError EscapedInternalConstructor $phi)
       (if (not (== (get-metatype $phi) Expression))
         (if (cyclic-mu:is-internal-head $phi)
           (CompileError EscapedInternalConstructor $phi)
           Ok)
         (if (== $phi ())
           (CompileError MalformedFormula ())
           (let $hd (car-atom $phi)
             (if (or (cyclic-mu:is-internal-head $hd) (== $hd $other-probe))
               (CompileError EscapedInternalConstructor $phi)
               (case $hd
                 ((tt (if (== (size-atom $phi) 1) Ok (CompileError BadArity $phi)))
                  (ff (if (== (size-atom $phi) 1) Ok (CompileError BadArity $phi)))
                  (obs (if (== (size-atom $phi) 2) Ok (CompileError BadArity $phi)))
                  (pred (if (== (size-atom $phi) 2) Ok (CompileError BadArity $phi)))
                  (neg
                    (if (== (size-atom $phi) 2)
                      (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 1))
                      (CompileError BadArity $phi)))
                  (and
                    (if (== (size-atom $phi) 3)
                      (case (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 1))
                        ((Ok (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 2)))
                         ($err $err)))
                      (CompileError BadArity $phi)))
                  (or
                    (if (== (size-atom $phi) 3)
                      (case (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 1))
                        ((Ok (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 2)))
                         ($err $err)))
                      (CompileError BadArity $phi)))
                  (dia
                    (if (== (size-atom $phi) 3)
                      (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 2))
                      (CompileError BadArity $phi)))
                  (box
                    (if (== (size-atom $phi) 3)
                      (cyclic-mu:reject-with $probe $other-probe (index-atom $phi 2))
                      (CompileError BadArity $phi)))
                  (mu
                    (if (== (size-atom $phi) 2)
                      (case (cyclic-mu:open-binder (index-atom $phi 1) $probe)
                        (((Opened $body) (cyclic-mu:reject-with $probe $other-probe $body))
                         ($err (CompileError ExpectedBinder $phi))))
                      (CompileError BadArity $phi)))
                  (nu
                    (if (== (size-atom $phi) 2)
                      (case (cyclic-mu:open-binder (index-atom $phi 1) $probe)
                        (((Opened $body) (cyclic-mu:reject-with $probe $other-probe $body))
                         ($err (CompileError ExpectedBinder $phi))))
                      (CompileError BadArity $phi)))
                  ($other (CompileError UnsupportedForm $phi)))))))))))

(= (cyclic-mu:reject-internals $phi)
   (case (cyclic-mu:reject-with InternalProbeA InternalProbeB $phi)
     ((Ok (cyclic-mu:reject-with InternalProbeB InternalProbeA $phi))
      ($err $err))))

; Lexical binder lookup: $lex-env maps $baddr -> (BindInfo $bkind $bdepth $bpol).
; Binder kind, depth, and polarity are ALWAYS reconstructed from lexical scope,
; NEVER read from the syntax term.
(= (cyclic-mu:compile-at $offset $depth $pol $lex-env $phi)
   (if (== $phi tt)
     (CRes ((Node $offset (NTruth True) $depth $pol)) (+ $offset 1) $depth)
     (if (== $phi ff)
       (CRes ((Node $offset (NTruth False) $depth $pol)) (+ $offset 1) $depth)
       (if (not (== (get-metatype $phi) Expression))
         (CompileError UnboundOrAtomicVar $phi)
         (if (== $phi ())
           (CompileError MalformedFormula ())
           (let $hd (car-atom $phi)
             (case $hd
               ((tt
                  (if (== (size-atom $phi) 1)
                    (CRes ((Node $offset (NTruth True) $depth $pol)) (+ $offset 1) $depth)
                    (CompileError BadArity $phi)))
                (ff
                  (if (== (size-atom $phi) 1)
                    (CRes ((Node $offset (NTruth False) $depth $pol)) (+ $offset 1) $depth)
                    (CompileError BadArity $phi)))
                (obs
                  (if (== (size-atom $phi) 2)
                    (CRes ((Node $offset (NObs (index-atom $phi 1)) $depth $pol)) (+ $offset 1) $depth)
                    (CompileError BadArity $phi)))
                (pred
                  (if (== (size-atom $phi) 2)
                    (CRes ((Node $offset (NPred (index-atom $phi 1)) $depth $pol)) (+ $offset 1) $depth)
                    (CompileError BadArity $phi)))
                (BoundVar
                  (if (not (== (size-atom $phi) 2))
                    (CompileError EscapedInternalConstructor $phi)
                    (let $baddr (index-atom $phi 1)
                      (case (cyclic-mu:assoc $baddr $lex-env)
                        ((None (CompileError OutOfScopeBinder $phi))
                         ((Some (BindInfo $bkind $bdepth $bpol))
                           (if (== $pol $bpol)
                             (CRes ((Node $offset (NVar $baddr $bkind $bdepth) $depth $pol)) (+ $offset 1) $depth)
                             (CompileError NonPositiveBinder $phi))))))))
                (BinderRef (CompileError EscapedInternalConstructor $phi))
                (neg
                  (if (not (== (size-atom $phi) 2))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:compile-at (+ $offset 1) $depth (not $pol) $lex-env (index-atom $phi 1))
                      (((CRes $ns $next $md)
                         (CRes (cons-atom (Node $offset (NNeg (+ $offset 1)) $depth $pol) $ns) $next $md))
                       ($err $err)))))
                (and
                  (if (not (== (size-atom $phi) 3))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:compile-at (+ $offset 1) $depth $pol $lex-env (index-atom $phi 1))
                      (((CRes $ns1 $next1 $md1)
                         (case (cyclic-mu:compile-at $next1 $depth $pol $lex-env (index-atom $phi 2))
                           (((CRes $ns2 $next2 $md2)
                              (CRes (cons-atom (Node $offset (NAnd (+ $offset 1) $next1) $depth $pol)
                                               (cyclic-mu:append $ns1 $ns2))
                                    $next2 (cyclic-mu:max2 $md1 $md2)))
                            ($err $err))))
                       ($err $err)))))
                (or
                  (if (not (== (size-atom $phi) 3))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:compile-at (+ $offset 1) $depth $pol $lex-env (index-atom $phi 1))
                      (((CRes $ns1 $next1 $md1)
                         (case (cyclic-mu:compile-at $next1 $depth $pol $lex-env (index-atom $phi 2))
                           (((CRes $ns2 $next2 $md2)
                              (CRes (cons-atom (Node $offset (NOr (+ $offset 1) $next1) $depth $pol)
                                               (cyclic-mu:append $ns1 $ns2))
                                    $next2 (cyclic-mu:max2 $md1 $md2)))
                            ($err $err))))
                       ($err $err)))))
                (dia
                  (if (not (== (size-atom $phi) 3))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:compile-at (+ $offset 1) $depth $pol $lex-env (index-atom $phi 2))
                      (((CRes $ns $next $md)
                         (CRes (cons-atom (Node $offset (NDia (index-atom $phi 1) (+ $offset 1)) $depth $pol) $ns)
                               $next $md))
                       ($err $err)))))
                (box
                  (if (not (== (size-atom $phi) 3))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:compile-at (+ $offset 1) $depth $pol $lex-env (index-atom $phi 2))
                      (((CRes $ns $next $md)
                         (CRes (cons-atom (Node $offset (NBox (index-atom $phi 1) (+ $offset 1)) $depth $pol) $ns)
                               $next $md))
                       ($err $err)))))
                (mu
                  (if (not (== (size-atom $phi) 2))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:open-binder (index-atom $phi 1) (BoundVar $offset))
                      (((Opened $body)
                         (case (cyclic-mu:compile-at (+ $offset 1) (+ $depth 1) $pol
                                 (cons-atom ($offset (BindInfo Mu $depth $pol)) $lex-env) $body)
                           (((CRes $ns $next $md)
                              (CRes (cons-atom (Node $offset (NFix Mu $depth (+ $offset 1)) $depth $pol) $ns)
                                    $next (cyclic-mu:max2 (+ $depth 1) $md)))
                            ($err $err))))
                       ($err (CompileError ExpectedBinder $phi))))))
                (nu
                  (if (not (== (size-atom $phi) 2))
                    (CompileError BadArity $phi)
                    (case (cyclic-mu:open-binder (index-atom $phi 1) (BoundVar $offset))
                      (((Opened $body)
                         (case (cyclic-mu:compile-at (+ $offset 1) (+ $depth 1) $pol
                                 (cons-atom ($offset (BindInfo Nu $depth $pol)) $lex-env) $body)
                           (((CRes $ns $next $md)
                              (CRes (cons-atom (Node $offset (NFix Nu $depth (+ $offset 1)) $depth $pol) $ns)
                                    $next (cyclic-mu:max2 (+ $depth 1) $md)))
                            ($err $err))))
                       ($err (CompileError ExpectedBinder $phi))))))
                ($other (CompileError UnsupportedForm $phi))))))))))

(= (cyclic-mu:compile $phi)
   (case (cyclic-mu:reject-internals $phi)
     ((Ok
        (case (cyclic-mu:compile-at 0 0 True () $phi)
          (((CRes $ns $next $md) (Compiled $ns $md))
           ($err $err))))
      ($err $err))))

; Extract all free observation labels, higher-order pred closures, and actions
; appearing in a compiled formula.
(= (cyclic-mu:nodes-obs-labels $ns $acc)
   (if (== $ns ()) $acc
     (case (car-atom $ns)
       (((Node $a (NObs $lab) $d $p)
          (cyclic-mu:nodes-obs-labels (cdr-atom $ns) (cyclic-mu:add-uniq $lab $acc)))
        ($other (cyclic-mu:nodes-obs-labels (cdr-atom $ns) $acc))))))

(= (cyclic-mu:nodes-preds $ns $acc)
   (if (== $ns ()) $acc
     (case (car-atom $ns)
       (((Node $a (NPred $fn) $d $p)
          (cyclic-mu:nodes-preds (cdr-atom $ns) (cons-atom $fn $acc)))
        ($other (cyclic-mu:nodes-preds (cdr-atom $ns) $acc))))))

(= (cyclic-mu:nodes-actions $ns $acc)
   (if (== $ns ()) $acc
     (case (car-atom $ns)
       (((Node $a (NDia $act $c) $d $p)
          (cyclic-mu:nodes-actions (cdr-atom $ns) (cyclic-mu:add-uniq $act $acc)))
        ((Node $a (NBox $act $c) $d $p)
          (cyclic-mu:nodes-actions (cdr-atom $ns) (cyclic-mu:add-uniq $act $acc)))
        ($other (cyclic-mu:nodes-actions (cdr-atom $ns) $acc))))))

(= (cyclic-mu:formula-obs-labels $phi)
   (case (cyclic-mu:compile $phi)
     (((Compiled $ns $md) (Ok (cyclic-mu:nodes-obs-labels $ns ())))
      ($err $err))))

(= (cyclic-mu:formula-preds $phi)
   (case (cyclic-mu:compile $phi)
     (((Compiled $ns $md) (Ok (cyclic-mu:nodes-preds $ns ())))
      ($err $err))))

(= (cyclic-mu:formula-actions $phi)
   (case (cyclic-mu:compile $phi)
     (((Compiled $ns $md) (Ok (cyclic-mu:nodes-actions $ns ())))
      ($err $err))))

; Classify whether a compiled formula lies in the existential-positive fragment
; (only dia / positive obs/pred/and/or/mu/nu, no box, no neg) or universal-positive fragment.
(= (cyclic-mu:nodes-existential-pos $ns)
   (if (== $ns ()) True
     (case (car-atom $ns)
       (((Node $a (NNeg $c) $d $p) False)
        ((Node $a (NBox $act $c) $d $p) False)
        ($other (cyclic-mu:nodes-existential-pos (cdr-atom $ns)))))))

(= (cyclic-mu:nodes-universal-pos $ns)
   (if (== $ns ()) True
     (case (car-atom $ns)
       (((Node $a (NNeg $c) $d $p) False)
        ((Node $a (NDia $act $c) $d $p) False)
        ($other (cyclic-mu:nodes-universal-pos (cdr-atom $ns)))))))

(= (cyclic-mu:formula-polarity-fragment $phi)
   (case (cyclic-mu:compile $phi)
     (((Compiled $ns $md)
        (if (and (cyclic-mu:nodes-existential-pos $ns) (cyclic-mu:nodes-universal-pos $ns))
          (Fragment PositivePropositional)
          (if (cyclic-mu:nodes-existential-pos $ns)
            (Fragment ExistentialPositive)
            (if (cyclic-mu:nodes-universal-pos $ns)
              (Fragment UniversalPositive)
              (Fragment FullMuCalculus)))))
      ($err $err))))

; Compute exact lexical subtree end for every binder node (for cross-branch forgery check)
(= (cyclic-mu:node-at $nodes $addr)
   (if (and (>= $addr 0) (< $addr (size-atom $nodes)))
     (Some (index-atom $nodes $addr))
     None))

; -------------------------------------- evaluation-game owner, edges, priority

(= (cyclic-mu:eff-kind $kind $pol)
   (if $pol $kind (if (== $kind Mu) Nu Mu)))

; Priority convention: maximum-priority-even, reverse lexical depth.
;   Effective least (Mu,True) or (Nu,False): 2*(maxDepth - 1 - bdepth) + 1 (ODD)
;   Effective greatest (Nu,True) or (Mu,False): 2*(maxDepth - 1 - bdepth) + 2 (even)
(= (cyclic-mu:binder-priority $max-depth $kind $bdepth $pol)
   (let $rev (- (- $max-depth 1) $bdepth)
     (if (== (cyclic-mu:eff-kind $kind $pol) Mu)
       (+ (* 2 $rev) 1)
       (+ (* 2 $rev) 2))))

(= (cyclic-mu:owner (Compiled $nodes $md) (Pos $s $addr $pol))
   (case (cyclic-mu:node-at $nodes $addr)
     (((Some (Node $a $body $d $np))
        (case $body
          (((NAnd $l $r) (if $pol Falsifier Verifier))
           ((NOr $l $r) (if $pol Verifier Falsifier))
           ((NDia $act $c) (if $pol Verifier Falsifier))
           ((NBox $act $c) (if $pol Falsifier Verifier))
           ($other Verifier))))
      (None Verifier))))

(= (cyclic-mu:priority (Compiled $nodes $md) $lts $obs (Pos $s $addr $pol))
   (case (cyclic-mu:node-at $nodes $addr)
     (((Some (Node $a $body $d $np))
        (case $body
          (((NTruth $v) (if (== $v $pol) 0 1))
           ((NObs $lab) (if (== (cyclic-mu:holds $obs $lab $s) $pol) 0 1))
           ((NPred $fn) (if (== (App $fn $s) $pol) 0 1))
           ((NDia $act $c)
              (if (cyclic-mu:is-deadlock $lts $s $act)
                (if $pol 1 0)
                0))
           ((NBox $act $c)
              (if (cyclic-mu:is-deadlock $lts $s $act)
                (if $pol 0 1)
                0))
           ((NVar $baddr $bkind $bdepth)
              (cyclic-mu:binder-priority $md $bkind $bdepth $pol))
           ($other 0))))
      (None 1))))

(= (cyclic-mu:map-pos $ss $addr $pol)
   (if (== $ss ()) ()
     (cons-atom (Pos (car-atom $ss) $addr $pol)
       (cyclic-mu:map-pos (cdr-atom $ss) $addr $pol))))

(= (cyclic-mu:successors (Compiled $nodes $md) $lts (Pos $s $addr $pol))
   (case (cyclic-mu:node-at $nodes $addr)
     (((Some (Node $a $body $d $np))
        (case $body
          (((NTruth $v) ((Pos $s $addr $pol)))
           ((NObs $lab) ((Pos $s $addr $pol)))
           ((NPred $fn) ((Pos $s $addr $pol)))
           ((NNeg $c) ((Pos $s $c (not $pol))))
           ((NAnd $l $r) ((Pos $s $l $pol) (Pos $s $r $pol)))
           ((NOr $l $r) ((Pos $s $l $pol) (Pos $s $r $pol)))
           ((NDia $act $c)
              (let $nexts (cyclic-mu:lts-succs $lts $s $act)
                (if (== $nexts ()) ((Pos $s $addr $pol))
                  (cyclic-mu:map-pos $nexts $c $pol))))
           ((NBox $act $c)
              (let $nexts (cyclic-mu:lts-succs $lts $s $act)
                (if (== $nexts ()) ((Pos $s $addr $pol))
                  (cyclic-mu:map-pos $nexts $c $pol))))
           ((NFix $k $bd $c) ((Pos $s $c $pol)))
           ((NVar $baddr $bk $bd) ((Pos $s $baddr $pol))))))
      (None ()))))

; ----------------- independent reference solver: direct Tarski fixed-point eval

(= (cyclic-mu:tarski-dia $lts $ss $act $target-set)
   (if (== $ss ()) ()
     (let* (($s (car-atom $ss))
            ($rest (cyclic-mu:tarski-dia $lts (cdr-atom $ss) $act $target-set)))
       (if (not (== (cyclic-mu:inter (cyclic-mu:lts-succs $lts $s $act) $target-set) ()))
         (cons-atom $s $rest)
         $rest))))

(= (cyclic-mu:tarski-box $lts $ss $act $target-set)
   (if (== $ss ()) ()
     (let* (($s (car-atom $ss))
            ($rest (cyclic-mu:tarski-box $lts (cdr-atom $ss) $act $target-set)))
       (if (cyclic-mu:subset (cyclic-mu:lts-succs $lts $s $act) $target-set)
         (cons-atom $s $rest)
         $rest))))

(= (cyclic-mu:tarski-filter-obs $obs $lab $ss)
   (if (== $ss ()) ()
     (let* (($s (car-atom $ss))
            ($rest (cyclic-mu:tarski-filter-obs $obs $lab (cdr-atom $ss))))
       (if (cyclic-mu:holds $obs $lab $s) (cons-atom $s $rest) $rest))))

(= (cyclic-mu:tarski-filter-pred $fn $ss)
   (if (== $ss ()) ()
     (let* (($s (car-atom $ss))
            ($rest (cyclic-mu:tarski-filter-pred $fn (cdr-atom $ss))))
       (if (App $fn $s) (cons-atom $s $rest) $rest))))

(= (cyclic-mu:tarski-iter $lts $obs $lam $cur $fuel)
   (if (<= $fuel 0) (TarskiOk $cur)
     (case (cyclic-mu:open-binder $lam (SetConst $cur))
       (((Opened $body)
          (case (cyclic-mu:tarski-step $lts $obs $body)
            (((TarskiOk $next)
               (if (cyclic-mu:set-eq $cur $next)
                 (TarskiOk $cur)
                 (cyclic-mu:tarski-iter $lts $obs $lam $next (- $fuel 1))))
             ($err $err))))
        ($err (TarskiError ExpectedBinder $lam))))))

(= (cyclic-mu:tarski-step $lts $obs $phi)
   (let $all (cyclic-mu:lts-states $lts)
     (if (== $phi tt)
       (TarskiOk $all)
       (if (== $phi ff)
         (TarskiOk ())
         (if (not (== (get-metatype $phi) Expression))
           (TarskiError UnboundVar $phi)
           (let $hd (car-atom $phi)
         (case $hd
           ((tt (TarskiOk $all))
            (ff (TarskiOk ()))
            (SetConst (TarskiOk (index-atom $phi 1)))
            (obs (TarskiOk (cyclic-mu:tarski-filter-obs $obs (index-atom $phi 1) $all)))
            (pred (TarskiOk (cyclic-mu:tarski-filter-pred (index-atom $phi 1) $all)))
            (neg
              (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 1))
                (((TarskiOk $s1) (TarskiOk (cyclic-mu:diff $all $s1)))
                 ($err $err))))
            (and
              (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 1))
                (((TarskiOk $s1)
                   (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 2))
                     (((TarskiOk $s2) (TarskiOk (cyclic-mu:inter $s1 $s2)))
                      ($err $err))))
                 ($err $err))))
            (or
              (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 1))
                (((TarskiOk $s1)
                   (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 2))
                     (((TarskiOk $s2) (TarskiOk (cyclic-mu:union $s1 $s2)))
                      ($err $err))))
                 ($err $err))))
            (dia
              (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 2))
                (((TarskiOk $s1) (TarskiOk (cyclic-mu:tarski-dia $lts $all (index-atom $phi 1) $s1)))
                 ($err $err))))
            (box
              (case (cyclic-mu:tarski-step $lts $obs (index-atom $phi 2))
                (((TarskiOk $s1) (TarskiOk (cyclic-mu:tarski-box $lts $all (index-atom $phi 1) $s1)))
                 ($err $err))))
            (mu
              (cyclic-mu:tarski-iter $lts $obs (index-atom $phi 1) () (+ (size-atom $all) 1)))
            (nu
              (cyclic-mu:tarski-iter $lts $obs (index-atom $phi 1) $all (+ (size-atom $all) 1)))
            ($other (TarskiError UnsupportedForm $phi))))))))))

; Top-level direct Tarski evaluator: checks LTS well-formedness and compile/positivity first.
(= (cyclic-mu:tarski-eval $lts $obs $phi)
   (case (cyclic-mu:check-lts-wf $lts)
     ((Ok
        (case (cyclic-mu:compile $phi)
          (((Compiled $ns $md) (cyclic-mu:tarski-step $lts $obs $phi))
           ($err (TarskiError CompileRejected $err)))))
      ($bad (TarskiError InvalidLTS $bad)))))

(= (cyclic-mu:tarski-holds $lts $obs $phi $s)
   (case (cyclic-mu:check-lts-wf $lts)
     ((Ok
        (if (not (cyclic-mu:mem $s (cyclic-mu:lts-states $lts)))
          (Refused UnknownStartState $s)
          (case (cyclic-mu:tarski-eval $lts $obs $phi)
            (((TarskiOk $win) (if (cyclic-mu:mem $s $win) True False))
             ($err $err)))))
      ($bad $bad))))

; ----------------------------------- receiver-side independent parity verifiers

; Controlled successors of $u under strategy (Strategy $conv $active $choices):
;   At Verifier: singleton list of chosen move (if present).
;   At Falsifier: all legal game successors (opponent retains every move).
(= (cyclic-mu:ctrl-succs $comp $lts $choices $u)
   (if (== (cyclic-mu:owner $comp $u) Verifier)
     (case (cyclic-mu:assoc $u $choices)
       (((Some $v) ($v))
        (None ())))
     (cyclic-mu:successors $comp $lts $u)))

; Check local closure for every position in $todo (checking every opponent move).
(= (cyclic-mu:check-local-list $comp $lts $active $choices $todo)
   (if (== $todo ()) Ok
     (let* (($u (car-atom $todo))
            ($legal (cyclic-mu:successors $comp $lts $u)))
       (if (== (cyclic-mu:owner $comp $u) Verifier)
         (case (cyclic-mu:assoc $u $choices)
           ((None (Refused MissingVerifierChoice $u))
            ((Some $v)
              (if (not (cyclic-mu:mem $v $legal))
                (Refused IllegalVerifierMove $u $v)
                (if (not (cyclic-mu:mem $v $active))
                  (Refused UnclosedVerifierTarget $u $v)
                  (cyclic-mu:check-local-list $comp $lts $active $choices (cdr-atom $todo)))))))
         ; Falsifier: must have at least one edge and every legal edge must stay in $active.
         (if (== $legal ())
           (Refused DeadFalsifierPosition $u)
           (if (not (cyclic-mu:subset $legal $active))
             (Refused MissingAdversaryEdge $u (cyclic-mu:diff $legal $active))
             (cyclic-mu:check-local-list $comp $lts $active $choices (cdr-atom $todo))))))))

; Compute root-reachable controlled set (BFS/fixed-point)
(= (cyclic-mu:expand-reach $comp $lts $choices $frontier $seen)
   (if (== $frontier ()) $seen
     (let* (($u (car-atom $frontier))
            ($succs (cyclic-mu:ctrl-succs $comp $lts $choices $u))
            ($fresh (cyclic-mu:diff $succs $seen))
            ($seen1 (cyclic-mu:union $fresh $seen))
            ($front1 (cyclic-mu:append (cdr-atom $frontier) $fresh)))
       (cyclic-mu:expand-reach $comp $lts $choices $front1 $seen1))))

(= (cyclic-mu:reachable-ctrl $comp $lts $choices $root)
   (cyclic-mu:expand-reach $comp $lts $choices ($root) ($root)))

; Threshold-bounded reachability (staying at priority <= $thresh within $active)
(= (cyclic-mu:filter-le-prio $comp $lts $obs $active $thresh $xs)
   (if (== $xs ()) ()
     (let* (($v (car-atom $xs))
            ($rest (cyclic-mu:filter-le-prio $comp $lts $obs $active $thresh (cdr-atom $xs))))
       (if (and (cyclic-mu:mem $v $active) (<= (cyclic-mu:priority $comp $lts $obs $v) $thresh))
         (cons-atom $v $rest)
         $rest))))

(= (cyclic-mu:expand-thresh $comp $lts $obs $active $choices $thresh $frontier $seen)
   (if (== $frontier ()) $seen
     (let* (($u (car-atom $frontier))
            ($succs (cyclic-mu:filter-le-prio $comp $lts $obs $active $thresh
                      (cyclic-mu:ctrl-succs $comp $lts $choices $u)))
            ($fresh (cyclic-mu:diff $succs $seen))
            ($seen1 (cyclic-mu:union $fresh $seen))
            ($front1 (cyclic-mu:append (cdr-atom $frontier) $fresh)))
       (cyclic-mu:expand-thresh $comp $lts $obs $active $choices $thresh $front1 $seen1))))

; Check NoOddThresholdReturn across all odd-priority active vertices.
(= (cyclic-mu:check-odd-succs $comp $lts $obs $active $choices $t $u $succs)
   (if (== $succs ()) Ok
     (let* (($v (car-atom $succs))
            ($pv (cyclic-mu:priority $comp $lts $obs $v)))
       (if (<= $pv $t)
         (let $reach (cyclic-mu:expand-thresh $comp $lts $obs $active $choices $t ($v) ($v))
           (if (cyclic-mu:mem $u $reach)
             (Refused OddPriorityCycle $t $u $v)
             (cyclic-mu:check-odd-succs $comp $lts $obs $active $choices $t $u (cdr-atom $succs))))
         (cyclic-mu:check-odd-succs $comp $lts $obs $active $choices $t $u (cdr-atom $succs))))))

(= (cyclic-mu:check-no-odd-return $comp $lts $obs $active $choices $todo)
   (if (== $todo ()) Ok
     (let* (($u (car-atom $todo))
            ($pu (cyclic-mu:priority $comp $lts $obs $u)))
       (if (cyclic-mu:is-odd $pu)
         (case (cyclic-mu:check-odd-succs $comp $lts $obs $active $choices $pu $u
                 (cyclic-mu:ctrl-succs $comp $lts $choices $u))
           ((Ok (cyclic-mu:check-no-odd-return $comp $lts $obs $active $choices (cdr-atom $todo)))
            ($bad $bad)))
         (cyclic-mu:check-no-odd-return $comp $lts $obs $active $choices (cdr-atom $todo))))))

; Independent receiver verification of a strategy.
;   $strict-reach = True rejects unreachable active decorations.
(= (cyclic-mu:verify-strategy-mode $lts $obs $phi $start $pol $strat $strict-reach)
   (case (cyclic-mu:check-lts-wf $lts)
     ((Ok
        (if (not (cyclic-mu:mem $start (cyclic-mu:lts-states $lts)))
          (Refused UnknownStartState $start)
          (case (cyclic-mu:compile $phi)
            (((CompileError $tag $det) (UnsupportedInput (CompileError $tag $det)))
             ((Compiled $ns $md)
               (let $comp (Compiled $ns $md)
                 (case $strat
                   (((Strategy $conv $active $choices)
                      (if (not (== $conv MaxEven))
                        (Refused WrongParityConvention $conv)
                        (let $root (Pos $start 0 $pol)
                          (if (not (cyclic-mu:mem $root $active))
                            (Refused RootNotActive $root)
                            (case (cyclic-mu:check-local-list $comp $lts $active $choices $active)
                              ((Ok
                                 (let* (($reach (cyclic-mu:reachable-ctrl $comp $lts $choices $root))
                                        ($extra (cyclic-mu:diff $active $reach)))
                                   (if (and $strict-reach (not (== $extra ())))
                                     (Refused UnreachableDecoration $extra)
                                     (case (cyclic-mu:check-no-odd-return $comp $lts $obs $reach $choices $reach)
                                       ((Ok (VerifiedSuccess StrategyChecked $root (size-atom $reach)))
                                        ($bad $bad))))))
                               ($bad $bad)))))))
                    ($other (MalformedEvidence ExpectedStrategy $other))))))))))
      ($bad $bad))))

(= (cyclic-mu:verify-strategy $lts $obs $phi $start $strat)
   (cyclic-mu:verify-strategy-mode $lts $obs $phi $start True $strat True))

(= (cyclic-mu:verify-disproof-strategy $lts $obs $phi $start $strat)
   (case (cyclic-mu:verify-strategy-mode $lts $obs $phi $start False $strat True)
     (((VerifiedSuccess StrategyChecked $root $sz) (CheckedDisproof DualStrategyChecked $root $sz))
      ($other $other))))

; Receiver verification of an explicit ProgressMeasure (Measure (((t pos) rank) ...))
(= (cyclic-mu:collect-odd-prios $comp $lts $obs $xs $acc)
   (if (== $xs ()) $acc
     (let* (($p (cyclic-mu:priority $comp $lts $obs (car-atom $xs)))
            ($acc1 (if (cyclic-mu:is-odd $p) (cyclic-mu:add-uniq $p $acc) $acc)))
       (cyclic-mu:collect-odd-prios $comp $lts $obs (cdr-atom $xs) $acc1))))

(= (cyclic-mu:check-measure-edges $comp $lts $obs $t $ranks $u $succs)
   (if (== $succs ()) Ok
     (let* (($v (car-atom $succs))
            ($pu (cyclic-mu:priority $comp $lts $obs $u))
            ($pv (cyclic-mu:priority $comp $lts $obs $v)))
       (if (and (<= $pu $t) (<= $pv $t))
         (case (cyclic-mu:assoc ($t $u) $ranks)
           ((None (Refused MissingMeasureRank $t $u))
            ((Some $ru)
              (case (cyclic-mu:assoc ($t $v) $ranks)
                ((None (Refused MissingMeasureRank $t $v))
                 ((Some $rv)
                   (if (or (< $ru 0) (< $rv 0))
                     (Refused NegativeMeasureRank $t $u $v)
                     (if (== $pu $t)
                       (if (< $rv $ru)
                         (cyclic-mu:check-measure-edges $comp $lts $obs $t $ranks $u (cdr-atom $succs))
                         (Refused MeasureNotStrictlyDecreasing $t $u $v $ru $rv))
                       (if (<= $rv $ru)
                         (cyclic-mu:check-measure-edges $comp $lts $obs $t $ranks $u (cdr-atom $succs))
                         (Refused MeasureIncreased $t $u $v $ru $rv))))))))))
         (cyclic-mu:check-measure-edges $comp $lts $obs $t $ranks $u (cdr-atom $succs))))))

(= (cyclic-mu:check-measure-at-t $comp $lts $obs $choices $t $ranks $todo)
   (if (== $todo ()) Ok
     (let $u (car-atom $todo)
       (case (cyclic-mu:check-measure-edges $comp $lts $obs $t $ranks $u
               (cyclic-mu:ctrl-succs $comp $lts $choices $u))
         ((Ok (cyclic-mu:check-measure-at-t $comp $lts $obs $choices $t $ranks (cdr-atom $todo)))
          ($bad $bad))))))

(= (cyclic-mu:check-measure-all $comp $lts $obs $active $choices $ranks $odds)
   (if (== $odds ()) Ok
     (case (cyclic-mu:check-measure-at-t $comp $lts $obs $choices (car-atom $odds) $ranks $active)
       ((Ok (cyclic-mu:check-measure-all $comp $lts $obs $active $choices $ranks (cdr-atom $odds)))
        ($bad $bad)))))

(= (cyclic-mu:verify-measure $lts $obs $phi $start $strat $measure)
   (case (cyclic-mu:check-lts-wf $lts)
     ((Ok
        (if (not (cyclic-mu:mem $start (cyclic-mu:lts-states $lts)))
          (Refused UnknownStartState $start)
          (case (cyclic-mu:compile $phi)
            (((CompileError $tag $det) (UnsupportedInput (CompileError $tag $det)))
             ((Compiled $ns $md)
               (let $comp (Compiled $ns $md)
                 (case $strat
                   (((Strategy $conv $active $choices)
                      (if (not (== $conv MaxEven))
                        (Refused WrongParityConvention $conv)
                        (let $root (Pos $start 0 True)
                          (if (not (cyclic-mu:mem $root $active))
                            (Refused RootNotActive $root)
                            (case (cyclic-mu:check-local-list $comp $lts $active $choices $active)
                              ((Ok
                                 (let* (($reach (cyclic-mu:reachable-ctrl $comp $lts $choices $root))
                                        ($extra (cyclic-mu:diff $active $reach)))
                                   (if (not (== $extra ()))
                                     (Refused UnreachableDecoration $extra)
                                     (case $measure
                                       (((Measure $ranks)
                                          (let $odds (cyclic-mu:collect-odd-prios $comp $lts $obs $reach ())
                                            (case (cyclic-mu:check-measure-all $comp $lts $obs $reach $choices $ranks $odds)
                                              ((Ok (VerifiedSuccess ProgressMeasureChecked $root (size-atom $reach) (size-atom $odds)))
                                               ($bad $bad)))))
                                        ($other (MalformedEvidence ExpectedMeasure $other)))))))
                               ($bad $bad)))))))
                    ($other (MalformedEvidence ExpectedStrategy $other))))))))))
      ($bad $bad))))

; ---------------- regular proof-graph verifier (catches forged cross-branch back-links & holes)

; Validate every declared back-link (BackLink (Pos $s $from $pol) (Pos $s2 $to $pol2))
; against BOTH the compiled lexical binder table AND the reachable set $reach.
(= (cyclic-mu:check-backlinks $nodes $reach $bls)
   (if (== $bls ()) Ok
     (case (car-atom $bls)
       (((BackLink (Pos $s1 $from $p1) (Pos $s2 $to $p2))
          (if (not (cyclic-mu:mem (Pos $s1 $from $p1) $reach))
            (Refused UnreachableBackLink (Pos $s1 $from $p1) (Pos $s2 $to $p2))
            (case (cyclic-mu:node-at $nodes $from)
              (((Some (Node $a (NVar $baddr $bk $bd) $d $np))
                 (if (and (== $baddr $to) (and (== $s1 $s2) (== $p1 $p2)))
                   (cyclic-mu:check-backlinks $nodes $reach (cdr-atom $bls))
                   (Refused ForgedCrossBranchBackLink (Pos $s1 $from $p1) (Pos $s2 $to $p2) (ExpectedBinder $baddr))))
               ($other (Refused ForgedCrossBranchBackLink (Pos $s1 $from $p1) (Pos $s2 $to $p2) NotAVariableNode))))))
        ($bad (MalformedEvidence BadBackLink $bad))))))

; Check every declared hole in a partial graph is well-typed and reachable from active
; obligations (either in $active or a legal game successor of an active position).
(= (cyclic-mu:any-active-reaches $comp $lts $active $hpos)
   (if (== $active ()) False
     (if (cyclic-mu:mem $hpos (cyclic-mu:successors $comp $lts (car-atom $active)))
       True
       (cyclic-mu:any-active-reaches $comp $lts (cdr-atom $active) $hpos))))

(= (cyclic-mu:check-holes $comp $lts $nodes $active $holes)
   (if (== $holes ()) Ok
     (case (car-atom $holes)
       (((Hole (Pos $hs $ha $hp) $hty)
          (if (not (cyclic-mu:mem $hs (cyclic-mu:lts-states $lts)))
            (Refused InvalidHole UnknownState (Pos $hs $ha $hp))
            (case (cyclic-mu:node-at $nodes $ha)
              ((None (Refused InvalidHole BadNodeAddress (Pos $hs $ha $hp)))
               ((Some $nd)
                 (if (or (cyclic-mu:mem (Pos $hs $ha $hp) $active)
                         (cyclic-mu:any-active-reaches $comp $lts $active (Pos $hs $ha $hp)))
                   (cyclic-mu:check-holes $comp $lts $nodes $active (cdr-atom $holes))
                   (Refused InvalidHole UnreachableHole (Pos $hs $ha $hp))))))))
        ($bad (MalformedEvidence BadHole $bad))))))

(= (cyclic-mu:verify-proof-graph $lts $obs $phi $start $pgraph)
   (case (cyclic-mu:check-lts-wf $lts)
     ((Ok
        (if (not (cyclic-mu:mem $start (cyclic-mu:lts-states $lts)))
          (Refused UnknownStartState $start)
          (case (cyclic-mu:compile $phi)
            (((CompileError $tag $det) (UnsupportedInput (CompileError $tag $det)))
             ((Compiled $ns $md)
               (let $comp (Compiled $ns $md)
                 (case $pgraph
                   (((ProofGraph $conv $root $active $choices $backlinks $holes)
                      (if (not (== $conv MaxEven))
                        (Refused WrongParityConvention $conv)
                        (if (not (== $root (Pos $start 0 True)))
                          (Refused MismatchedQuestion $root (Pos $start 0 True))
                          (if (not (cyclic-mu:mem $root $active))
                            (Refused RootNotActive $root)
                            (if (not (== $holes ()))
                              (case (cyclic-mu:check-holes $comp $lts $ns $active $holes)
                                ((Ok (PartialGraph (Holes $holes) (Root $root) (Nodes (size-atom $active))))
                                 ($bad $bad)))
                              (case (cyclic-mu:verify-strategy $lts $obs $phi $start
                                      (Strategy $conv $active $choices))
                                (((VerifiedSuccess StrategyChecked $vr $vsz)
                                   (let $reach (cyclic-mu:reachable-ctrl $comp $lts $choices $root)
                                     (case (cyclic-mu:check-backlinks $ns $reach $backlinks)
                                       ((Ok (VerifiedSuccess StrategyChecked $vr $vsz))
                                        ($bad $bad)))))
                                 ($bad $bad))))))))
                    ($other (MalformedEvidence ExpectedProofGraph $other))))))))))
      ($bad $bad))))

; --------------------------- context-bound receiver envelope verification

; Receiver names EVERY semantic binding including $start:
;   Context:  (Ctx $sem $lts-id $phi $obs-id $mod-digest $scope $start)
;   Envelope: (Envelope $sem $lts-id $phi $obs-id $mod-digest $scope $start $pgraph)
(= (cyclic-mu:verify-envelope $lts $obs
     (Ctx $sem $lts-id $phi $obs-id $mod-dig $scope $start)
     (Envelope $e-sem $e-lts $e-phi $e-obs $e-dig $e-scope $e-start $pgraph))
   (if (not (== $e-dig $mod-dig))
     (StaleEvidence StaleImportDigest $e-dig $mod-dig)
     (if (not (== $e-sem $sem))
       (Refused SemanticsMismatch $e-sem $sem)
       (if (not (== $e-lts $lts-id))
         (StaleEvidence LTSMismatch $e-lts $lts-id)
         (if (not (== $e-obs $obs-id))
           (StaleEvidence ObserverMismatch $e-obs $obs-id)
           (if (not (== $e-scope $scope))
             (Refused BranchScopeMismatch $e-scope $scope)
             (if (not (== $e-start $start))
               (Refused StartStateMismatch $e-start $start)
               (if (not (cyclic-mu:alpha-eq $e-phi $phi))
                 (Refused MismatchedQuestion $e-phi $phi)
                 (cyclic-mu:verify-proof-graph $lts $obs $phi $start $pgraph)))))))))
