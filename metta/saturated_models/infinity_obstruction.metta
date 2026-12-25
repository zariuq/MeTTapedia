; verifier for definable infinity obstructions
; (certifying "no finite model exists", strictly separate from "an infinite model exists").
;
; Mirrors Mettapedia/Logic/SaturatedModels/InfinityObstruction.lean.
; Each clause is alpha-normalized locally (first-appearance variable numbering V0, V1, ...)
; so obstruction checking is invariant under arbitrary clause-local variable renaming
; (X/Y/Z vs X0/X1/X2 vs A/B/C) while still rejecting collapsed variables (e.g. pair(X, X)).

(= (obs:assoc $k $alist)
   (if (== $alist ()) None
       (let (($ak $av) $rest) (decons-atom $alist)
         (if (== $ak $k) (Some $av) (obs:assoc $k $rest)))))

(= (obs:mem $x $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (== $h $x) True (obs:mem $x $t)))))

; Alpha-normalize a term threading (env, next-idx) -> (Res new-term new-env new-idx)
(= (obs:an-term $t $env $n)
   (case $t
     (((Var $x)
       (case (obs:assoc $x $env)
         (((Some $id) (Res (Var $id) $env $n))
          (None (Res (Var $n) (cons-atom ($x $n) $env) (+ $n 1))))))
      ((Const $c) (Res (Const $c) $env $n))
      ((App $f $args)
       (let (Res $nargs $env2 $n2) (obs:an-terms $args $env $n)
         (Res (App $f $nargs) $env2 $n2)))
      ($other (Res $other $env $n)))))

(= (obs:an-terms $ts $env $n)
   (if (== $ts ()) (Res () $env $n)
       (let* ((($h $rest) (decons-atom $ts))
              ((Res $nh $env1 $n1) (obs:an-term $h $env $n))
              ((Res $nt $env2 $n2) (obs:an-terms $rest $env1 $n1)))
         (Res (cons-atom $nh $nt) $env2 $n2))))

(= (obs:an-lit $lit $env $n)
   (case $lit
     (((Pos (Eq $s $t))
       (let* (((Res $ns $e1 $n1) (obs:an-term $s $env $n))
              ((Res $nt $e2 $n2) (obs:an-term $t $e1 $n1)))
         (Res (Pos (Eq $ns $nt)) $e2 $n2)))
      ((Neg (Eq $s $t))
       (let* (((Res $ns $e1 $n1) (obs:an-term $s $env $n))
              ((Res $nt $e2 $n2) (obs:an-term $t $e1 $n1)))
         (Res (Neg (Eq $ns $nt)) $e2 $n2)))
      ((Pos (Rel $r $args))
       (let (Res $nargs $e1 $n1) (obs:an-terms $args $env $n)
         (Res (Pos (Rel $r $nargs)) $e1 $n1)))
      ((Neg (Rel $r $args))
       (let (Res $nargs $e1 $n1) (obs:an-terms $args $env $n)
         (Res (Neg (Rel $r $nargs)) $e1 $n1)))
      ($other (Res $other $env $n)))))

(= (obs:an-lits $lits $env $n)
   (if (== $lits ()) (Res () $env $n)
       (let* ((($h $rest) (decons-atom $lits))
              ((Res $nh $e1 $n1) (obs:an-lit $h $env $n))
              ((Res $nt $e2 $n2) (obs:an-lits $rest $e1 $n1)))
         (Res (cons-atom $nh $nt) $e2 $n2))))

(= (obs:alpha-norm $cl)
   (let (Res $ncl $e $n) (obs:an-lits $cl () 0) $ncl))

(= (obs:norm-clauses $cls)
   (if (== $cls ()) ()
       (let ($h $t) (decons-atom $cls)
         (cons-atom (obs:alpha-norm $h) (obs:norm-clauses $t)))))

(= (obs:has-norm $ncls $cl)
   (obs:mem (obs:alpha-norm $cl) $ncls))

(= (obs:has-eq $ncls $s $t)
   (or (obs:has-norm $ncls ((Pos (Eq $s $t))))
       (obs:has-norm $ncls ((Pos (Eq $t $s))))))

(= (obs:has-neq $ncls $s $t)
   (or (obs:has-norm $ncls ((Neg (Eq $s $t))))
       (obs:has-norm $ncls ((Neg (Eq $t $s))))))

(= (obs:has-clause2 $ncls $l1 $l2)
   (or (obs:has-norm $ncls ($l1 $l2))
       (obs:has-norm $ncls ($l2 $l1))))

(= (obs:has-clause3 $ncls $a $b $c)
   (or (obs:has-norm $ncls ($a $b $c))
       (or (obs:has-norm $ncls ($a $c $b))
           (or (obs:has-norm $ncls ($b $a $c))
               (or (obs:has-norm $ncls ($b $c $a))
                   (or (obs:has-norm $ncls ($c $a $b))
                       (obs:has-norm $ncls ($c $b $a))))))))

(= (obs:verify-cantor $ncls $pair $fst $snd $a $b)
   (if (and (obs:has-eq $ncls (App $fst ((App $pair ((Var 0) (Var 1))))) (Var 0))
            (and (obs:has-eq $ncls (App $snd ((App $pair ((Var 0) (Var 1))))) (Var 1))
                 (obs:has-neq $ncls (Const $a) (Const $b))))
       (CertifiedNoFiniteModel CantorPairing)
       (Rejected CantorObstructionMissingAxiom)))

(= (obs:verify-strict-serial $ncls $rel $succ)
   (if (and (obs:has-norm $ncls ((Neg (Rel $rel ((Var 0) (Var 0))))))
            (and (obs:has-clause3 $ncls
                   (Neg (Rel $rel ((Var 0) (Var 1))))
                   (Neg (Rel $rel ((Var 1) (Var 2))))
                   (Pos (Rel $rel ((Var 0) (Var 2)))))
                 (obs:has-norm $ncls ((Pos (Rel $rel ((Var 0) (App $succ ((Var 0))))))))))
       (CertifiedNoFiniteModel StrictSerialOrder)
       (Rejected StrictSerialObstructionMissingAxiom)))

(= (obs:verify-inj-miss-direct $ncls $f $c)
   (if (and (or (obs:has-clause2 $ncls
                  (Neg (Eq (App $f ((Var 0))) (App $f ((Var 1)))))
                  (Pos (Eq (Var 0) (Var 1))))
                (obs:has-clause2 $ncls
                  (Neg (Eq (App $f ((Var 0))) (App $f ((Var 1)))))
                  (Pos (Eq (Var 1) (Var 0)))))
            (obs:has-neq $ncls (App $f ((Var 0))) (Const $c)))
       (CertifiedNoFiniteModel DirectInjMiss)
       (Rejected DirectInjMissMissingAxiom)))

(= (obs:verify-bicyclic $ncls $m $e $p $q)
   (if (and (obs:has-eq $ncls (App $m ((Const $e) (Var 0))) (Var 0))
            (and (obs:has-eq $ncls (App $m ((Var 0) (Const $e))) (Var 0))
                 (and (obs:has-eq $ncls
                        (App $m ((App $m ((Var 0) (Var 1))) (Var 2)))
                        (App $m ((Var 0) (App $m ((Var 1) (Var 2))))))
                      (and (obs:has-eq $ncls (App $m ((Const $p) (Const $q))) (Const $e))
                           (obs:has-neq $ncls (App $m ((Const $q) (Const $p))) (Const $e))))))
       (CertifiedNoFiniteModel BicyclicInjMiss)
       (Rejected BicyclicObstructionMissingAxiom)))

(= (obs:verify-obstruction $clauses $cert)
   (let $ncls (obs:norm-clauses $clauses)
     (case $cert
       (((CantorObstruction $pair $fst $snd $a $b)
         (obs:verify-cantor $ncls $pair $fst $snd $a $b))
        ((StrictSerialObstruction $rel $succ)
         (obs:verify-strict-serial $ncls $rel $succ))
        ((InjMissDirectObstruction $f $c)
         (obs:verify-inj-miss-direct $ncls $f $c))
        ((BicyclicObstruction $m $e $p $q)
         (obs:verify-bicyclic $ncls $m $e $p $q))
        ($other (Rejected (UnknownObstructionCert $other)))))))
