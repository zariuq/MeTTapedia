; equational proof-replay verifier for GENERAL infinity obstructions
; (no hardcoded axiom patterns -- works for arbitrary FO/equational theories).
;
; Mirrors Mettapedia/Logic/SaturatedModels/GeneralObstruction.lean:
;   1. (GeneralSurjNonInj x0 fTerm gTerm aTerm bTerm proofFG proofFAB neqIdx)
;      Replays symmetric equational steps from input positive unit clauses proving:
;        - vars(fTerm) ⊆ {x0}   (strictly unary definable map f)
;        - fTerm[x0 <- gTerm] =* (Var x0)     (right inverse => surjective)
;        - fTerm[x0 <- aTerm] =* fTerm[x0 <- bTerm]  (collision)
;        - clause[neqIdx] is ((Neg (Eq aTerm bTerm))) or ((Neg (Eq bTerm aTerm)))
;   2. (GeneralInjMiss x0 fTerm gTerm cTerm pTerm proofGF proofGC neqIdx)
;      Replays symmetric equational steps proving:
;        - vars(fTerm) ⊆ {x0} and vars(gTerm) ⊆ {x0}
;        - gTerm[x0 <- fTerm] =* (Var x0)     (left inverse => injective)
;        - gTerm[x0 <- cTerm] =* pTerm
;        - clause[neqIdx] is ((Neg (Eq fTerm[x0<-pTerm] cTerm))) or symmetric.
;   3. Also delegates to alpha-normalized structural obstructions
;      (CantorObstruction, StrictSerialObstruction, InjMissDirectObstruction).
;
; Requires trs_model.metta and infinity_obstruction.metta loaded in the same session.

(= (gobs:is-nat $i)
   (if (trs:is-int $i) (>= $i 0) False))

(= (gobs:nth $xs $i)
   (if (not (gobs:is-nat $i)) None
       (if (== $xs ()) None
           (let ($h $t) (decons-atom $xs)
             (if (== $i 0) (Some $h) (gobs:nth $t (- $i 1)))))))

(= (gobs:valid-path $p)
   (if (== $p ()) True
       (let ($h $t) (decons-atom $p)
         (if (gobs:is-nat $h) (gobs:valid-path $t) False))))

(= (gobs:is-term $t)
   (case $t
     (((Var $x) True)
      ((Const $c) True)
      ((App $f $args) (gobs:is-terms $args))
      ($other False))))

(= (gobs:is-terms $ts)
   (if (== $ts ()) True
       (let ($h $t) (decons-atom $ts)
         (if (gobs:is-term $h) (gobs:is-terms $t) False))))

(= (gobs:subterm-at $t $path)
   (if (== $path ()) (Some $t)
       (let ($i $rest) (decons-atom $path)
         (case $t
           (((App $f $args)
             (case (gobs:nth $args $i)
               (((Some $child) (gobs:subterm-at $child $rest))
                (None None))))
            ($other None))))))

; Replay one equational step: (EqStep clause-idx dir path)
; dir is Fwd (lhs -> rhs) or Bwd (rhs -> lhs) of a positive unit equation clause[clause-idx].
; Uses exact pattern matching (zero guessing / zero trust in prover)
(= (gobs:apply-step $clauses $cur $step)
   (case $step
     (((EqStep $cidx $dir $path)
       (if (not (and (gobs:is-nat $cidx) (gobs:valid-path $path)))
           (Err (BadStepIndexOrPath $cidx $path))
           (case (gobs:nth $clauses $cidx)
             (((Some ((Pos (Eq $lhs $rhs))))
               (let ($pat $repl) (case $dir ((Fwd ($lhs $rhs)) (Bwd ($rhs $lhs)) ($bad (None None))))
                 (if (== $pat None)
                     (Err BadDir)
                     (case (gobs:subterm-at $cur $path)
                       (((Some $sub)
                         (case (trs:match $pat $sub ())
                           (((Ok $env) (Ok (trs:replace-at $cur $path (trs:subst $env $repl))))
                            (Fail (Err (StepMatchFailed $cidx $dir $path $sub $pat))))))
                        (None (Err (BadPath $path))))))))
              ($other (Err (NotPosUnitEq $cidx)))))))
      ($other (Err (MalformedStep $other))))))

(= (gobs:replay $clauses $cur $steps)
   (if (== $steps ()) (Ok $cur)
       (let ($s $rest) (decons-atom $steps)
         (case (gobs:apply-step $clauses $cur $s)
           (((Ok $nxt) (gobs:replay $clauses $nxt $rest))
            ($err $err))))))

(= (gobs:check-eq-proof $clauses $start $target $steps)
   (case (gobs:replay $clauses $start $steps)
     (((Ok $end) (if (== $end $target) Ok (Err (ProofTargetMismatch $end $target))))
      ($err $err))))

(= (gobs:check-neq-clause $clauses $idx $a $b)
   (case (gobs:nth $clauses $idx)
     (((Some ((Neg (Eq $s $t))))
       (if (or (and (== $s $a) (== $t $b)) (and (== $s $b) (== $t $a)))
           Ok
           (Err (NeqClauseMismatch $idx $s $t $a $b))))
      ($other (Err (NotNegUnitEq $idx))))))

(= (gobs:is-unary-in $x0 $t)
   (trs:subset (trs:vars $t) ($x0)))

(= (gobs:verify-surj-noninj $clauses $x0 $f $g $a $b $p-fg $p-fab $neq-idx)
   (if (not (and (gobs:is-term $f) (and (gobs:is-term $g) (and (gobs:is-term $a) (gobs:is-term $b)))))
       (Rejected MalformedObstructionTerms)
       (if (not (gobs:is-unary-in $x0 $f))
           (Rejected (FNotUnaryIn $x0 $f))
           (let* (($fg (trs:subst (($x0 $g)) $f))
                  ($fa (trs:subst (($x0 $a)) $f))
                  ($fb (trs:subst (($x0 $b)) $f)))
             (case (gobs:check-eq-proof $clauses $fg (Var $x0) $p-fg)
               ((Ok
                 (case (gobs:check-eq-proof $clauses $fa $fb $p-fab)
                   ((Ok
                     (case (gobs:check-neq-clause $clauses $neq-idx $a $b)
                       ((Ok (CertifiedNoFiniteModel (GeneralSurjNonInj $f $g $a $b)))
                        ($err (Rejected $err)))))
                    ($err (Rejected (CollisionProofFailed $err))))))
                ($err (Rejected (RightInvProofFailed $err)))))))))

(= (gobs:verify-inj-miss $clauses $x0 $f $g $c $p $p-gf $p-gc $neq-idx)
   (if (not (and (gobs:is-term $f) (and (gobs:is-term $g) (and (gobs:is-term $c) (gobs:is-term $p)))))
       (Rejected MalformedObstructionTerms)
       (if (not (and (gobs:is-unary-in $x0 $f) (gobs:is-unary-in $x0 $g)))
           (Rejected (TermNotUnaryIn $x0 $f $g))
           (let* (($gf (trs:subst (($x0 $f)) $g))
                  ($gc (trs:subst (($x0 $c)) $g))
                  ($fp (trs:subst (($x0 $p)) $f)))
             (case (gobs:check-eq-proof $clauses $gf (Var $x0) $p-gf)
               ((Ok
                 (case (gobs:check-eq-proof $clauses $gc $p $p-gc)
                   ((Ok
                     (case (gobs:check-neq-clause $clauses $neq-idx $fp $c)
                       ((Ok (CertifiedNoFiniteModel (GeneralInjMiss $f $g $c $p)))
                        ($err (Rejected $err)))))
                    ($err (Rejected (PreimageProofFailed $err))))))
                ($err (Rejected (LeftInvProofFailed $err)))))))))

(= (gobs:verify $clauses $cert)
   (case $cert
     (((GeneralSurjNonInj $x0 $f $g $a $b $p-fg $p-fab $neq-idx)
       (gobs:verify-surj-noninj $clauses $x0 $f $g $a $b $p-fg $p-fab $neq-idx))
      ((GeneralInjMiss $x0 $f $g $c $p $p-gf $p-gc $neq-idx)
       (gobs:verify-inj-miss $clauses $x0 $f $g $c $p $p-gf $p-gc $neq-idx))
      ($other (obs:verify-obstruction $clauses $other)))))
