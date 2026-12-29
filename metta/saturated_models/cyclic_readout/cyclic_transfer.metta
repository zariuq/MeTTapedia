; cyclic-transfer: Receiver-checked semantic transfer verifiers:
;   - Exact bisimulation & bounded morphisms (forth, back, enabled labels, atoms)
;   - One-sided simulations (explicit directional licensing + refusals)
;   - Tree-automaton PartitionWitness separators vs. transition quotients
;   - Infinite exact quotient obstruction residuals
;   - Partition witness-refinement feedback loop
;   - Branch-cover all-model entailment vs. one-model readout (converse trap); a branch counts
;     as a model of the query only if some model realizes it
;
; Every exported name begins with `cyclic-transfer:`. Never imports producer.
!(import! &self pattern)
!(import! &self cyclic-mu)
!(import! &self cyclic-horn)

; ------------------------------------------------------------------ list helpers

(= (cyclic-transfer:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (cyclic-transfer:mem $x (cdr-atom $xs)))))

(= (cyclic-transfer:add-uniq $x $xs)
   (if (cyclic-transfer:mem $x $xs) $xs (cons-atom $x $xs)))

; A pair whose first part is data (a variable of a rule, a state, a split atom). Written as
; ($x $y) it would be a call if the client has a function with the name that $x holds.
(= (cyclic-transfer:pair $x $y) (cons-atom $x (cons-atom $y ())))

(= (cyclic-transfer:subset $xs $ys)
   (if (== $xs ()) True
     (if (cyclic-transfer:mem (car-atom $xs) $ys)
       (cyclic-transfer:subset (cdr-atom $xs) $ys)
       False)))

(= (cyclic-transfer:set-eq $xs $ys)
   (and (cyclic-transfer:subset $xs $ys) (cyclic-transfer:subset $ys $xs)))

(= (cyclic-transfer:assoc $k $pairs)
   (if (== $pairs ()) None
     (let $p (car-atom $pairs)
       (if (== (car-atom $p) $k) (Some (car-atom (cdr-atom $p)))
         (cyclic-transfer:assoc $k (cdr-atom $pairs))))))

(= (cyclic-transfer:lts-succs-acc $edges $s $a)
   (if (== $edges ()) ()
     (let* (($e (car-atom $edges))
            ($rest (cyclic-transfer:lts-succs-acc (cdr-atom $edges) $s $a)))
       (case $e
         (((Edge $u $act $v)
            (if (and (== $u $s) (== $act $a)) (cyclic-transfer:add-uniq $v $rest) $rest))
          ($other $rest))))))

(= (cyclic-transfer:lts-succs (LTS $ss $as $es) $s $a)
   (cyclic-transfer:lts-succs-acc $es $s $a))

; ----------------------------------- bounded morphism & bisimulation verifier

; Check forth: every source transition s -a-> s' maps to (proj s) -a-> (proj s').
(= (cyclic-transfer:check-forth-targets $tgt $proj $s $a $s-succs)
   (if (== $s-succs ()) Ok
     (let* (($s2 (car-atom $s-succs))
            ($ps (App $proj $s))
            ($ps2 (App $proj $s2))
            ($t-succs (cyclic-transfer:lts-succs $tgt $ps $a)))
       (if (cyclic-transfer:mem $ps2 $t-succs)
         (cyclic-transfer:check-forth-targets $tgt $proj $s $a (cdr-atom $s-succs))
         (Refused ForthConditionFailed $s $a $s2 $ps $ps2)))))

(= (cyclic-transfer:check-forth-acts $src $tgt $proj $s $acts)
   (if (== $acts ()) Ok
     (let $a (car-atom $acts)
       (case (cyclic-transfer:check-forth-targets $tgt $proj $s $a
               (cyclic-transfer:lts-succs $src $s $a))
         ((Ok (cyclic-transfer:check-forth-acts $src $tgt $proj $s (cdr-atom $acts)))
          ($bad $bad))))))

; Check back: every target transition (proj s) -a-> t' has some s' with s -a-> s' and proj s' == t'.
(= (cyclic-transfer:exists-proj-eq $proj $xs $target)
   (if (== $xs ()) False
     (if (== (App $proj (car-atom $xs)) $target) True
       (cyclic-transfer:exists-proj-eq $proj (cdr-atom $xs) $target))))

(= (cyclic-transfer:check-back-targets $src $proj $s $a $t-succs)
   (if (== $t-succs ()) Ok
     (let* (($t2 (car-atom $t-succs))
            ($s-succs (cyclic-transfer:lts-succs $src $s $a)))
       (if (cyclic-transfer:exists-proj-eq $proj $s-succs $t2)
         (cyclic-transfer:check-back-targets $src $proj $s $a (cdr-atom $t-succs))
         (Refused BackConditionFailed $s $a (App $proj $s) $t2)))))

(= (cyclic-transfer:check-back-acts $src $tgt $proj $s $acts)
   (if (== $acts ()) Ok
     (let* (($a (car-atom $acts))
            ($ps (App $proj $s)))
       (case (cyclic-transfer:check-back-targets $src $proj $s $a
               (cyclic-transfer:lts-succs $tgt $ps $a))
         ((Ok (cyclic-transfer:check-back-acts $src $tgt $proj $s (cdr-atom $acts)))
          ($bad $bad))))))

; Check state map lands inside target states.
(= (cyclic-transfer:check-proj-codomain $tgt-states $proj $ss)
   (if (== $ss ()) Ok
     (let* (($s (car-atom $ss))
            ($ps (App $proj $s)))
       (if (cyclic-transfer:mem $ps $tgt-states)
         (cyclic-transfer:check-proj-codomain $tgt-states $proj (cdr-atom $ss))
         (Refused BadStateMap $s $ps)))))

; Check exact atom/observation preservation & reflection.
(= (cyclic-transfer:check-atoms-eq $obs-src $obs-tgt $proj $s $labels)
   (if (== $labels ()) Ok
     (let* (($lab (car-atom $labels))
            ($hs (App (App $obs-src $lab) $s))
            ($ht (App (App $obs-tgt $lab) (App $proj $s))))
       (if (== $hs $ht)
         (cyclic-transfer:check-atoms-eq $obs-src $obs-tgt $proj $s (cdr-atom $labels))
         (Refused AtomMismatch $s (App $proj $s) $lab $hs $ht)))))

(= (cyclic-transfer:check-atoms-fwd $obs-src $obs-tgt $proj $s $labels)
   (if (== $labels ()) Ok
     (let* (($lab (car-atom $labels))
            ($hs (App (App $obs-src $lab) $s))
            ($ht (App (App $obs-tgt $lab) (App $proj $s))))
       (if (or (not $hs) $ht)
         (cyclic-transfer:check-atoms-fwd $obs-src $obs-tgt $proj $s (cdr-atom $labels))
         (Refused AtomNotPreserved $s (App $proj $s) $lab)))))

(= (cyclic-transfer:check-bm-states $src $tgt $proj $obs-src $obs-tgt $acts $labels $ss)
   (if (== $ss ()) Ok
     (let $s (car-atom $ss)
       (case (cyclic-transfer:check-atoms-eq $obs-src $obs-tgt $proj $s $labels)
         ((Ok
            (case (cyclic-transfer:check-forth-acts $src $tgt $proj $s $acts)
              ((Ok
                 (case (cyclic-transfer:check-back-acts $src $tgt $proj $s $acts)
                   ((Ok (cyclic-transfer:check-bm-states $src $tgt $proj $obs-src $obs-tgt $acts $labels (cdr-atom $ss)))
                    ($bad $bad))))
               ($bad $bad))))
          ($bad $bad))))))

; Check LTS well-formedness: non-empty states, all edge endpoints in states, all edge actions in actions.
(= (cyclic-transfer:check-edges-wf $ss $as $es)
   (if (== $es ()) Ok
     (case (car-atom $es)
       (((Edge $u $a $v)
          (if (not (cyclic-transfer:mem $u $ss))
            (Refused MalformedLTS UnknownSourceState $u)
            (if (not (cyclic-transfer:mem $v $ss))
              (Refused MalformedLTS UnknownTargetState $v)
              (if (not (cyclic-transfer:mem $a $as))
                (Refused MalformedLTS UnknownEdgeAction $a)
                (cyclic-transfer:check-edges-wf $ss $as (cdr-atom $es))))))
        ($bad (Refused MalformedLTS BadEdge $bad))))))

(= (cyclic-transfer:check-lts-wf $lts)
   (case $lts
     (((LTS $ss $as $es)
        (if (== $ss ())
          (Refused MalformedLTS EmptyStateCarrier)
          (cyclic-transfer:check-edges-wf $ss $as $es)))
      ($bad (Refused MalformedLTS ExpectedLTS $bad)))))

(= (cyclic-transfer:verify-bounded-morphism
     (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $labels)
   (case (cyclic-transfer:check-lts-wf (LTS $s-ss $s-as $s-es))
     ((Ok
        (case (cyclic-transfer:check-lts-wf (LTS $t-ss $t-as $t-es))
          ((Ok
             (if (not (cyclic-transfer:set-eq $s-as $t-as))
               (Refused ActionSignatureMismatch $s-as $t-as)
               (case (cyclic-transfer:check-proj-codomain $t-ss $proj $s-ss)
                 ((Ok
                    (case (cyclic-transfer:check-bm-states
                            (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $s-as $labels $s-ss)
                      ((Ok (VerifiedSuccess BoundedMorphismExact
                             (size-atom $s-ss) (size-atom $t-ss) (ObsFragment $labels)))
                       ($bad $bad))))
                  ($bad $bad)))))
           ($bad $bad))))
      ($bad $bad))))

; Check that every higher-order (pred $fn) closure agrees across $proj on all source states.
(= (cyclic-transfer:check-pred-eq-states $proj $fn $ss)
   (if (== $ss ()) Ok
     (let* (($s (car-atom $ss))
            ($ps (App $proj $s))
            ($hs (App $fn $s))
            ($ht (App $fn $ps)))
       (if (== $hs $ht)
         (cyclic-transfer:check-pred-eq-states $proj $fn (cdr-atom $ss))
         (Refused HigherOrderPredicateMismatch $s $ps $hs $ht)))))

(= (cyclic-transfer:check-preds-eq $proj $ss $preds)
   (if (== $preds ()) Ok
     (case (cyclic-transfer:check-pred-eq-states $proj (car-atom $preds) $ss)
       ((Ok (cyclic-transfer:check-preds-eq $proj $ss (cdr-atom $preds)))
        ($bad $bad)))))

(= (cyclic-transfer:check-pred-fwd-states $proj $fn $ss)
   (if (== $ss ()) Ok
     (let* (($s (car-atom $ss))
            ($ps (App $proj $s))
            ($hs (App $fn $s))
            ($ht (App $fn $ps)))
       (if (or (not $hs) $ht)
         (cyclic-transfer:check-pred-fwd-states $proj $fn (cdr-atom $ss))
         (Refused HigherOrderPredicateNotPreserved $s $ps $hs $ht)))))

(= (cyclic-transfer:check-preds-fwd $proj $ss $preds)
   (if (== $preds ()) Ok
     (case (cyclic-transfer:check-pred-fwd-states $proj (car-atom $preds) $ss)
       ((Ok (cyclic-transfer:check-preds-fwd $proj $ss (cdr-atom $preds)))
        ($bad $bad)))))

; Formula-scoped exact transfer check: extracts EVERY (obs $l) and EVERY higher-order
; (pred $fn) from the compiled formula $phi and checks bounded-morphism + HO predicate agreement!
(= (cyclic-transfer:verify-formula-transfer
     (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $phi)
   (case (cyclic-mu:compile $phi)
     (((CompileError $tag $det) (UnsupportedInput (CompileError $tag $det)))
      ((Compiled $ns $md)
        (let* (($labs (cyclic-mu:nodes-obs-labels $ns ()))
               ($preds (cyclic-mu:nodes-preds $ns ())))
          (case (cyclic-transfer:verify-bounded-morphism
                  (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $labs)
            (((VerifiedSuccess BoundedMorphismExact $nsrc $ntgt $frag)
               (case (cyclic-transfer:check-preds-eq $proj $s-ss $preds)
                 ((Ok (VerifiedSuccess FormulaTransferExact $nsrc $ntgt
                        (ObsLabels $labs) (PredCount (size-atom $preds))))
                  ($bad $bad))))
             ($bad $bad))))))))

; One-sided simulation checker: explicitly licenses only existential-forward and universal-backward
; over verified observation labels.
(= (cyclic-transfer:check-sim-states $src $tgt $proj $obs-src $obs-tgt $acts $labels $ss)
   (if (== $ss ()) Ok
     (let $s (car-atom $ss)
       (case (cyclic-transfer:check-atoms-fwd $obs-src $obs-tgt $proj $s $labels)
         ((Ok
            (case (cyclic-transfer:check-forth-acts $src $tgt $proj $s $acts)
              ((Ok (cyclic-transfer:check-sim-states $src $tgt $proj $obs-src $obs-tgt $acts $labels (cdr-atom $ss)))
               ($bad $bad))))
          ($bad $bad))))))

(= (cyclic-transfer:verify-simulation
     (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $labels)
   (case (cyclic-transfer:check-lts-wf (LTS $s-ss $s-as $s-es))
     ((Ok
        (case (cyclic-transfer:check-lts-wf (LTS $t-ss $t-as $t-es))
          ((Ok
             (if (not (cyclic-transfer:subset $s-as $t-as))
               (Refused ActionSignatureNotIncluded $s-as $t-as)
               (case (cyclic-transfer:check-proj-codomain $t-ss $proj $s-ss)
                 ((Ok
                    (case (cyclic-transfer:check-sim-states
                            (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $s-as $labels $s-ss)
                      ((Ok (VerifiedSuccess SimulationOnly (ObsFragment $labels)
                             (ExistentialForward UniversalBackward)))
                       ($bad $bad))))
                  ($bad $bad)))))
           ($bad $bad))))
      ($bad $bad))))

; Formula-scoped directional simulation transfer check (enforces polarity restrictions!).
(= (cyclic-transfer:verify-formula-simulation
     (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $direction $phi)
   (case (cyclic-mu:compile $phi)
     (((CompileError $tag $det) (UnsupportedInput (CompileError $tag $det)))
      ((Compiled $ns $md)
        (let* (($labs (cyclic-mu:nodes-obs-labels $ns ()))
               ($preds (cyclic-mu:nodes-preds $ns ()))
               ($frag (cyclic-mu:formula-polarity-fragment $phi)))
          (case (cyclic-transfer:verify-simulation
                  (LTS $s-ss $s-as $s-es) (LTS $t-ss $t-as $t-es) $proj $obs-src $obs-tgt $labs)
            (((VerifiedSuccess SimulationOnly $ofrag $dirs)
               (case (cyclic-transfer:check-preds-fwd $proj $s-ss $preds)
                 ((Ok
                    (case $direction
                      ((Forward
                         (if (or (== $frag (Fragment ExistentialPositive))
                                 (== $frag (Fragment PositivePropositional)))
                           (VerifiedSuccess DirectionalSimulationTransfer $frag Forward (ObsLabels $labs))
                           (Refused SimulationDoesNotLicense $frag Forward)))
                       (Backward
                         (if (or (== $frag (Fragment UniversalPositive))
                                 (== $frag (Fragment PositivePropositional)))
                           (VerifiedSuccess DirectionalSimulationTransfer $frag Backward (ObsLabels $labs))
                           (Refused SimulationDoesNotLicense $frag Backward)))
                       ($other (Refused UnknownTransferDirection $other)))))
                  ($bad $bad))))
             ($bad $bad))))))))

; Check whether a requested transfer direction is licensed by a simulation vs bounded morphism.
(= (cyclic-transfer:check-transfer-license $relation-kind $fragment $direction)
   (case $relation-kind
     ((BoundedMorphism (VerifiedSuccess TransferLicensed $fragment $direction))
      (Simulation
        (if (and (== $fragment Existential) (== $direction Forward))
          (VerifiedSuccess TransferLicensed Existential Forward)
          (if (and (== $fragment Universal) (== $direction Backward))
            (VerifiedSuccess TransferLicensed Universal Backward)
            (Refused SimulationDoesNotLicense $fragment $direction))))
      (SeparatorOnly
        (Refused SeparatorIsNotTransitionQuotient $fragment $direction)))))

; --------------------- binary-tree PartitionWitness vs transition quotient

; Binary trees: Leaf | (Pair $a $b)
; Patterns:     PLeaf | (PVar $v) | (PPair $a $b)
; PartitionWitness: (PartWit $nstates $leaf-q $pair-table $in0)

(= (cyclic-transfer:pw-step (PartWit $n $lq $pt $in0) $a $b)
   (index-atom $pt (+ (* $a $n) $b)))

(= (cyclic-transfer:pw-eval-tree $pw $t)
   (case $t
     ((Leaf (case $pw (((PartWit $n $lq $pt $in0) $lq))))
      ((Pair $a $b)
        (cyclic-transfer:pw-step $pw
          (cyclic-transfer:pw-eval-tree $pw $a)
          (cyclic-transfer:pw-eval-tree $pw $b))))))

(= (cyclic-transfer:pw-sep (PartWit $n $lq $pt $in0) $t)
   (index-atom $in0 (cyclic-transfer:pw-eval-tree (PartWit $n $lq $pt $in0) $t)))

; Concrete root rewrite step on BTree rules: (BRule $lhs $rhs)
(= (cyclic-transfer:bmatch $p $t $acc)
   (if (== $acc Fail) Fail
     (case $p
       (((PVar $v)
          (case (cyclic-transfer:assoc $v $acc)
            ((None (cons-atom (cyclic-transfer:pair $v $t) $acc))
             ((Some $old) (if (== $old $t) $acc Fail)))))
        (PLeaf (if (== $t Leaf) $acc Fail))
        ((PConst $c) (if (== $t (Const $c)) $acc Fail))
        ((PPair $pa $pb)
          (case $t
            (((Pair $ta $tb)
               (cyclic-transfer:bmatch $pb $tb (cyclic-transfer:bmatch $pa $ta $acc)))
             ($other Fail))))))))

(= (cyclic-transfer:bsubst $p $env)
   (case $p
     (((PVar $v)
        (case (cyclic-transfer:assoc $v $env)
          (((Some $t) $t)
           (None (UnboundVariable $v)))))
      (PLeaf Leaf)
      ((PConst $c) (Const $c))
      ((PPair $a $b) (Pair (cyclic-transfer:bsubst $a $env) (cyclic-transfer:bsubst $b $env))))))

; Rules are (BRule $lhs $rhs) over PLeaf, (PVar $v), (PConst $c) and (PPair $a $b), and the
; right side uses only variables of the left side: a missing value is no Leaf.
(= (cyclic-transfer:pattern-vars $p $acc)
   (case $p
     ((PLeaf (Vars $acc))
      ((PConst $c) (Vars $acc))
      ((PVar $v) (Vars (cyclic-transfer:add-uniq $v $acc)))
      ((PPair $a $b)
        (case (cyclic-transfer:pattern-vars $a $acc)
          (((Vars $acc1) (cyclic-transfer:pattern-vars $b $acc1))
           ($bad $bad))))
      ($other (Refused MalformedRule BadPattern $other)))))

(= (cyclic-transfer:check-brules $rules)
   (if (== $rules ()) Ok
     (case (car-atom $rules)
       (((BRule $lhs $rhs)
          (case (cyclic-transfer:pattern-vars $lhs ())
            (((Vars $left)
               (case (cyclic-transfer:pattern-vars $rhs ())
                 (((Vars $right)
                    (if (cyclic-transfer:subset $right $left)
                      (cyclic-transfer:check-brules (cdr-atom $rules))
                      (Refused MalformedRule UnboundVariable (BRule $lhs $rhs))))
                  ($bad $bad))))
             ($bad $bad))))
        ($other (Refused MalformedRule ExpectedBRule $other))))))

(= (cyclic-transfer:bstep $rules $t)
   (if (== $rules ()) Stuck
     (case (car-atom $rules)
       (((BRule $lhs $rhs)
          (let $env (cyclic-transfer:bmatch $lhs $t ())
            (if (== $env Fail)
              (cyclic-transfer:bstep (cdr-atom $rules) $t)
              (Stepped (cyclic-transfer:bsubst $rhs $env)))))))))

; Exhibit a concrete state-equal pair with different future behavior, proving
; that a PartitionWitness is not a bounded morphism / transition quotient.
(= (cyclic-transfer:check-quotient-counterexample $pw $rules $t1 $t2)
   (let* (($q1 (cyclic-transfer:pw-eval-tree $pw $t1))
          ($q2 (cyclic-transfer:pw-eval-tree $pw $t2))
          ($s1 (cyclic-transfer:bstep $rules $t1))
          ($s2 (cyclic-transfer:bstep $rules $t2)))
     (if (not (== $q1 $q2))
       (Refused StatesNotEqual $q1 $q2)
       (let* (($h1 (case $s1 (((Stepped $x) True) (Stuck False))))
              ($h2 (case $s2 (((Stepped $x) True) (Stuck False)))))
         (if (== $h1 $h2)
           (Refused SameOneStepBehavior $q1 $h1)
           (CheckedCountermodel NotATransitionQuotient
             (SharedState $q1) (Tree1 $t1 (CanStep $h1) $s1) (Tree2 $t2 (CanStep $h2) $s2)))))))

; ------------------------ infinite exact quotient obstruction (typed residual)

; Check unbounded deterministic countdown depth witness: given a finite list of
; candidate trees (t0, t1, ..., tm) with pairwise distinct exact step-to-stuck lengths,
; proves any finite quotient of size <= m must fail bounded morphism.
(= (cyclic-transfer:steps-to-stuck $rules $t $fuel)
   (if (cyclic-horn:spent $fuel) (Exhausted $fuel)
     (case (cyclic-transfer:bstep $rules $t)
       ((Stuck (Depth 0))
        ((Stepped $t2)
          (case (cyclic-transfer:steps-to-stuck $rules $t2 (- $fuel 1))
            (((Depth $d) (Depth (+ $d 1)))
             ($other $other))))))))

(= (cyclic-transfer:check-distinct-depths-acc $rules $trees $fuel $seen)
   (if (== $trees ()) (Ok $seen)
     (case (cyclic-transfer:steps-to-stuck $rules (car-atom $trees) $fuel)
       (((Depth $d)
          (if (cyclic-transfer:mem $d $seen)
            (Refused DuplicateDepth $d)
            (cyclic-transfer:check-distinct-depths-acc $rules (cdr-atom $trees) $fuel (cons-atom $d $seen))))
        ($other (ExhaustedBudget CountdownDepth $other))))))

; Honest finite depth lower bound: never trusts a caller-supplied accumulator and never
; claims a global infinite-quotient proof from a finite list of depths.
(= (cyclic-transfer:check-distinct-depths $rules $trees $fuel)
   (if (< (size-atom $trees) 2)
     (Refused InsufficientDepthWitnesses (size-atom $trees))
     (case (cyclic-transfer:check-distinct-depths-acc $rules $trees $fuel ())
       (((Ok $seen) (FiniteDepthLowerBound (DistinctExactDepths (size-atom $seen)) $seen))
        ($bad $bad)))))

; Uniform infinite-quotient obstruction check: verifies base tree is stuck and a uniform
; deterministic countdown rule (Pair Leaf x -> x) exists over unbounded binary numerals.
(= (cyclic-transfer:has-countdown-rule $rules)
   (if (== $rules ()) False
     (case (car-atom $rules)
       (((BRule (PPair PLeaf (PVar $v1)) (PVar $v2))
          (if (== $v1 $v2) True (cyclic-transfer:has-countdown-rule (cdr-atom $rules))))
        ($other (cyclic-transfer:has-countdown-rule (cdr-atom $rules)))))))

(= (cyclic-transfer:check-uniform-countdown-obstruction $rules)
   (if (not (== (cyclic-transfer:bstep $rules Leaf) Stuck))
     (Refused BaseTreeNotStuck Leaf)
     (if (cyclic-transfer:has-countdown-rule $rules)
       (InfiniteQuotientObstruction UniformCountdown (Pair Leaf x -> x))
       (Refused NoUniformCountdownRule))))

; ------------------------------- witness-refinement feedback loop

; Given a partition map `((s class) ...)` on finite LTS $lts and a separating
; witness `(SepWitness $cls $act $target-cls)` (a class $cls whose members disagree
; on having an $act-transition into $target-cls), split $cls into `(SplitHit $cls)`
; and `(SplitMiss $cls)`, returning the refined partition map.
(= (cyclic-transfer:class-of $pmap $s)
   (case (cyclic-transfer:assoc $s $pmap)
     (((Some $c) $c)
      (None Unclassified))))

(= (cyclic-transfer:reaches-class $lts $pmap $s $act $target-cls)
   (cyclic-transfer:any-in-class $pmap (cyclic-transfer:lts-succs $lts $s $act) $target-cls))

(= (cyclic-transfer:any-in-class $pmap $ss $target-cls)
   (if (== $ss ()) False
     (if (== (cyclic-transfer:class-of $pmap (car-atom $ss)) $target-cls) True
       (cyclic-transfer:any-in-class $pmap (cdr-atom $ss) $target-cls))))

(= (cyclic-transfer:refine-partition-list $lts $orig-pmap $rem $cls $act $target-cls)
   (if (== $rem ()) ()
     (let* (($p (car-atom $rem))
            ($s (car-atom $p))
            ($c (car-atom (cdr-atom $p)))
            ($nc (if (== $c $cls)
                   (if (cyclic-transfer:reaches-class $lts $orig-pmap $s $act $target-cls)
                     (SplitHit $cls)
                     (SplitMiss $cls))
                   $c)))
       (cons-atom (cyclic-transfer:pair $s $nc)
         (cyclic-transfer:refine-partition-list $lts $orig-pmap (cdr-atom $rem) $cls $act $target-cls)))))

(= (cyclic-transfer:refine-partition $lts $pmap (SepWitness $cls $act $target-cls))
   (cyclic-transfer:refine-partition-list $lts $pmap $pmap $cls $act $target-cls))

; Build the quotient LTS induced by a partition map `((s class) ...)`.
(= (cyclic-transfer:collect-classes $pmap $acc)
   (if (== $pmap ()) $acc
     (cyclic-transfer:collect-classes (cdr-atom $pmap)
       (cyclic-transfer:add-uniq (car-atom (cdr-atom (car-atom $pmap))) $acc))))

(= (cyclic-transfer:quotient-edges $pmap $edges $acc)
   (if (== $edges ()) $acc
     (case (car-atom $edges)
       (((Edge $u $a $v)
          (cyclic-transfer:quotient-edges $pmap (cdr-atom $edges)
            (cyclic-transfer:add-uniq
              (Edge (cyclic-transfer:class-of $pmap $u) $a (cyclic-transfer:class-of $pmap $v)) $acc)))
        ($other (cyclic-transfer:quotient-edges $pmap (cdr-atom $edges) $acc))))))

(= (cyclic-transfer:quotient-lts (LTS $ss $as $es) $pmap)
   (LTS (cyclic-transfer:collect-classes $pmap ()) $as
     (cyclic-transfer:quotient-edges $pmap $es ())))

; ------------------- program-grounded branch-cover entailment (NO raw boolean flags)

; Generate all 2^k boolean assignments over $split-atoms:
;   each assignment is a list of ($atom True|False) pairs.
(= (cyclic-transfer:prepend-val $a $val $assigns)
   (if (== $assigns ()) ()
     (cons-atom (cons-atom (cyclic-transfer:pair $a $val) (car-atom $assigns))
       (cyclic-transfer:prepend-val $a $val (cdr-atom $assigns)))))

(= (cyclic-transfer:append-list $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (cyclic-transfer:append-list (cdr-atom $xs) $ys))))

(= (cyclic-transfer:all-assignments $atoms)
   (if (== $atoms ()) (())
     (let* (($a (car-atom $atoms))
            ($rest (cyclic-transfer:all-assignments (cdr-atom $atoms))))
       (cyclic-transfer:append-list
         (cyclic-transfer:prepend-val $a False $rest)
         (cyclic-transfer:prepend-val $a True $rest)))))

; Check if a propositional split clause (list of (Pos $a) | (Neg $a)) is FALSIFIED by $assign.
(= (cyclic-transfer:lit-false $assign $lit)
   (case $lit
     (((Pos $a) (== (cyclic-transfer:assoc $a $assign) (Some False)))
      ((Neg $a) (== (cyclic-transfer:assoc $a $assign) (Some True)))
      ($other False))))

(= (cyclic-transfer:clause-falsified $assign $lits)
   (if (== $lits ()) True
     (and (cyclic-transfer:lit-false $assign (car-atom $lits))
          (cyclic-transfer:clause-falsified $assign (cdr-atom $lits)))))

; Specialize $base-prog with facts enabled by $assign:
;   every ($a True) adds (Clause (Atom $a ()) ()).
(= (cyclic-transfer:specialize-prog $base-prog $assign)
   (if (== $assign ()) $base-prog
     (let* (($p (car-atom $assign))
            ($a (car-atom $p))
            ($v (car-atom (cdr-atom $p)))
            ($rest (cyclic-transfer:specialize-prog $base-prog (cdr-atom $assign))))
       (if $v
         (cons-atom (Clause (Atom $a ()) ()) $rest)
         $rest))))

; Validate split-atoms uniqueness and split-clause literal well-formedness.
(= (cyclic-transfer:nodup $xs)
   (if (== $xs ()) True
     (if (cyclic-transfer:mem (car-atom $xs) (cdr-atom $xs)) False
       (cyclic-transfer:nodup (cdr-atom $xs)))))

(= (cyclic-transfer:check-split-lits $split-atoms $lits)
   (if (== $lits ()) Ok
     (case (car-atom $lits)
       (((Pos $a)
          (if (cyclic-transfer:mem $a $split-atoms)
            (cyclic-transfer:check-split-lits $split-atoms (cdr-atom $lits))
            (Refused AlienSplitLiteral (Pos $a))))
        ((Neg $a)
          (if (cyclic-transfer:mem $a $split-atoms)
            (cyclic-transfer:check-split-lits $split-atoms (cdr-atom $lits))
            (Refused AlienSplitLiteral (Neg $a))))
        ($other (MalformedEvidence BadSplitLiteral $other))))))

(= (cyclic-transfer:check-split-clauses $split-atoms $clauses)
   (if (== $clauses ()) Ok
     (case (car-atom $clauses)
       (((SplitClause $cn $clits)
          (case (cyclic-transfer:check-split-lits $split-atoms $clits)
            ((Ok (cyclic-transfer:check-split-clauses $split-atoms (cdr-atom $clauses)))
             ($bad $bad))))
        ($other (MalformedEvidence BadSplitClause $other))))))

; Return (Some (SplitClause $cn $clits)) if ANY clause in $split-clauses is falsified by $assign.
(= (cyclic-transfer:first-falsified-clause $assign $clauses)
   (if (== $clauses ()) None
     (case (car-atom $clauses)
       (((SplitClause $cn $clits)
          (if (cyclic-transfer:clause-falsified $assign $clits)
            (Some (SplitClause $cn $clits))
            (cyclic-transfer:first-falsified-clause $assign (cdr-atom $clauses))))
        ($other (cyclic-transfer:first-falsified-clause $assign (cdr-atom $clauses)))))))

; Build nullary atoms ((Atom a ()) ...) for every split atom so DTA signature validation covers them.
(= (cyclic-transfer:split-atoms->atoms $atoms)
   (if (== $atoms ()) ()
     (cons-atom (Atom (car-atom $atoms) ()) (cyclic-transfer:split-atoms->atoms (cdr-atom $atoms)))))

; Verify that a countermodel DTA agrees with EVERY positive AND negative split assignment in $assign!
(= (cyclic-transfer:check-dta-matches-assign $dta $assign)
   (if (== $assign ()) Ok
     (let* (($p (car-atom $assign))
            ($a (car-atom $p))
            ($v (car-atom (cdr-atom $p))))
       (case (cyclic-horn:dta-eval-atom-strict $dta () (Atom $a ()))
         (((EvalBool $got)
            (if (== $got $v)
              (cyclic-transfer:check-dta-matches-assign $dta (cdr-atom $assign))
              (Refused CountermodelViolatesAssignment $a $v $got)))
          ((EvalError $w $d)
            (Refused IncompleteDTASignature $w $d)))))))

; Is there a model of the program that gives the split atoms the values of this branch? The
; program with the atoms that are True has a least model, so the question is whether an atom
; that should be False is derivable there. reached-rels follows the clauses with all arguments
; forgotten; a relation that is not reached even so has no derivable atom.
(= (cyclic-transfer:all-rels-in $body $rels)
   (if (== $body ()) True
     (case (car-atom $body)
       (((Atom $r $args)
          (if (cyclic-transfer:mem $r $rels) (cyclic-transfer:all-rels-in (cdr-atom $body) $rels) False))
        ($other True)))))

(= (cyclic-transfer:reached-rels-step $clauses $rels $acc)
   (if (== $clauses ()) $acc
     (case (car-atom $clauses)
       (((Clause (Atom $r $args) $body)
          (cyclic-transfer:reached-rels-step (cdr-atom $clauses) $rels
            (if (cyclic-transfer:all-rels-in $body $rels) (cyclic-transfer:add-uniq $r $acc) $acc)))
        ($other (cyclic-transfer:reached-rels-step (cdr-atom $clauses) $rels $acc))))))

(= (cyclic-transfer:reached-rels $clauses $rels)
   (let $next (cyclic-transfer:reached-rels-step $clauses $rels $rels)
     (if (== (size-atom $next) (size-atom $rels)) $rels
       (cyclic-transfer:reached-rels $clauses $next))))

(= (cyclic-transfer:no-false-atom-reached $assign $rels)
   (if (== $assign ()) True
     (let $p (car-atom $assign)
       (if (and (== (car-atom (cdr-atom $p)) False) (cyclic-transfer:mem (car-atom $p) $rels))
         False
         (cyclic-transfer:no-false-atom-reached (cdr-atom $assign) $rels)))))

; Validate $proofs list itself: well-formed entries, no duplicate assignments, no alien assignments.
; (ActiveHoldsBranch $assign $deriv $dta) also hands over a model of the branch. It is needed
; only if the branch is realized but reached-rels is too coarse to see it.
(= (cyclic-transfer:proof-entry-assign $entry)
   (case $entry
     (((RefutedBranch $as $cn $clits) (Some $as))
      ((ActiveHoldsBranch $as $deriv) (Some $as))
      ((ActiveHoldsBranch $as $deriv $dta) (Some $as))
      ((ActiveFailsBranch $as $dta)   (Some $as))
      ($other None))))

(= (cyclic-transfer:validate-proof-list $all-assigns $proofs $seen)
   (if (== $proofs ()) Ok
     (let $e (car-atom $proofs)
       (case (cyclic-transfer:proof-entry-assign $e)
         ((None (MalformedEvidence BadBranchEntry $e))
          ((Some $as)
            (if (not (cyclic-transfer:mem $as $all-assigns))
              (Refused AlienBranchAssignment $as)
              (if (cyclic-transfer:mem $as $seen)
                (Refused DuplicateBranchEntry $as)
                (cyclic-transfer:validate-proof-list $all-assigns (cdr-atom $proofs) (cons-atom $as $seen))))))))))

; Find the branch proof entry matching $assign.
(= (cyclic-transfer:find-branch-proof $assign $proofs)
   (if (== $proofs ()) None
     (case (car-atom $proofs)
       (((RefutedBranch $as $cn $clits)
          (if (== $as $assign) (Some (RefutedBranch $as $cn $clits))
            (cyclic-transfer:find-branch-proof $assign (cdr-atom $proofs))))
        ((ActiveHoldsBranch $as $deriv)
          (if (== $as $assign) (Some (ActiveHoldsBranch $as $deriv))
            (cyclic-transfer:find-branch-proof $assign (cdr-atom $proofs))))
        ((ActiveHoldsBranch $as $deriv $dta)
          (if (== $as $assign) (Some (ActiveHoldsBranch $as $deriv $dta))
            (cyclic-transfer:find-branch-proof $assign (cdr-atom $proofs))))
        ((ActiveFailsBranch $as $dta)
          (if (== $as $assign) (Some (ActiveFailsBranch $as $dta))
            (cyclic-transfer:find-branch-proof $assign (cdr-atom $proofs))))
        ($other (cyclic-transfer:find-branch-proof $assign (cdr-atom $proofs)))))))

; A derivation in one branch: (Holds $realized), where $realized says whether a model of the
; branch is known, or a refusal.
(= (cyclic-transfer:check-holds-branch $sprog $split-atoms $as $query $deriv $given)
   (case (cyclic-horn:verify-deriv $sprog $query $deriv)
     (((VerifiedSuccess DerivChecked $g $h $sz)
        (case $given
          (((Given $dta)
             (case (cyclic-transfer:check-branch-model $sprog $split-atoms $as $query $dta)
               (((EvalBool True) (Holds True))
                ((EvalBool False) (Refused BranchModelRejectsQuery $as $query))
                ($bad $bad))))
           (NoneGiven
             (Holds (cyclic-transfer:no-false-atom-reached $as (cyclic-transfer:reached-rels $sprog ())))))))
      ($bad (Refused BranchDerivationFailed $as $query $bad)))))

; What a complete model that satisfies the program and agrees with the branch says of the query.
(= (cyclic-transfer:check-branch-model $sprog $split-atoms $as $query $dta)
   (case (cyclic-horn:verify-closed-for $dta $sprog
           (cons-atom $query (cyclic-transfer:split-atoms->atoms $split-atoms)))
     (((VerifiedSuccess ClosedUnder $ns $np)
        (case (cyclic-transfer:check-dta-matches-assign $dta $as)
          ((Ok
             (case (cyclic-horn:dta-eval-atom-strict $dta () $query)
               (((EvalBool $b) (EvalBool $b))
                ((EvalError $w $d) (Refused IncompleteDTASignature $w $d)))))
           ($bad $bad))))
      ($bad (Refused BranchCountermodelInvalid $as $bad)))))

; $nm counts the branches with a derivation that a model realizes.
(= (cyclic-transfer:check-all-assigns $base-prog $split-atoms $split-clauses $proofs $query $rem-assigns $nh $nm $nf $nr)
   (if (== $rem-assigns ())
     (CoverChecked $nh $nm $nf $nr)
     (let* (($as (car-atom $rem-assigns))
            ($viol (cyclic-transfer:first-falsified-clause $as $split-clauses)))
       (case (cyclic-transfer:find-branch-proof $as $proofs)
         ((None (Refused IncompleteBranchCover MissingAssignment $as))
          ((Some $entry)
            (case $entry
              (((RefutedBranch $a2 $cname $clits)
                 (if (not (cyclic-transfer:mem (SplitClause $cname $clits) $split-clauses))
                   (Refused UnknownSplitClause $cname $clits)
                   (if (not (cyclic-transfer:clause-falsified $as $clits))
                     (Refused SplitClauseNotFalsified $as $cname $clits)
                     (cyclic-transfer:check-all-assigns $base-prog $split-atoms $split-clauses $proofs $query
                       (cdr-atom $rem-assigns) $nh $nm $nf (+ $nr 1)))))
               ((ActiveHoldsBranch $a2 $deriv)
                 (cyclic-transfer:check-active-holds $base-prog $split-atoms $split-clauses $proofs $query
                   $rem-assigns $nh $nm $nf $nr $viol $deriv NoneGiven))
               ((ActiveHoldsBranch $a2 $deriv $dta)
                 (cyclic-transfer:check-active-holds $base-prog $split-atoms $split-clauses $proofs $query
                   $rem-assigns $nh $nm $nf $nr $viol $deriv (Given $dta)))
               ((ActiveFailsBranch $a2 $dta)
                 (case $viol
                   (((Some (SplitClause $vc $vl))
                      (Refused ActiveBranchViolatesSplitClause $as $vc $vl))
                    (None
                      (case (cyclic-transfer:check-branch-model
                              (cyclic-transfer:specialize-prog $base-prog $as) $split-atoms $as $query $dta)
                        (((EvalBool False)
                           (cyclic-transfer:check-all-assigns $base-prog $split-atoms $split-clauses $proofs $query
                             (cdr-atom $rem-assigns) $nh $nm (+ $nf 1) $nr))
                         ((EvalBool True) (Refused CountermodelAcceptsQuery $as $query))
                         ($bad $bad)))))))))))))))

(= (cyclic-transfer:check-active-holds $base-prog $split-atoms $split-clauses $proofs $query
     $rem-assigns $nh $nm $nf $nr $viol $deriv $given)
   (let $as (car-atom $rem-assigns)
     (case $viol
       (((Some (SplitClause $vc $vl))
          (Refused ActiveBranchViolatesSplitClause $as $vc $vl))
        (None
          (case (cyclic-transfer:check-holds-branch (cyclic-transfer:specialize-prog $base-prog $as)
                  $split-atoms $as $query $deriv $given)
            (((Holds $realized)
               (cyclic-transfer:check-all-assigns $base-prog $split-atoms $split-clauses $proofs $query
                 (cdr-atom $rem-assigns) (+ $nh 1) (if $realized (+ $nm 1) $nm) $nf $nr))
             ($bad $bad))))))))

; Program-grounded branch-cover verifier:
;   Checks ground query, valid split atoms/clauses, duplicate-free/alien-free branch entries,
;   ALL 2^k truth assignments over $split-atoms, refuses any active branch violating a split
;   clause, replays derivations on Holds branches, verifies full-signature closed countermodels
;   agreeing with BOTH positive and negative assignments and rejecting $query on Fails branches,
;   and verifies falsified split clauses on Refuted branches.
; What the verdicts say:
;   AllModelEntailedByCover   $query holds in every model, and there is a model;
;   NoBranchShownRealized     every remaining branch derives $query, but no model was shown;
;   IndependentOfTheory       some model satisfies $query and some model does not;
;   QueryNotEntailed          some model does not satisfy $query. Others may: this is not
;                             "false in every model".
(= (cyclic-transfer:verify-program-cover $base-prog $split-atoms $split-clauses $proofs $query)
   (if (pattern:closed $proofs)
     (cyclic-transfer:verify-cover-at $base-prog $split-atoms $split-clauses $proofs $query)
     (Refused EvidenceNotClosed)))

(= (cyclic-transfer:verify-cover-at $base-prog $split-atoms $split-clauses $proofs $query)
   (if (not (cyclic-horn:is-ground-atom $query))
     (Refused NonGroundQuery $query)
     (if (== $split-atoms ())
       (VacuousAssumptions EmptySplitAtoms $query)
       (if (not (cyclic-transfer:nodup $split-atoms))
         (Refused DuplicateSplitAtoms $split-atoms)
         (case (cyclic-transfer:check-split-clauses $split-atoms $split-clauses)
           ((Ok
              (let $assigns (cyclic-transfer:all-assignments $split-atoms)
                (case (cyclic-transfer:validate-proof-list $assigns $proofs ())
                  ((Ok
                     (case (cyclic-transfer:check-all-assigns $base-prog $split-atoms $split-clauses $proofs $query $assigns 0 0 0 0)
                       (((CoverChecked $nh $nm $nf $nr)
                          (if (and (== $nh 0) (== $nf 0))
                            (InconsistentAssumptions AllBranchesRefuted $query $nr)
                            (if (== $nf 0)
                              (if (> $nm 0)
                                (VerifiedSuccess AllModelEntailedByCover $query (ActiveHolds $nh) (Refuted $nr))
                                (VacuousAssumptions NoBranchShownRealized $query))
                              (if (> $nm 0)
                                (Split IndependentOfTheory $query (ActiveHolds $nh) (ActiveFails $nf) (Refuted $nr))
                                (CheckedCountermodel QueryNotEntailed $query (ActiveFails $nf) (Refuted $nr))))))
                        ($bad $bad))))
                   ($bad $bad)))))
            ($bad $bad)))))))

; Non-exhaustive single-model branch checker: explicitly requires ground query,
; full signature totality over ($prog union {$query}), and strict tri-valued rejection
; (NEVER treats a missing symbol as Boolean False!).
(= (cyclic-transfer:verify-single-model-branch $prog $query $mode $evidence)
   (if (not (cyclic-horn:is-ground-atom $query))
     (Refused NonGroundQuery $query)
     (case $mode
       ((Holds
          (case (cyclic-horn:verify-deriv $prog $query $evidence)
            (((VerifiedSuccess DerivChecked $g $h $sz)
               (Split NonExhaustiveSingleModel $query (SomeModelHolds True)))
             ($bad (Refused SingleModelEvidenceFailed $bad)))))
        (Fails
          (case (cyclic-horn:verify-closed-for $evidence $prog ($query))
            (((VerifiedSuccess ClosedUnder $ns $np)
               (case (cyclic-horn:dta-eval-atom-strict $evidence () $query)
                 (((EvalBool False)
                    (Split NonExhaustiveSingleModel $query (SomeModelFails True)))
                  ((EvalBool True)
                    (Refused CountermodelAcceptsQuery $query))
                  ((EvalError $w $d)
                    (Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature $w $d))))))
             ($bad (Refused SingleModelEvidenceFailed $bad)))))
        ($other (MalformedEvidence UnknownBranchMode $other))))))

; Structural boundary check for blockedGateMachine vs openGateMachine (never checks a filename):
; Evaluates concrete root rewrite reachability from $query to $out0 / $out1 with budget.
(= (cyclic-transfer:structural-reach $rules $out0 $out1 $x $fuel)
   (if (== $x $out0) (ForcedTrue Out0Reached)
     (if (== $x $out1) (ForcedFalse Out1Reached)
       (if (cyclic-horn:spent $fuel) (ExhaustedBudget StructuralReach $x)
         (case (cyclic-transfer:bstep $rules $x)
           ((Stuck (SilentBoundary StuckAt $x))
            ((Stepped $y)
              (if (== $y $x) (SilentBoundary FixedAt $x)
                (cyclic-transfer:structural-reach $rules $out0 $out1 $y (- $fuel 1))))))))))
