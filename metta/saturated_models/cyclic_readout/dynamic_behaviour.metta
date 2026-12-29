; dynamic-behaviour: Observer-indexed dynamic behavioural types over persistent
; model handles, generic finite-depth trace quotient discovery, higher-order
; observer descent checking, transitive proof invalidation, coarsening/refinement
; reuse, lossy-quotient refusal, and differential evaluation for Relay.
;
; A handle keeps evidence, not verdicts. An answer that was found before is used again
; only for the same question (formula, captured values, start state), and only after its
; evidence was checked against the source and the observers as they are at that moment.
; The identifier of an entry says where to look, nothing more.
;
; Every exported name begins with `dynamic-behaviour:`.
; Private imports only; never imports `cyclic-producer`; `&self` remains unchanged.

!(import! &self pattern)
!(import! &self cyclic-mu)
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)

; ------------------------------------------------------------------ list helpers

(= (dynamic-behaviour:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True
       (dynamic-behaviour:mem $x (cdr-atom $xs)))))

(= (dynamic-behaviour:add-uniq $x $xs)
   (if (dynamic-behaviour:mem $x $xs) $xs (cons-atom $x $xs)))

; A tuple whose first part is data is built part by part. Written as ($x $y) it would be a
; call if the client has a function with the name that $x holds.
(= (dynamic-behaviour:only $x) (cons-atom $x ()))
(= (dynamic-behaviour:pair $x $y) (cons-atom $x (cons-atom $y ())))

(= (dynamic-behaviour:append $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (dynamic-behaviour:append (cdr-atom $xs) $ys))))

(= (dynamic-behaviour:union $xs $ys)
   (if (== $xs ()) $ys
     (dynamic-behaviour:union (cdr-atom $xs) (dynamic-behaviour:add-uniq (car-atom $xs) $ys))))

(= (dynamic-behaviour:subset $xs $ys)
   (if (== $xs ()) True
     (if (dynamic-behaviour:mem (car-atom $xs) $ys)
       (dynamic-behaviour:subset (cdr-atom $xs) $ys)
       False)))

(= (dynamic-behaviour:set-eq $xs $ys)
   (and (dynamic-behaviour:subset $xs $ys) (dynamic-behaviour:subset $ys $xs)))

(= (dynamic-behaviour:intersect-nonempty $xs $ys)
   (if (== $xs ()) False
     (if (dynamic-behaviour:mem (car-atom $xs) $ys) True
       (dynamic-behaviour:intersect-nonempty (cdr-atom $xs) $ys))))

(= (dynamic-behaviour:natural $x) (cyclic-horn:natural $x))

; Lookup in an association list ((key val) ...).
(= (dynamic-behaviour:assoc $k $al)
   (if (== $al ()) None
     (let $p (car-atom $al)
       (if (== (car-atom $p) $k)
         (Some (car-atom (cdr-atom $p)))
         (dynamic-behaviour:assoc $k (cdr-atom $al))))))

; Update or insert (k v) in an association list.
(= (dynamic-behaviour:assoc-put $k $v $al)
   (if (== $al ()) (dynamic-behaviour:only (dynamic-behaviour:pair $k $v))
     (let $p (car-atom $al)
       (if (== (car-atom $p) $k)
         (cons-atom (dynamic-behaviour:pair $k $v) (cdr-atom $al))
         (cons-atom $p (dynamic-behaviour:assoc-put $k $v (cdr-atom $al)))))))

; Add $rep to the representative bucket for $q in (($q ($reps ...)) ...).
(= (dynamic-behaviour:rep-add $q $rep $rmap)
   (if (== $rmap ())
     (dynamic-behaviour:only (dynamic-behaviour:pair $q (dynamic-behaviour:only $rep)))
     (let $p (car-atom $rmap)
       (if (== (car-atom $p) $q)
         (let $rs (car-atom (cdr-atom $p))
           (cons-atom (dynamic-behaviour:pair $q (dynamic-behaviour:add-uniq $rep $rs)) (cdr-atom $rmap)))
         (cons-atom $p (dynamic-behaviour:rep-add $q $rep (cdr-atom $rmap)))))))

; ---------------------------------------------------- higher-order observer env

; The answer of a function at a state, if it gives exactly one and this is a Boolean. With two
; answers every later check would pass for one of them, and with none it would vanish.
(= (dynamic-behaviour:ask-one $f $state)
   (let $all (collapse (App $f $state))
     (if (== (count $all) 1)
       (let $v (reflect $all)
         (if (or (== $v True) (== $v False)) (Seen $v) (NoBoolean $v)))
       (NoBoolean (Answers (count $all))))))

; An observer environment is an association list of (label (fn state ...)).
; A label without an observer, or an observer without a Boolean answer, is refused. It must
; not count as False, for then its negation would be evidence of absence.
(= (dynamic-behaviour:observe $obs-env $label $state)
   (case (dynamic-behaviour:assoc $label $obs-env)
     (((Some $pred-fn)
        (case (dynamic-behaviour:ask-one $pred-fn $state)
          (((Seen $v) (Seen $v))
           ((NoBoolean $v) (Refused ObserverGaveNoBoolean $label $state $v)))))
      (None (Refused NoObserverForLabel $label)))))

; Evaluating an observer environment on ($label, $state) returns a Bool or a refusal.
(= (dynamic-behaviour:eval-obs-env $obs-env $label $state)
   (case (dynamic-behaviour:observe $obs-env $label $state)
     (((Seen $v) $v)
      ($bad $bad))))

; Build a standard curried observer (fn label (fn state ...)) from $obs-env.
(= (dynamic-behaviour:env->obs-fn $obs-env)
   (fn l (fn s (dynamic-behaviour:eval-obs-env $obs-env l s))))

; Compute observation bit tuple for state $s across ordered $labels.
(= (dynamic-behaviour:obs-tuple $obs-env $labels $s)
   (if (== $labels ()) ()
     (cons-atom
       (dynamic-behaviour:eval-obs-env $obs-env (car-atom $labels) $s)
       (dynamic-behaviour:obs-tuple $obs-env (cdr-atom $labels) $s))))

; The same as (Bits TUPLE), or the first refusal.
(= (dynamic-behaviour:observe-all $obs-env $labels $s)
   (if (== $labels ()) (Bits ())
     (case (dynamic-behaviour:observe $obs-env (car-atom $labels) $s)
       (((Seen $v)
          (case (dynamic-behaviour:observe-all $obs-env (cdr-atom $labels) $s)
            (((Bits $vs) (Bits (cons-atom $v $vs)))
             ($bad $bad))))
        ($bad $bad)))))

(= (dynamic-behaviour:check-observers $obs-env $labels $states)
   (if (== $states ()) Ok
     (case (dynamic-behaviour:observe-all $obs-env $labels (car-atom $states))
       (((Bits $vs) (dynamic-behaviour:check-observers $obs-env $labels (cdr-atom $states)))
        ($bad $bad)))))

; Check whether a single higher-order predicate $pred-fn : (fn s -> Bool)
; is constant on every equivalence class in $rep-map.
; Returns (Descends (($q $val) ...)) or (SplitsClass $q ($s1 $v1) ($s2 $v2)), or a refusal
; for a class without a representative and for an answer that is not a Boolean.
(= (dynamic-behaviour:check-bucket-const $q $pred-fn $reps $first-s $first-v)
   (if (== $reps ()) (BucketConst $first-v)
     (let $s (car-atom $reps)
       (case (dynamic-behaviour:ask-one $pred-fn $s)
         (((Seen $v)
            (if (== $v $first-v)
              (dynamic-behaviour:check-bucket-const $q $pred-fn (cdr-atom $reps) $first-s $first-v)
              (SplitsClass $q (dynamic-behaviour:pair $first-s $first-v) (dynamic-behaviour:pair $s $v))))
          ((NoBoolean $v) (Refused PredicateGaveNoBoolean $s $v)))))))

(= (dynamic-behaviour:check-ho-descent-loop $pred-fn $rep-map $acc)
   (if (== $rep-map ()) (Descends $acc)
     (let* (($p (car-atom $rep-map))
            ($q (car-atom $p))
            ($reps (car-atom (cdr-atom $p))))
       (if (== $reps ())
         (Refused NoRepresentative $q)
         (let $s0 (car-atom $reps)
           (case (dynamic-behaviour:ask-one $pred-fn $s0)
             (((Seen $v0)
                (case (dynamic-behaviour:check-bucket-const $q $pred-fn (cdr-atom $reps) $s0 $v0)
                  (((BucketConst $v)
                     (dynamic-behaviour:check-ho-descent-loop $pred-fn (cdr-atom $rep-map)
                       (cons-atom (dynamic-behaviour:pair $q $v) $acc)))
                   ($split $split))))
              ((NoBoolean $v) (Refused PredicateGaveNoBoolean $s0 $v)))))))))

(= (dynamic-behaviour:check-ho-descent $pred-fn $rep-map)
   (dynamic-behaviour:check-ho-descent-loop $pred-fn $rep-map ()))

; Lookup induced quotient valuation from a quotient table (($label (($q $bool) ...)) ...).
(= (dynamic-behaviour:qobs-lookup $qobs-tbl $label $q)
   (case (dynamic-behaviour:assoc $label $qobs-tbl)
     (((Some $qvals)
        (case (dynamic-behaviour:assoc $q $qvals)
          (((Some $b) $b)
           (None False))))
      (None False))))

(= (dynamic-behaviour:qobs-fn $qobs-tbl)
   (fn l (fn q (dynamic-behaviour:qobs-lookup $qobs-tbl l q))))

; Build quotient observation table for all $labels against $rep-map.
; Fails immediately with (ObserverSplit $label $q ($s1 $v1) ($s2 $v2)) if any label
; splits any equivalence class.
(= (dynamic-behaviour:build-qobs-table $obs-env $labels $rep-map $acc)
   (if (== $labels ()) (OkQObs $acc)
     (let $lbl (car-atom $labels)
       (case (dynamic-behaviour:assoc $lbl $obs-env)
         (((Some $pred)
            (case (dynamic-behaviour:check-ho-descent $pred $rep-map)
              (((Descends $qvals)
                 (dynamic-behaviour:build-qobs-table $obs-env (cdr-atom $labels) $rep-map
                   (cons-atom (dynamic-behaviour:pair $lbl $qvals) $acc)))
               ((SplitsClass $q $p1 $p2)
                 (ObserverSplit $lbl $q $p1 $p2))
               ($bad $bad))))
          (None (Refused NoObserverForLabel $lbl)))))))

; ------------------------ generic finite-depth trace quotient discovery (rules)

; Compute the exact observation bit-word for a single BTree $t under $rules
; with checked depth bound $bound.
; If $t is NOT deadlocked after $bound steps, returns (DepthExceeded $cur $bound)
; rather than silently truncating!
(= (dynamic-behaviour:trace-word-checked $rules $bound $obs-env $labels $t)
   (case (dynamic-behaviour:observe-all $obs-env $labels $t)
     (((Bits $bit)
        (case (cyclic-transfer:bstep $rules $t)
          ((Stuck (OkWord (dynamic-behaviour:only $bit)))
           ((Stepped $next)
             (if (<= $bound 0)
               (DepthExceeded $t 0)
               (case (dynamic-behaviour:trace-word-checked $rules (- $bound 1) $obs-env $labels $next)
                 (((OkWord $rest) (OkWord (cons-atom $bit $rest)))
                  ((DepthExceeded $u $rem) (DepthExceeded $u $bound))
                  ($bad $bad))))))))
      ($bad $bad))))

; Collect all trace words, edges, and representative buckets along the run of $t.
(= (dynamic-behaviour:harvest-run $rules $bound $obs-env $labels $t $states $edges $rmap)
   (case (dynamic-behaviour:trace-word-checked $rules $bound $obs-env $labels $t)
     (((DepthExceeded $u $b) (Refused DepthBoundExceeded $u $b))
      ((OkWord $w)
        (let* (($st1 (dynamic-behaviour:add-uniq $w $states))
               ($rm1 (dynamic-behaviour:rep-add $w $t $rmap)))
          (case (cyclic-transfer:bstep $rules $t)
            ((Stuck (HarvestOk $st1 $edges $rm1))
             ((Stepped $next)
               (let* (($tl (cdr-atom $w))
                      ($e1 (dynamic-behaviour:add-uniq (Edge $w go $tl) $edges)))
                 (dynamic-behaviour:harvest-run $rules (- $bound 1) $obs-env $labels $next $st1 $e1 $rm1)))))))
      ($bad $bad))))

(= (dynamic-behaviour:harvest-seeds $rules $bound $obs-env $labels $seeds $states $edges $rmap)
   (if (== $seeds ()) (HarvestOk $states $edges $rmap)
     (case (dynamic-behaviour:harvest-run $rules $bound $obs-env $labels (car-atom $seeds) $states $edges $rmap)
       (((HarvestOk $st1 $ed1 $rm1)
          (dynamic-behaviour:harvest-seeds $rules $bound $obs-env $labels (cdr-atom $seeds) $st1 $ed1 $rm1))
        ($bad $bad)))))

; Build word quotient observation table directly from discovered word states
; (head bit tuple of each word matches $labels positionally).
(= (dynamic-behaviour:nth-elem $n $xs)
   (if (<= $n 0) (car-atom $xs)
     (dynamic-behaviour:nth-elem (- $n 1) (cdr-atom $xs))))

(= (dynamic-behaviour:word-qvals-for-idx $idx $qstates)
   (if (== $qstates ()) ()
     (let* (($w (car-atom $qstates))
            ($hd (car-atom $w))
            ($b (dynamic-behaviour:nth-elem $idx $hd)))
       (cons-atom (dynamic-behaviour:pair $w $b) (dynamic-behaviour:word-qvals-for-idx $idx (cdr-atom $qstates))))))

(= (dynamic-behaviour:build-word-qobs $labels $idx $qstates)
   (if (== $labels ()) ()
     (cons-atom
       (dynamic-behaviour:pair (car-atom $labels) (dynamic-behaviour:word-qvals-for-idx $idx $qstates))
       (dynamic-behaviour:build-word-qobs (cdr-atom $labels) (+ $idx 1) $qstates))))

; Generic finite-depth trace quotient discovery from arbitrary deterministic rewrite rules!
; Never uses a hardcoded example table: steps $seeds through $rules up to $bound,
; refuses if any seed exceeds $bound without deadlocking, and constructs the exact
; word-tail quotient LTS, observation table and representative map. The representative map
; is the projection too: no function that captures the rules is made.
(= (dynamic-behaviour:discover-trace-quotient $rules $seeds $bound $obs-env $labels)
   (case (dynamic-behaviour:check-source $rules $seeds $labels)
     ((Ok
        (if (not (dynamic-behaviour:natural $bound)) (Refused BoundIsNoNatural $bound)
          (case (cyclic-transfer:check-brules $rules)
            ((Ok
               (case (dynamic-behaviour:harvest-seeds $rules $bound $obs-env $labels $seeds () () ())
                 (((HarvestOk $qstates $qedges $rmap)
                    (DiscoveredQuotient (LTS $qstates (go) $qedges)
                      (dynamic-behaviour:build-word-qobs $labels 0 $qstates) $rmap (size-atom $qstates)))
                  ($bad $bad))))
             ($bad $bad)))))
      ($bad $bad))))

; A schematic variable in a source stands for nothing in particular.
(= (dynamic-behaviour:check-source $source $seeds $labels)
   (if (and (pattern:closed $source) (and (pattern:closed $seeds) (pattern:closed $labels))) Ok
     (Refused SourceNotClosed)))

; ------------------------ finite LTS quotient discovery (Paige-Tarjan partition)

; Compute signature of concrete state $s relative to current partition map $pmap:
;   ((obs-tuple $s) ((action (sorted-unique target-classes)) ...))
(= (dynamic-behaviour:lts-succ-classes $s $act $edges $pmap $acc)
   (if (== $edges ()) $acc
     (case (car-atom $edges)
       (((Edge $u $a $v)
          (if (and (== $u $s) (== $a $act))
            (let $cv (case (dynamic-behaviour:assoc $v $pmap) (((Some $c) $c) (None $v)))
              (dynamic-behaviour:lts-succ-classes $s $act (cdr-atom $edges) $pmap
                (dynamic-behaviour:add-uniq $cv $acc)))
            (dynamic-behaviour:lts-succ-classes $s $act (cdr-atom $edges) $pmap $acc)))
        ($other (dynamic-behaviour:lts-succ-classes $s $act (cdr-atom $edges) $pmap $acc))))))

(= (dynamic-behaviour:lts-act-sigs $s $actions $edges $pmap)
   (if (== $actions ()) ()
     (let $a (car-atom $actions)
       (cons-atom
         (dynamic-behaviour:pair $a (dynamic-behaviour:lts-succ-classes $s $a $edges $pmap ()))
         (dynamic-behaviour:lts-act-sigs $s (cdr-atom $actions) $edges $pmap)))))

; Check set-equality of two action-signature lists (order-insensitive on target class sets).
(= (dynamic-behaviour:act-sigs-eq $s1 $s2)
   (if (== $s1 ()) (== $s2 ())
     (if (== $s2 ()) False
       (let* (($p1 (car-atom $s1))
              ($p2 (car-atom $s2)))
         (if (and (== (car-atom $p1) (car-atom $p2))
                  (dynamic-behaviour:set-eq (car-atom (cdr-atom $p1)) (car-atom (cdr-atom $p2))))
           (dynamic-behaviour:act-sigs-eq (cdr-atom $s1) (cdr-atom $s2))
           False)))))

(= (dynamic-behaviour:sig-eq (Sig $o1 $a1) (Sig $o2 $a2))
   (and (== $o1 $o2) (dynamic-behaviour:act-sigs-eq $a1 $a2)))

; Assign canonical class IDs to states sharing equal signatures.
(= (dynamic-behaviour:find-sig-class $sig $sig-table)
   (if (== $sig-table ()) None
     (let $p (car-atom $sig-table)
       (if (dynamic-behaviour:sig-eq $sig (car-atom $p))
         (Some (car-atom (cdr-atom $p)))
         (dynamic-behaviour:find-sig-class $sig (cdr-atom $sig-table))))))

(= (dynamic-behaviour:refine-partition-pass $states $actions $edges $obs-env $labels $pmap $sig-tbl $next-id $new-pmap)
   (if (== $states ()) (PartPass $new-pmap $next-id)
     (let* (($s (car-atom $states))
            ($sig (Sig (dynamic-behaviour:obs-tuple $obs-env $labels $s)
                       (dynamic-behaviour:lts-act-sigs $s $actions $edges $pmap))))
       (case (dynamic-behaviour:find-sig-class $sig $sig-tbl)
         (((Some $cid)
            (dynamic-behaviour:refine-partition-pass (cdr-atom $states) $actions $edges $obs-env $labels $pmap
              $sig-tbl $next-id (cons-atom (dynamic-behaviour:pair $s $cid) $new-pmap)))
          (None
            (let $cid (QClass $next-id)
              (dynamic-behaviour:refine-partition-pass (cdr-atom $states) $actions $edges $obs-env $labels $pmap
                (cons-atom (dynamic-behaviour:pair $sig $cid) $sig-tbl) (+ $next-id 1)
                (cons-atom (dynamic-behaviour:pair $s $cid) $new-pmap)))))))))

(= (dynamic-behaviour:init-pmap $states)
   (if (== $states ()) ()
     (cons-atom (dynamic-behaviour:pair (car-atom $states) (QClass 0))
       (dynamic-behaviour:init-pmap (cdr-atom $states)))))

(= (dynamic-behaviour:refine-partition-fix $states $actions $edges $obs-env $labels $pmap $prev-n)
   (case (dynamic-behaviour:refine-partition-pass $states $actions $edges $obs-env $labels $pmap () 0 ())
     (((PartPass $pmap1 $n1)
        (if (== $n1 $prev-n)
          (PartFixed $pmap1 $n1)
          (dynamic-behaviour:refine-partition-fix $states $actions $edges $obs-env $labels $pmap1 $n1))))))

(= (dynamic-behaviour:build-rep-map-from-pmap $pmap $acc)
   (if (== $pmap ()) $acc
     (let* (($p (car-atom $pmap))
            ($s (car-atom $p))
            ($q (car-atom (cdr-atom $p))))
       (dynamic-behaviour:build-rep-map-from-pmap (cdr-atom $pmap)
         (dynamic-behaviour:rep-add $q $s $acc)))))

(= (dynamic-behaviour:pmap-classes $pmap $acc)
   (if (== $pmap ()) $acc
     (let $q (car-atom (cdr-atom (car-atom $pmap)))
       (dynamic-behaviour:pmap-classes (cdr-atom $pmap) (dynamic-behaviour:add-uniq $q $acc)))))

(= (dynamic-behaviour:project-edges $edges $pmap $acc)
   (if (== $edges ()) $acc
     (case (car-atom $edges)
       (((Edge $u $a $v)
          (let* (($qu (case (dynamic-behaviour:assoc $u $pmap) (((Some $x) $x) (None $u))))
                 ($qv (case (dynamic-behaviour:assoc $v $pmap) (((Some $x) $x) (None $v)))))
            (dynamic-behaviour:project-edges (cdr-atom $edges) $pmap
              (dynamic-behaviour:add-uniq (Edge $qu $a $qv) $acc))))
        ($other (dynamic-behaviour:project-edges (cdr-atom $edges) $pmap $acc))))))

(= (dynamic-behaviour:discover-lts-quotient (LTS $states $actions $edges) $obs-env $labels)
   (case (case (dynamic-behaviour:check-source $edges $states $labels)
           ((Ok (cyclic-mu:check-lts-wf (LTS $states $actions $edges)))
            ($bad $bad)))
     (((Refused $t) (Refused $t))
      ((Refused $t $a) (Refused $t $a))
      ((Refused $t $a $b) (Refused $t $a $b))
      (Ok
        (case (dynamic-behaviour:check-observers $obs-env $labels $states)
          ((Ok
             (case (dynamic-behaviour:refine-partition-fix $states $actions $edges $obs-env $labels
                     (dynamic-behaviour:init-pmap $states) 0)
               (((PartFixed $pmap $n)
                  (let* (($qstates (dynamic-behaviour:pmap-classes $pmap ()))
                         ($qedges (dynamic-behaviour:project-edges $edges $pmap ()))
                         ($rmap (dynamic-behaviour:build-rep-map-from-pmap $pmap ())))
                    (case (dynamic-behaviour:build-qobs-table $obs-env $labels $rmap ())
                      (((OkQObs $qobs)
                         (DiscoveredQuotient (LTS $qstates $actions $qedges) $qobs $rmap
                           (size-atom $qstates)))
                       ($bad $bad))))))))
           ($bad $bad)))))))

; -------------------- concrete finite-depth evaluation via cyclic-mu:tarski-holds
; Reuses cyclic-mu's existing Tarski evaluator directly (no second evaluator!).

(= (dynamic-behaviour:build-rule-run-lts-loop $rules $bound $t $states $edges)
   (let $st1 (dynamic-behaviour:add-uniq $t $states)
     (case (cyclic-transfer:bstep $rules $t)
       ((Stuck (OkRunLTS (LTS $st1 (go) $edges)))
        ((Stepped $next)
          (if (<= $bound 0) (Refused DepthBoundExceeded $t 0)
            (dynamic-behaviour:build-rule-run-lts-loop $rules (- $bound 1) $next $st1
              (dynamic-behaviour:add-uniq (Edge $t go $next) $edges))))))))

(= (dynamic-behaviour:rule-run $rules $bound $start)
   (if (dynamic-behaviour:natural $bound)
     (dynamic-behaviour:build-rule-run-lts-loop $rules $bound $start () ())
     (Refused BoundIsNoNatural $bound)))

(= (dynamic-behaviour:eval-rules-direct $rules $bound $obs-env $phi $start)
   (case (dynamic-behaviour:rule-run $rules $bound $start)
     (((OkRunLTS $rlts)
        (let $res (cyclic-mu:tarski-holds $rlts (dynamic-behaviour:env->obs-fn $obs-env) $phi $start)
          (if (or (== $res True) (== $res False)) (OkDirect $res) $res)))
      ($bad $bad))))

; ------------------------------------------------------- persistent ModelHandle

; (ModelHandle $kind $source $obs-env $labels $qlts $qobs $rmap $cache)
;   $kind    FiniteLTS | RuleSys
;   $source  (LTS ...) | (RuleSpec $rules $seeds $bound)     the source itself
;            (SourceDropped $seeds)    no source; the covered states and the observers remain
;            (SourceErased $seeds)     no source; see dynamic-behaviour:erase-source
;   $rmap    (($class ($state ...)) ...): which covered states each class stands for. This is
;            the projection, and the only table of states in the handle.
;   $cache   (CachedProof $qid $phi $start $model $graph $needs) entries, newest first
; The source is held in one place only, so dropping it leaves no second copy behind.

; Construct a persistent handle from a finite LTS source.
(= (dynamic-behaviour:make-lts-handle $lts $obs-env $active-labels)
   (case (dynamic-behaviour:discover-lts-quotient $lts $obs-env $active-labels)
     (((DiscoveredQuotient $qlts $qobs $rmap $qcount)
        (OkHandle (ModelHandle FiniteLTS $lts $obs-env $active-labels $qlts $qobs $rmap ()) $qcount))
      ($bad $bad))))

; Construct a persistent handle from a deterministic rewrite RuleSys source.
(= (dynamic-behaviour:make-rules-handle $rules $seeds $bound $obs-env $active-labels)
   (case (dynamic-behaviour:discover-trace-quotient $rules $seeds $bound $obs-env $active-labels)
     (((DiscoveredQuotient $qlts $qobs $rmap $qcount)
        (OkHandle
          (ModelHandle RuleSys (RuleSpec $rules $seeds $bound) $obs-env $active-labels
            $qlts $qobs $rmap ())
          $qcount))
      ($bad $bad))))

; Create a lossy quotient handle by forgetting the concrete source (cannot split itself!).
; The covered states, their classes, the observers and the evidence stay.
(= (dynamic-behaviour:drop-source (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache))
   (ModelHandle $sk
     (case $sd
       (((RuleSpec $rules $seeds $bound) (SourceDropped $seeds))
        ((LTS $ss $as $es) (SourceDropped $ss))
        ($gone $gone)))
     $obs-env $labels $qlts $qobs $rmap $cache))

; Accessors.
(= (dynamic-behaviour:quotient-size (ModelHandle $sk $sd $oe $ls (LTS $qs $qa $qe) $qo $rm $ca))
   (size-atom $qs))

(= (dynamic-behaviour:quotient-lts (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca))
   $qlts)

(= (dynamic-behaviour:quotient-obs (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca))
   $qo)

(= (dynamic-behaviour:cached-proofs (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca))
   $ca)

(= (dynamic-behaviour:with-cache (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca) $cache)
   (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $cache))

(= (dynamic-behaviour:domain-kind (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca))
   (if (== $sk FiniteLTS) ExactFiniteLTSDomain SeedBoundedRuleDomain))

; What an answer of this handle rests on: the source as it is now, or only what was kept
; when the source was last read.
(= (dynamic-behaviour:basis (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca))
   (case $sd
     (((RuleSpec $rules $seeds $bound) CurrentSource)
      ((LTS $ss $as $es) CurrentSource)
      ($gone RetainedSummary))))

; The class of a covered state, read from the representatives: (Some $class) or None.
(= (dynamic-behaviour:class-in $rmap $s)
   (if (== $rmap ()) None
     (let $p (car-atom $rmap)
       (if (dynamic-behaviour:mem $s (car-atom (cdr-atom $p)))
         (Some (car-atom $p))
         (dynamic-behaviour:class-in (cdr-atom $rmap) $s)))))

(= (dynamic-behaviour:class-fn $rmap)
   (fn s (case (dynamic-behaviour:class-in $rmap s)
     (((Some $q) $q)
      (None (NoClass s))))))

(= (dynamic-behaviour:state-covered (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca) $s)
   (not (== (dynamic-behaviour:class-in $rm $s) None)))

(= (dynamic-behaviour:project-checked (ModelHandle $sk $sd $oe $ls $qlts $qo $rm $ca) $s)
   (case (dynamic-behaviour:class-in $rm $s)
     (((Some $q) (OkProj $q))
      (None (Refused OutsideRepresentedDomain $s
              (if (== $sk FiniteLTS) ExactFiniteLTSDomain SeedBoundedRuleDomain))))))

(= (dynamic-behaviour:project $handle $s)
   (case (dynamic-behaviour:project-checked $handle $s)
     (((OkProj $q) $q)
      ($bad $bad))))

; Collect all concrete reps from $rmap.
(= (dynamic-behaviour:all-reps $rmap)
   (if (== $rmap ()) ()
     (dynamic-behaviour:union
       (car-atom (cdr-atom (car-atom $rmap)))
       (dynamic-behaviour:all-reps (cdr-atom $rmap)))))

; ------------------------------------------------- questions: formula and start state

; Check all higher-order (pred $fn) closures appearing in $phi for descent through $rmap.
(= (dynamic-behaviour:check-all-ho-preds $preds $rmap)
   (if (== $preds ()) OkHOPreds
     (case (dynamic-behaviour:check-ho-descent (car-atom $preds) $rmap)
       (((Descends $qvals) (dynamic-behaviour:check-all-ho-preds (cdr-atom $preds) $rmap))
        ((SplitsClass $q $p1 $p2) (Refused HigherOrderPredicateSplitsClass $q $p1 $p2))
        ($bad $bad)))))

; Check every (obs $lbl) used in $phi is actively observed in $active-labels.
(= (dynamic-behaviour:check-labels-observed $used $active)
   (if (== $used ()) OkLabels
     (let $l (car-atom $used)
       (if (dynamic-behaviour:mem $l $active)
         (dynamic-behaviour:check-labels-observed (cdr-atom $used) $active)
         (Refused UnobservedLabel $l)))))

; An action that the system does not have is not an action without successors.
(= (dynamic-behaviour:check-actions-known $used $actions)
   (if (== $used ()) OkActions
     (let $a (car-atom $used)
       (if (dynamic-behaviour:mem $a $actions)
         (dynamic-behaviour:check-actions-known (cdr-atom $used) $actions)
         (Refused UnknownAction $a)))))

; Is a formula closed? What its predicates do inside is their own affair: a function may well
; have pattern variables.
(= (dynamic-behaviour:closed-formula-cut $cut)
   (case (scope:view $cut)
     (((Leaf $x) (not (== (get-metatype $x) Variable)))
      ((Bound $i) True)
      ((Children $parts)
        (if (and (not (== $parts ())) (== (scope:view (car-atom $parts)) (Leaf pred))) True
          (foldl-atom $parts True $ok $part
            (if $ok (dynamic-behaviour:closed-formula-cut $part) False))))
      ($other False))))
(= (dynamic-behaviour:closed-formula $phi)
   (dynamic-behaviour:closed-formula-cut (Contextual 0 $phi)))

; Read a question against the vocabulary of the handle: the start is covered, the formula is
; closed and well formed, its labels are observed, its actions exist and its predicates are
; constant on the classes. Returns (Reads $labels $preds) or the first refusal.
(= (dynamic-behaviour:read-question
     (ModelHandle $sk $sd $obs-env $labels (LTS $qs $actions $qe) $qobs $rmap $cache) $phi $start)
   (if (== (dynamic-behaviour:class-in $rmap $start) None)
     (Refused OutsideRepresentedDomain $start
       (if (== $sk FiniteLTS) ExactFiniteLTSDomain SeedBoundedRuleDomain))
     (if (not (dynamic-behaviour:closed-formula $phi))
       (Refused QuestionNotClosed $phi)
       (case (cyclic-mu:compile $phi)
         (((Compiled $nodes $md)
            (let* (($used (cyclic-mu:nodes-obs-labels $nodes ()))
                   ($preds (cyclic-mu:nodes-preds $nodes ())))
              (case (dynamic-behaviour:check-labels-observed $used $labels)
                ((OkLabels
                   (case (dynamic-behaviour:check-actions-known (cyclic-mu:nodes-actions $nodes ()) $actions)
                     ((OkActions
                        (case $sd
                          (((SourceErased $seeds)
                             (if (== $preds ()) (Reads $used ())
                               (Refused PredicateNeedsConcreteStates SourceErased)))
                           ($other
                             (case (dynamic-behaviour:check-all-ho-preds $preds $rmap)
                               ((OkHOPreds (Reads $used $preds))
                                ($bad $bad)))))))
                      ($bad $bad))))
                 ($bad $bad)))))
          ($err $err))))))

; Lift a higher-order (pred $fn) in $phi to a quotient predicate via $rmap (picking first rep).
; Uses structural cons-atom rebuilding so `and`/`or`/`not` syntax is never prematurely evaluated!
; ONLY sound AFTER check-all-ho-preds succeeds (so all reps in $q agree!).
(= (dynamic-behaviour:rep-of $q $rmap)
   (case (dynamic-behaviour:assoc $q $rmap)
     (((Some $reps) (if (== $reps ()) None (Some (car-atom $reps))))
      (None None))))

(= (dynamic-behaviour:lift-formula-to-quotient $phi $rmap)
   (if (not (== (get-metatype $phi) Expression))
     $phi
     (if (== $phi ()) ()
       (let $hd (car-atom $phi)
         (if (== $hd pred)
           (let $fn (index-atom $phi 1)
             (cons-atom pred
               (cons-atom
                 (fn q
                   (case (dynamic-behaviour:rep-of q $rmap)
                     (((Some $r)
                        (case (dynamic-behaviour:ask-one $fn $r)
                          (((Seen $v) $v)
                           ($odd $odd))))
                      (None (Refused NoRepresentative q)))))
                 ())))
           (if (== $hd neg)
             (cons-atom neg (cons-atom (dynamic-behaviour:lift-formula-to-quotient (index-atom $phi 1) $rmap) ()))
             (if (or (== $hd and) (== $hd or))
               (cons-atom $hd
                 (cons-atom (dynamic-behaviour:lift-formula-to-quotient (index-atom $phi 1) $rmap)
                   (cons-atom (dynamic-behaviour:lift-formula-to-quotient (index-atom $phi 2) $rmap) ())))
               (if (or (== $hd dia) (== $hd box))
                 (cons-atom $hd
                   (cons-atom (index-atom $phi 1)
                     (cons-atom (dynamic-behaviour:lift-formula-to-quotient (index-atom $phi 2) $rmap) ())))
                 (if (or (== $hd mu) (== $hd nu))
                   (let $bfn (index-atom $phi 1)
                     (cons-atom $hd
                       (cons-atom (fn x (dynamic-behaviour:lift-formula-to-quotient (App $bfn x) $rmap)) ())))
                   $phi)))))))))

(= (dynamic-behaviour:maybe-lift-formula $phi $used-preds $rmap)
   (if (== $used-preds ()) $phi
     (dynamic-behaviour:lift-formula-to-quotient $phi $rmap)))

; -------------------------------- models: what one start state shows of a source

; The part of a finite transition system that can be reached from $start.
(= (dynamic-behaviour:new-targets $edges $s $seen $acc)
   (if (== $edges ()) $acc
     (case (car-atom $edges)
       (((Edge $u $a $v)
          (dynamic-behaviour:new-targets (cdr-atom $edges) $s $seen
            (if (and (== $u $s) (not (dynamic-behaviour:mem $v $seen)))
              (dynamic-behaviour:add-uniq $v $acc)
              $acc)))))))

(= (dynamic-behaviour:reached $edges $todo $seen)
   (if (== $todo ()) $seen
     (let $new (dynamic-behaviour:new-targets $edges (car-atom $todo) $seen ())
       (dynamic-behaviour:reached $edges
         (dynamic-behaviour:append $new (cdr-atom $todo))
         (dynamic-behaviour:append $new $seen)))))

(= (dynamic-behaviour:edges-from $states $edges)
   (if (== $edges ()) ()
     (case (car-atom $edges)
       (((Edge $u $a $v)
          (let $rest (dynamic-behaviour:edges-from $states (cdr-atom $edges))
            (if (dynamic-behaviour:mem $u $states) (cons-atom (Edge $u $a $v) $rest) $rest)))))))

(= (dynamic-behaviour:part-from (LTS $ss $as $es) $start)
   (let $states (dynamic-behaviour:reached $es (dynamic-behaviour:only $start) (dynamic-behaviour:only $start))
     (LTS $states $as (dynamic-behaviour:edges-from $states $es))))

; The part of the present source that can be reached from $start.
(= (dynamic-behaviour:present-part $source $start)
   (case $source
     (((RuleSpec $rules $seeds $bound)
        (dynamic-behaviour:rule-run $rules $bound $start))
      ((LTS $ss $as $es)
        (if (dynamic-behaviour:mem $start $ss)
          (OkRunLTS (dynamic-behaviour:part-from $source $start))
          (Refused StartNotInSource $start)))
      ($gone NoSource))))

; A model is (Model $mlts $mobs $states): a small transition system, a table with its answers
; to the labels in use, and which class of it each concrete state belongs to.
(= (dynamic-behaviour:qobs-for $labels $classes $qobs)
   (if (== $labels ()) ()
     (let $rest (dynamic-behaviour:qobs-for (cdr-atom $labels) $classes $qobs)
       (case (dynamic-behaviour:assoc (car-atom $labels) $qobs)
         (((Some $vals)
            (cons-atom (dynamic-behaviour:pair (car-atom $labels) (dynamic-behaviour:pairs-for $classes $vals)) $rest))
          (None $rest))))))

(= (dynamic-behaviour:states-of-classes $classes $rmap)
   (if (== $rmap ()) ()
     (let* (($p (car-atom $rmap))
            ($rest (dynamic-behaviour:states-of-classes $classes (cdr-atom $rmap))))
       (if (dynamic-behaviour:mem (car-atom $p) $classes)
         (dynamic-behaviour:append
           (dynamic-behaviour:pair-all (car-atom (cdr-atom $p)) (car-atom $p)) $rest)
         $rest))))

(= (dynamic-behaviour:pair-all $states $q)
   (if (== $states ()) ()
     (cons-atom (dynamic-behaviour:pair (car-atom $states) $q)
       (dynamic-behaviour:pair-all (cdr-atom $states) $q))))

(= (dynamic-behaviour:pairs-for $wanted $pairs)
   (if (== $pairs ()) ()
     (let $rest (dynamic-behaviour:pairs-for $wanted (cdr-atom $pairs))
       (if (dynamic-behaviour:mem (car-atom (car-atom $pairs)) $wanted)
         (cons-atom (car-atom $pairs) $rest)
         $rest))))

; The model that a handle offers for this start: the classes that can be reached from it.
(= (dynamic-behaviour:offered-model
     (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache) $used $start)
   (case (dynamic-behaviour:class-in $rmap $start)
     (((Some $q)
        (let* (($mlts (dynamic-behaviour:part-from $qlts $q))
               ($classes (cyclic-mu:lts-states $mlts)))
          (Model $mlts (dynamic-behaviour:qobs-for $used $classes $qobs)
            (dynamic-behaviour:states-of-classes $classes $rmap)))))))

(= (dynamic-behaviour:pair-fn $pairs)
   (fn s (case (dynamic-behaviour:assoc s $pairs)
     (((Some $q) $q)
      (None (NoClass s))))))

(= (dynamic-behaviour:check-kept-answers $env-fn $table-fn $pair-fn $labels $pairs)
   (if (== $pairs ()) Ok
     (case (cyclic-transfer:check-atoms-eq $env-fn $table-fn $pair-fn (car-atom (car-atom $pairs)) $labels)
       ((Ok (dynamic-behaviour:check-kept-answers $env-fn $table-fn $pair-fn $labels (cdr-atom $pairs)))
        ($bad $bad)))))

; Does a model answer for this start state? What can be reached from the start in the present
; source has to map onto the model, forth and back, with the same answers to the labels in
; use, as the observers give them now. By the transfer theorem for bounded morphisms the
; model and the source then agree at this start on every formula over these labels.
; Returns (Fits $states) with the states that were compared, or a refusal.
; Without a source only the observers can be asked again, on the states that were kept.
(= (dynamic-behaviour:check-model
     (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache) (Model $mlts $mobs $pairs) $used $start)
   (case (dynamic-behaviour:present-part $sd $start)
     (((OkRunLTS $part)
        (case (cyclic-transfer:verify-bounded-morphism $part $mlts (dynamic-behaviour:pair-fn $pairs)
                (dynamic-behaviour:env->obs-fn $obs-env) (dynamic-behaviour:qobs-fn $mobs) $used)
          (((VerifiedSuccess BoundedMorphismExact $n $m $frag) (Fits (cyclic-mu:lts-states $part)))
           ($bad (Refused ModelDiffersFromSource $bad)))))
      (NoSource
        (case $sd
          (((SourceDropped $seeds)
             (case (dynamic-behaviour:check-kept-answers (dynamic-behaviour:env->obs-fn $obs-env)
                     (dynamic-behaviour:qobs-fn $mobs) (dynamic-behaviour:pair-fn $pairs) $used $pairs)
               ((Ok (Fits KeptStates))
                ($bad (Refused ModelDiffersFromObservers $bad)))))
           ($erased (Fits KeptStates)))))
      ($bad (Refused ModelDiffersFromSource $bad)))))

; Check a proof graph on a model, for the question itself.
(= (dynamic-behaviour:verify-on-model (Model $mlts $mobs $pairs) $phi $preds $start $graph)
   (if (not (pattern:closed $graph))
     (Refused EvidenceNotClosed)
     (case (dynamic-behaviour:assoc $start $pairs)
       (((Some $q)
          (cyclic-mu:verify-proof-graph $mlts (dynamic-behaviour:qobs-fn $mobs)
            (dynamic-behaviour:maybe-lift-formula $phi $preds
              (dynamic-behaviour:build-rep-map-from-pmap $pairs ()))
            $q $graph))
        (None (Refused StartNotInModel $start))))))

; ------------------------------------------------- certification, evaluation, cache

; Remove any existing entry with query ID $qid (prevents shadowed duplicate IDs in cache).
(= (dynamic-behaviour:remove-cached $qid $cache)
   (if (== $cache ()) ()
     (let $entry (car-atom $cache)
       (case $entry
         (((CachedProof $id $phi $start $model $graph $needs)
            (if (== $id $qid)
              (dynamic-behaviour:remove-cached $qid (cdr-atom $cache))
              (cons-atom $entry (dynamic-behaviour:remove-cached $qid (cdr-atom $cache))))))))))

(= (dynamic-behaviour:lookup-cached $qid $cache)
   (if (== $cache ()) None
     (let $entry (car-atom $cache)
       (case $entry
         (((CachedProof $id $phi $start $model $graph $needs)
            (if (== $id $qid) (Some $entry)
              (dynamic-behaviour:lookup-cached $qid (cdr-atom $cache)))))))))

(= (dynamic-behaviour:replace-cached $qid $new-entry $cache)
   (if (== $cache ()) (dynamic-behaviour:only $new-entry)
     (let $entry (car-atom $cache)
       (case $entry
         (((CachedProof $id $phi $start $model $graph $needs)
            (if (== $id $qid) (cons-atom $new-entry (cdr-atom $cache))
              (cons-atom $entry (dynamic-behaviour:replace-cached $qid $new-entry (cdr-atom $cache))))))))))

; A result may need other results. The need is for the answer to a question, not for whatever
; an identifier holds later, so the question is written down: (Needs $id $phi $start).
; (Needs $id) needs something that was not there; it can never be met.
(= (dynamic-behaviour:needs-now $deps $cache)
   (if (== $deps ()) ()
     (cons-atom
       (case (dynamic-behaviour:lookup-cached (car-atom $deps) $cache)
         (((Some (CachedProof $id $phi $start $model $graph $needs)) (Needs $id $phi $start))
          (None (Needs (car-atom $deps)))))
       (dynamic-behaviour:needs-now (cdr-atom $deps) $cache))))

; Check a submitted proof graph for ($qid, $phi, $start, $deps) (producer absent!). The graph
; names classes of this handle. It is checked on the part of the quotient that belongs to
; the start, after this part was compared with the present source. The entry keeps the
; compared part and the graph; an older entry with the same identifier is replaced, and
; removed if the graph is refused.
(= (dynamic-behaviour:certify-query $handle $qid $phi $start $graph $deps)
   (case (dynamic-behaviour:read-question $handle $phi $start)
     (((Reads $used $preds)
        (if (not (and (pattern:closed $qid) (pattern:closed $deps)))
          (Refused IdentifierNotClosed $qid $deps)
          (case (dynamic-behaviour:offered-model $handle $used $start)
            (((Model $mlts $mobs $pairs)
               (case (dynamic-behaviour:check-model $handle (Model $mlts $mobs $pairs) $used $start)
                 (((Fits $states)
                    (let* (($model (Model $mlts $mobs
                                     (if (== $states KeptStates) $pairs
                                       (dynamic-behaviour:pairs-for $states $pairs))))
                           ($verdict (dynamic-behaviour:verify-on-model $model $phi $preds $start $graph))
                           ($cache (dynamic-behaviour:remove-cached $qid (dynamic-behaviour:cached-proofs $handle)))
                           ($entry (CachedProof $qid $phi $start $model $graph
                                     (dynamic-behaviour:needs-now $deps $cache))))
                      (QueryResult $verdict
                        (dynamic-behaviour:with-cache $handle
                          (case $verdict
                            (((VerifiedSuccess $tag $a $b) (cons-atom $entry $cache))
                             ((PartialGraph $holes $rt $ns) (cons-atom $entry $cache))
                             ($other $cache)))))))
                  ($bad $bad))))))))
      ($bad $bad))))

; Evaluate $phi on the handle's current quotient (ONLY after checking $start is covered in
; the represented domain, labels are observed, HO preds descend, and the classes that can be
; reached from the start still answer for the present source).
(= (dynamic-behaviour:eval-on-handle $handle $phi $start)
   (case (dynamic-behaviour:read-question $handle $phi $start)
     (((Reads $used $preds)
        (case (dynamic-behaviour:offered-model $handle $used $start)
          (((Model $mlts $mobs $pairs)
             (case (dynamic-behaviour:check-model $handle (Model $mlts $mobs $pairs) $used $start)
               (((Fits $states)
                  (let* (($q (dynamic-behaviour:project $handle $start))
                         ($qans (cyclic-mu:tarski-holds $mlts (dynamic-behaviour:qobs-fn $mobs)
                                  (dynamic-behaviour:maybe-lift-formula $phi $preds
                                    (dynamic-behaviour:build-rep-map-from-pmap $pairs ()))
                                  $q)))
                    (if (or (== $qans True) (== $qans False)) (EvalAnswer $qans $q) $qans)))
                ($bad $bad)))))))
      ($bad $bad))))

(= (dynamic-behaviour:differential-check
     (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache) $phi $start)
   (if (== (dynamic-behaviour:basis (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache)) RetainedSummary)
     (Refused CannotDifferentialCheckSourceDropped)
     (case (dynamic-behaviour:eval-on-handle
             (ModelHandle $sk $sd $obs-env $labels $qlts $qobs $rmap $cache) $phi $start)
       (((EvalAnswer $qans $qstart)
          (let $src-ans
            (case $sd
              (((RuleSpec $rules $seeds $bound)
                 (dynamic-behaviour:eval-rules-direct $rules $bound $obs-env $phi $start))
               ($lts
                 (let $r (cyclic-mu:tarski-holds $lts (dynamic-behaviour:env->obs-fn $obs-env) $phi $start)
                   (if (or (== $r True) (== $r False)) (OkDirect $r) $r)))))
            (case $src-ans
              (((OkDirect $sans)
                 (if (== $qans $sans)
                   (DiffMatch $qans $qstart)
                   (DiffMismatch $qans $sans $qstart)))
               ($bad $bad)))))
        ($bad $bad)))))

; Find a distinguishing witness between $s1 and $s2 under formula $phi on $handle.
(= (dynamic-behaviour:distinguish-pair $handle $phi $s1 $s2)
   (case (dynamic-behaviour:eval-on-handle $handle $phi $s1)
     (((EvalAnswer $v1 $q1)
        (case (dynamic-behaviour:eval-on-handle $handle $phi $s2)
          (((EvalAnswer $v2 $q2)
             (if (== $v1 $v2)
               (NotDistinguished $v1 $q1 $q2)
               (DistinguishedPair $phi (cons-atom $s1 (dynamic-behaviour:pair $v1 $q1))
                 (cons-atom $s2 (dynamic-behaviour:pair $v2 $q2)))))
           ($bad $bad))))
      ($bad $bad))))

; ------------------------------------------------- using an answer that was found before

; What an entry shows now: its question is read again, its model is compared with the present
; source, and its graph is checked again. No earlier verdict is stored or believed.
(= (dynamic-behaviour:recheck $handle (CachedProof $qid $phi $start $model $graph $needs))
   (case (dynamic-behaviour:read-question $handle $phi $start)
     (((Reads $used $preds)
        (case (dynamic-behaviour:check-model $handle $model $used $start)
          (((Fits $states)
             (dynamic-behaviour:verify-on-model $model $phi $preds $start $graph))
           ($bad $bad))))
      ($bad $bad))))

; Look for the answer to ($phi, $start) under the identifier $qid:
;   (Settled $verdict $basis)      checked just now, and so is everything it needs
;   (Unfinished $partial-verdict)  the graph still has holes
;   (Unsettled NoEntry $qid) | (Unsettled OtherQuestion $qid)
;   (Unsettled EvidenceFails $why) | (Unsettled MissingDependency $id)
;   (Unsettled CircularSupport $ids)
(= (dynamic-behaviour:settle $handle $qid $phi $start)
   (case (dynamic-behaviour:settle-need $handle (Needs $qid $phi $start) () ())
     (((NeedMet $verdict $met) (Settled $verdict (dynamic-behaviour:basis $handle)))
      ($other $other))))

; $path holds the identifiers whose support is being followed, $met the needs already met.
(= (dynamic-behaviour:settle-need $handle $need $path $met)
   (case $need
     (((Needs $qid $phi $start)
        (if (dynamic-behaviour:mem $qid $path)
          (Unsettled CircularSupport (cons-atom $qid $path))
          (case (dynamic-behaviour:lookup-cached $qid (dynamic-behaviour:cached-proofs $handle))
            ((None (Unsettled NoEntry $qid))
             ((Some (CachedProof $id $phi1 $start1 $model $graph $needs))
               (if (not (and (== $start1 $start) (== $phi1 $phi)))
                 (Unsettled OtherQuestion $qid)
                 (case (dynamic-behaviour:recheck $handle (CachedProof $id $phi1 $start1 $model $graph $needs))
                   (((VerifiedSuccess $tag $a $b)
                      (case (dynamic-behaviour:settle-needs $handle $needs (cons-atom $qid $path) $met)
                        (((NeedsMet $met1) (NeedMet (VerifiedSuccess $tag $a $b) (cons-atom $need $met1)))
                         ($bad $bad))))
                    ((PartialGraph $holes $rt $ns) (Unfinished (PartialGraph $holes $rt $ns)))
                    ($bad (Unsettled EvidenceFails $bad))))))))))
      ((Needs $qid) (Unsettled MissingDependency $qid)))))

(= (dynamic-behaviour:settle-needs $handle $needs $path $met)
   (if (== $needs ()) (NeedsMet $met)
     (let $need (car-atom $needs)
       (if (dynamic-behaviour:mem $need $met)
         (dynamic-behaviour:settle-needs $handle (cdr-atom $needs) $path $met)
         (case (dynamic-behaviour:settle-need $handle $need $path $met)
           (((NeedMet $verdict $met1)
              (dynamic-behaviour:settle-needs $handle (cdr-atom $needs) $path $met1))
            ((Unsettled CircularSupport $ids) (Unsettled CircularSupport $ids))
            ($bad (Unsettled MissingDependency (index-atom $need 1)))))))))

; Higher-order consumer decision on a question. The policy sees a verdict that was checked
; just now, or a refusal. A decision to act names the question it is about; it is still only
; a decision: whether the act is permitted is for the owner of the act.
(= (dynamic-behaviour:decide-question $handle $qid $phi $start $policy)
   (case (dynamic-behaviour:settle $handle $qid $phi $start)
     (((Settled $v $basis) (ConsumerAction $v (App $policy $v) (Question $phi $start) $basis))
      ((Unfinished $v) (ConsumerAction $v (App $policy $v)))
      ((Unsettled $why $detail)
        (ConsumerAction
          (case $why
            ((NoEntry RefusedNoCertifiedProof)
             (OtherQuestion RefusedOtherQuestion)
             (MissingDependency RefusedMissingDependency)
             (CircularSupport RefusedCircularSupport)
             ($other RefusedStaleEvidence)))
          (App $policy (Refused ProofAbsentOrInvalidated $qid)))))))

; The same for the question that is stored under $qid. Whoever has a question in mind should
; use decide-question, or compare it with the question in the answer.
(= (dynamic-behaviour:decide-action $handle $qid $policy)
   (case (dynamic-behaviour:lookup-cached $qid (dynamic-behaviour:cached-proofs $handle))
     ((None (ConsumerAction RefusedNoCertifiedProof (App $policy (Refused ProofAbsentOrInvalidated $qid))))
      ((Some (CachedProof $id $phi $start $model $graph $needs))
        (dynamic-behaviour:decide-question $handle $qid $phi $start $policy)))))

; Budget-only resume: fills a typed hole in a cached PartialGraph proof WITHOUT discarding or
; rebuilding the quotient! What was suspended is compared with the present source first. A
; refused filling leaves the entry as it was.
(= (dynamic-behaviour:resume-budget $handle $qid $hpos $add-act $add-ch $add-bl $new-holes)
   (let $cache (dynamic-behaviour:cached-proofs $handle)
     (case (dynamic-behaviour:lookup-cached $qid $cache)
       ((None (Refused UnknownCachedQuery $qid))
        ((Some (CachedProof $id $phi $start $model $graph $needs))
          (case (dynamic-behaviour:recheck $handle (CachedProof $id $phi $start $model $graph $needs))
            (((PartialGraph $holes $rt $ns)
               (let* (($graph1 (cyclic-consumer:fill-hole $graph $hpos $add-act $add-ch $add-bl $new-holes))
                      ($entry (CachedProof $id $phi $start $model $graph1 $needs))
                      ($v (dynamic-behaviour:recheck $handle $entry)))
                 (BudgetResumed $qid $v
                   (case $v
                     (((VerifiedSuccess $tag $a $b)
                        (dynamic-behaviour:with-cache $handle (dynamic-behaviour:replace-cached $qid $entry $cache)))
                      ((PartialGraph $holes1 $rt1 $ns1)
                        (dynamic-behaviour:with-cache $handle (dynamic-behaviour:replace-cached $qid $entry $cache)))
                      ($refused $handle))))))
             ((VerifiedSuccess $tag $a $b) (Refused CannotResumeNonPartialQuery $qid))
             ($bad (Refused SuspendedEvidenceFails $qid $bad)))))))))

; --------------------------------- transitive invalidation & dynamic revisions

; Find split witnesses: classes in $old-rmap where $new-env / $new-labels splits two reps.
(= (dynamic-behaviour:find-split-witnesses-bucket $q $new-env $new-labels $reps $s0 $t0)
   (if (== $reps ()) None
     (let* (($s (car-atom $reps))
            ($t (dynamic-behaviour:obs-tuple $new-env $new-labels $s)))
       (if (== $t $t0)
         (dynamic-behaviour:find-split-witnesses-bucket $q $new-env $new-labels (cdr-atom $reps) $s0 $t0)
         (Some (SplitWitness $q (dynamic-behaviour:pair $s0 $t0) (dynamic-behaviour:pair $s $t)))))))

(= (dynamic-behaviour:find-split-witnesses $old-rmap $new-env $new-labels)
   (if (== $old-rmap ()) ()
     (let* (($p (car-atom $old-rmap))
            ($q (car-atom $p))
            ($reps (car-atom (cdr-atom $p))))
       (if (== $reps ())
         (dynamic-behaviour:find-split-witnesses (cdr-atom $old-rmap) $new-env $new-labels)
         (let* (($s0 (car-atom $reps))
                ($t0 (dynamic-behaviour:obs-tuple $new-env $new-labels $s0)))
           (case (dynamic-behaviour:find-split-witnesses-bucket $q $new-env $new-labels (cdr-atom $reps) $s0 $t0)
             (((Some $w) (cons-atom $w (dynamic-behaviour:find-split-witnesses (cdr-atom $old-rmap) $new-env $new-labels)))
              (None (dynamic-behaviour:find-split-witnesses (cdr-atom $old-rmap) $new-env $new-labels)))))))))

; Which entries does a revised handle still bear out? An entry stays if its evidence passes
; on the revised handle at its own start state: not because the quotient looks the same. A
; graph with holes names classes that the client will fill in from the handle, so it stays
; only if the classes are the same and the start did not move.
(= (dynamic-behaviour:still-borne-out $new-handle $entry $same-quotient)
   (case $entry
     (((CachedProof $qid $phi $start (Model $mlts $mobs $pairs) $graph $needs)
        (case (dynamic-behaviour:recheck $new-handle $entry)
          (((VerifiedSuccess $tag $a $b) True)
           ((PartialGraph $holes $rt $ns)
             (and $same-quotient
                  (== (dynamic-behaviour:assoc $start $pairs)
                      (Some (dynamic-behaviour:project $new-handle $start)))))
           ($bad False)))))))

(= (dynamic-behaviour:direct-invalid $new-handle $cache $same-quotient)
   (if (== $cache ()) ()
     (let* (($entry (car-atom $cache))
            ($rest (dynamic-behaviour:direct-invalid $new-handle (cdr-atom $cache) $same-quotient)))
       (if (dynamic-behaviour:still-borne-out $new-handle $entry $same-quotient) $rest
         (dynamic-behaviour:add-uniq (index-atom $entry 1) $rest)))))

(= (dynamic-behaviour:need-ids $needs)
   (if (== $needs ()) ()
     (cons-atom (index-atom (car-atom $needs) 1) (dynamic-behaviour:need-ids (cdr-atom $needs)))))

; Transitive invalidation closure over cached proof dependencies.
(= (dynamic-behaviour:trans-inv-cache-step $cache $inv $acc)
   (if (== $cache ()) $acc
     (case (car-atom $cache)
       (((CachedProof $qid $phi $start $model $graph $needs)
          (let $acc1
            (if (or (dynamic-behaviour:mem $qid $acc)
                    (dynamic-behaviour:intersect-nonempty (dynamic-behaviour:need-ids $needs) $inv))
              (dynamic-behaviour:add-uniq $qid $acc)
              $acc)
            (dynamic-behaviour:trans-inv-cache-step (cdr-atom $cache) $inv $acc1)))))))

(= (dynamic-behaviour:trans-inv-cache-fix $cache $cur)
   (let $next (dynamic-behaviour:trans-inv-cache-step $cache $cur $cur)
     (if (== (size-atom $next) (size-atom $cur)) $cur
       (dynamic-behaviour:trans-inv-cache-fix $cache $next))))

(= (dynamic-behaviour:cache-without $inv $cache)
   (if (== $cache ()) ()
     (let $rest (dynamic-behaviour:cache-without $inv (cdr-atom $cache))
       (if (dynamic-behaviour:mem (index-atom (car-atom $cache) 1) $inv) $rest
         (cons-atom (car-atom $cache) $rest)))))

; The identifiers of a cache, oldest first.
(= (dynamic-behaviour:cache-ids $cache $newer)
   (if (== $cache ()) $newer
     (dynamic-behaviour:cache-ids (cdr-atom $cache)
       (cons-atom (index-atom (car-atom $cache) 1) $newer))))

; Carry a cache over to a revised handle: (Revised $reused-ids $invalid-ids $handle).
(= (dynamic-behaviour:revise-cache $new-handle $cache $same-quotient)
   (let* (($inv (dynamic-behaviour:trans-inv-cache-fix $cache
                  (dynamic-behaviour:direct-invalid $new-handle $cache $same-quotient)))
          ($kept (dynamic-behaviour:cache-without $inv $cache)))
     (Revised (dynamic-behaviour:cache-ids $kept ()) $inv
       (dynamic-behaviour:with-cache $new-handle $kept))))

; Change observer / active labels on a persistent ModelHandle!
;   - If source was dropped (lossy handle) AND the new observer splits any existing class
;     or introduces an unobserved distinction not descending through $rmap, REFUSES honestly!
;   - If the source was erased, the observers went with it, and nothing can be observed anew.
;   - Otherwise rebuilds the exact minimal quotient from source, classifies update as
;     Unchanged / Refined / Coarsened / SameSizeEdit, computes direct + transitive invalidation,
;     and preserves all surviving reusable proofs!
(= (dynamic-behaviour:change-observer
     (ModelHandle $sk $sd $old-env $old-labels $old-qlts $old-qobs $old-rmap $cache) $new-env $new-labels)
   (let $old-n (size-atom (cyclic-mu:lts-states $old-qlts))
     (case $sd
       (((SourceErased $seeds) (Refused ObserversErasedWithSource))
        ((SourceDropped $seeds)
          (let $splits (dynamic-behaviour:find-split-witnesses $old-rmap $new-env $new-labels)
            (if (not (== $splits ()))
              (Refused LossyQuotientCannotSplitSourceAbsent $splits)
              (case (dynamic-behaviour:build-qobs-table $new-env $new-labels $old-rmap ())
                (((ObserverSplit $lbl $q $p1 $p2)
                   (Refused LossyQuotientCannotSplitSourceAbsent (ObserverSplit $lbl $q $p1 $p2)))
                 ((OkQObs $new-qobs)
                   (case (dynamic-behaviour:revise-cache
                           (ModelHandle $sk $sd $new-env $new-labels $old-qlts $new-qobs $old-rmap ()) $cache True)
                     (((Revised $reused-ids $inv $new-handle)
                        (HandleUpdated CoarsenedOrSameLossy ($old-n -> $old-n)
                          (Reused $reused-ids) (Invalidated $inv) (SplitWitnesses ()) $new-handle)))))
                 ($bad $bad))))))
        ($live
          (case (case $live
                  (((RuleSpec $rules $seeds $bound)
                     (dynamic-behaviour:discover-trace-quotient $rules $seeds $bound $new-env $new-labels))
                   ($lts (dynamic-behaviour:discover-lts-quotient $lts $new-env $new-labels))))
            (((DiscoveredQuotient $new-qlts $new-qobs $new-rmap $new-n)
               (let $splits (dynamic-behaviour:find-split-witnesses $old-rmap $new-env $new-labels)
                 (case (dynamic-behaviour:revise-cache
                         (ModelHandle $sk $sd $new-env $new-labels $new-qlts $new-qobs $new-rmap ())
                         $cache (== $old-qlts $new-qlts))
                   (((Revised $reused-ids $inv $new-handle)
                      (HandleUpdated
                        (if (> $new-n $old-n) Refined
                          (if (< $new-n $old-n) Coarsened
                            (if (and (== $inv ()) (== $splits ())) UnrelatedOrSame SameSizeEdit)))
                        ($old-n -> $new-n)
                        (Reused $reused-ids) (Invalidated $inv) (SplitWitnesses $splits) $new-handle))))))
             ($bad $bad))))))))

; Extend a RuleSys handle with additional concrete seeds when source is retained.
; Rechecks coverage, HO descent, and concrete-start proof validity transitively!
(= (dynamic-behaviour:extend-handle
     (ModelHandle RuleSys $sd $obs-env $labels $old-qlts $old-qobs $old-rmap $cache) $extra-seeds)
   (case $sd
     (((RuleSpec $rules $old-seeds $bound)
        (let $new-seeds (dynamic-behaviour:union $extra-seeds $old-seeds)
          (case (dynamic-behaviour:discover-trace-quotient $rules $new-seeds $bound $obs-env $labels)
            (((DiscoveredQuotient $new-qlts $new-qobs $new-rmap $new-n)
               (case (dynamic-behaviour:revise-cache
                       (ModelHandle RuleSys (RuleSpec $rules $new-seeds $bound) $obs-env $labels
                         $new-qlts $new-qobs $new-rmap ())
                       $cache (and (== $new-qlts $old-qlts) (== $new-qobs $old-qobs)))
                 (((Revised $reused-ids $inv $new-handle)
                    (HandleExtended ((size-atom (cyclic-mu:lts-states $old-qlts)) -> $new-n)
                      (Reused $reused-ids) (Invalidated $inv) $new-handle)))))
             ($bad $bad)))))
      ($gone (Refused LossyQuotientCannotExtendSourceAbsent)))))

; Revise rewrite rules on a RuleSys handle: rebuilds trace quotient under the same checked
; depth bound (refusing DepthBoundExceeded if the rule edit introduces a longer run/cycle!),
; AND checks EVERY cached proof at its actual concrete start, NEVER reuses on abstract graph
; equality alone!
(= (dynamic-behaviour:change-rules
     (ModelHandle RuleSys $sd $obs-env $labels $old-qlts $old-qobs $old-rmap $cache) $new-rules)
   (case $sd
     (((RuleSpec $old-rules $seeds $bound)
        (case (dynamic-behaviour:discover-trace-quotient $new-rules $seeds $bound $obs-env $labels)
          (((DiscoveredQuotient $new-qlts $new-qobs $new-rmap $new-n)
             (let $same (and (== $new-qlts $old-qlts) (== $new-qobs $old-qobs))
               (case (dynamic-behaviour:revise-cache
                       (ModelHandle RuleSys (RuleSpec $new-rules $seeds $bound) $obs-env $labels
                         $new-qlts $new-qobs $new-rmap ())
                       $cache $same)
                 (((Revised $reused-ids $inv $new-handle)
                    (HandleUpdated
                      (if (and $same (== $inv ())) RuleEditPreservesQuotient RuleEditInvalidatedQuotient)
                      ((size-atom (cyclic-mu:lts-states $old-qlts)) -> $new-n)
                      (Reused $reused-ids) (Invalidated $inv) (SplitWitnesses ()) $new-handle))))))
           ($bad $bad))))
      ($gone (Refused LossyQuotientCannotReviseRulesSourceAbsent)))))

; Change the transition system (action/edge edit) on a FiniteLTS handle.
; Keeps the old quotient if the old classes still form a bounded morphism onto it, and finds
; a new one otherwise. Every cached proof is checked at its actual concrete start.
(= (dynamic-behaviour:rebuild-rmap $states $class-fn $rmap)
   (if (== $states ()) $rmap
     (let* (($s (car-atom $states))
            ($q (App $class-fn $s)))
       (dynamic-behaviour:rebuild-rmap (cdr-atom $states) $class-fn
         (dynamic-behaviour:rep-add $q $s $rmap)))))

(= (dynamic-behaviour:change-lts-actions
     (ModelHandle FiniteLTS $sd $obs-env $labels $old-qlts $old-qobs $old-rmap $cache) $new-lts)
   (let* (($old-n (size-atom (cyclic-mu:lts-states $old-qlts)))
          ($old-class (dynamic-behaviour:class-fn $old-rmap)))
     (case (cyclic-transfer:verify-bounded-morphism $new-lts $old-qlts $old-class
             (dynamic-behaviour:env->obs-fn $obs-env) (dynamic-behaviour:qobs-fn $old-qobs) $labels)
       (((VerifiedSuccess BoundedMorphismExact $ns $nt $frag)
          (case (dynamic-behaviour:revise-cache
                  (ModelHandle FiniteLTS $new-lts $obs-env $labels $old-qlts $old-qobs
                    (dynamic-behaviour:rebuild-rmap (cyclic-mu:lts-states $new-lts) $old-class ()) ())
                  $cache True)
            (((Revised $reused-ids $inv $new-handle)
               (HandleUpdated (if (== $inv ()) ActionEditPreservesQuotient ActionEditInvalidatedQuotient)
                 ($old-n -> $old-n)
                 (Reused $reused-ids) (Invalidated $inv) (SplitWitnesses ()) $new-handle)))))
        ($broken
          (case (dynamic-behaviour:discover-lts-quotient $new-lts $obs-env $labels)
            (((DiscoveredQuotient $new-qlts $new-qobs $new-rmap $new-n)
               (case (dynamic-behaviour:revise-cache
                       (ModelHandle FiniteLTS $new-lts $obs-env $labels $new-qlts $new-qobs $new-rmap ())
                       $cache False)
                 (((Revised $reused-ids $inv $new-handle)
                    (HandleUpdated ActionEditInvalidatedQuotient ($old-n -> $new-n)
                      (Reused $reused-ids) (Invalidated $inv) (SplitWitnesses ($broken)) $new-handle)))))
             ($bad $bad))))))))

; ------------------------------------------------- erasing the source of a rule system

; Does a term contain a function with captured values? Such a function can hold anything.
(= (dynamic-behaviour:captures-in $cut)
   (case (scope:view $cut)
     (((Children $parts)
        (if (== $parts ()) False
          (if (== (scope:view (car-atom $parts)) (Leaf Closure)) True
            (foldl-atom $parts False $yes $part (if $yes True (dynamic-behaviour:captures-in $part))))))
      ($other False))))
(= (dynamic-behaviour:captures $x) (dynamic-behaviour:captures-in (Contextual 0 $x)))

(= (dynamic-behaviour:without-captures $xs)
   (if (== $xs ()) ()
     (let $rest (dynamic-behaviour:without-captures (cdr-atom $xs))
       (if (dynamic-behaviour:captures (car-atom $xs)) $rest (cons-atom (car-atom $xs) $rest)))))

; Erase the source of a RuleSys handle. What stays is a function of what the declared
; labels show on the runs from the declared seeds, and of what the client itself said:
;   - the labels, the seeds, and the class of each seed (the word of its run);
;   - finished answers about seeds, with a symbol as identifier, without predicates, and with
;     nothing in the graph but the moves that the check uses.
; Two rule systems that show the same on these runs therefore leave equal handles. Gone are
; the rules, the bound, the states between a seed and its end, every function that has captured
; a value (it can hold anything), also inside a seed, which then goes with it, unfinished graphs,
; and answers that need something that is gone.
; Not covered: copies made before, by whomever, and the memory cells of this machine. And the
; statement about equal handles is for clients that asked about declared starts, without
; predicates; other questions look at states that the labels do not show.
; The observers are asked a last time, so that the summary is not older than the erasure. If
; they cannot answer any more, nothing is kept.
(= (dynamic-behaviour:erase-source (ModelHandle RuleSys $sd $obs-env $labels $qlts $qobs $rmap $cache))
   (case $sd
     (((SourceErased $seeds) (ModelHandle RuleSys $sd $obs-env $labels $qlts $qobs $rmap $cache))
      ($present
        (if (dynamic-behaviour:captures $labels)
          (ModelHandle RuleSys (SourceErased ()) () () (LTS () (go) ()) () () ())
          (case (dynamic-behaviour:change-observer
                  (ModelHandle RuleSys $sd $obs-env $labels $qlts $qobs $rmap $cache) $obs-env $labels)
            (((HandleUpdated $kind $sizes $reused $invalid $splits $handle)
               (dynamic-behaviour:summary-only $handle))
             ($cannot (ModelHandle RuleSys (SourceErased ()) () $labels (LTS () (go) ()) () () ())))))))))

(= (dynamic-behaviour:summary-only (ModelHandle RuleSys $sd $obs-env $labels $qlts $qobs $rmap $cache))
   (let $seeds (dynamic-behaviour:without-captures
                 (case $sd
                   (((RuleSpec $rules $ss $bound) $ss)
                    ((SourceDropped $ss) $ss))))
     (ModelHandle RuleSys (SourceErased $seeds) () $labels $qlts $qobs
       (dynamic-behaviour:rebuild-rmap $seeds (dynamic-behaviour:class-fn $rmap) ())
       (dynamic-behaviour:drop-needy
         (dynamic-behaviour:restate-cache
           (ModelHandle RuleSys $sd $obs-env $labels $qlts $qobs $rmap $cache) $seeds $cache)))))

(= (dynamic-behaviour:restate-cache $handle $seeds $cache)
   (if (== $cache ()) ()
     (let $kept (dynamic-behaviour:restate-cache $handle $seeds (cdr-atom $cache))
       (case (car-atom $cache)
         (((CachedProof $qid $phi $start (Model $mlts $mobs $pairs) $graph $needs)
            (if (and (== (get-metatype $qid) Symbol) (dynamic-behaviour:mem $start $seeds))
              (case (dynamic-behaviour:settle $handle $qid $phi $start)
                (((Settled $verdict $basis)
                   (case (dynamic-behaviour:moves-used $phi (Model $mlts $mobs $pairs) $start $graph)
                     (((Moves $graph1)
                        (cons-atom
                          (CachedProof $qid $phi $start
                            (Model $mlts $mobs
                              (dynamic-behaviour:pairs-for (dynamic-behaviour:only $start) $pairs))
                            $graph1 $needs)
                          $kept))
                      ($cannot $kept))))
                 ($other $kept)))
              $kept)))))))

; Drop answers that need an answer which was not kept, until none is left.
(= (dynamic-behaviour:drop-needy $kept)
   (let $rest (dynamic-behaviour:without-needy $kept $kept)
     (if (== (size-atom $rest) (size-atom $kept)) $kept
       (dynamic-behaviour:drop-needy $rest))))

(= (dynamic-behaviour:without-needy $entries $kept)
   (if (== $entries ()) ()
     (let $rest (dynamic-behaviour:without-needy (cdr-atom $entries) $kept)
       (if (dynamic-behaviour:needs-kept (index-atom (car-atom $entries) 6) $kept)
         (cons-atom (car-atom $entries) $rest)
         $rest))))

(= (dynamic-behaviour:needs-kept $needs $kept)
   (if (== $needs ()) True
     (case (car-atom $needs)
       (((Needs $id $phi $start)
          (case (dynamic-behaviour:lookup-cached $id $kept)
            (((Some (CachedProof $id1 $phi1 $start1 $m $g $n))
               (if (and (== $phi1 $phi) (== $start1 $start))
                 (dynamic-behaviour:needs-kept (cdr-atom $needs) $kept)
                 False))
             (None False))))
        ($never False)))))

; The part of a checked graph that the check uses: the positions that can come up in the game,
; and one move at each position of the verifier. (Moves $graph), or NotRestated for a formula
; with predicates.
(= (dynamic-behaviour:moves-used $phi (Model $mlts $mobs $pairs) $start $graph)
   (case (cyclic-mu:compile $phi)
     (((Compiled $nodes $md)
        (if (not (== (cyclic-mu:nodes-preds $nodes ()) ())) NotRestated
          (case $graph
            (((ProofGraph $conv $root $active $choices $bls $holes)
               (let $reach (cyclic-mu:reachable-ctrl (Compiled $nodes $md) $mlts $choices $root)
                 (Moves (ProofGraph $conv $root $reach
                   (dynamic-behaviour:moves-at (Compiled $nodes $md) $choices $reach) () ()))))))))
      ($err NotRestated))))

(= (dynamic-behaviour:moves-at $comp $choices $positions)
   (if (== $positions ()) ()
     (let* (($u (car-atom $positions))
            ($rest (dynamic-behaviour:moves-at $comp $choices (cdr-atom $positions))))
       (if (== (cyclic-mu:owner $comp $u) Verifier)
         (case (cyclic-mu:assoc $u $choices)
           (((Some $v) (cons-atom (dynamic-behaviour:pair $u $v) $rest))
            (None $rest)))
         $rest))))
