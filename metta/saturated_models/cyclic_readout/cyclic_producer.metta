; cyclic-producer: Strictly separate producer entry points for synthesizing
; candidate parity strategies, progress measures, regular proof graphs, and
; Horn cyclic certificates.
;
; never imported by receiver modules (`cyclic-mu`, `cyclic-horn`, `cyclic-transfer`,
; `cyclic-consumer`) or receiver-only clients.
; Every exported name begins with `cyclic-producer:`.

!(import! &self cyclic-mu)
!(import! &self cyclic-horn)

; ------------------------------------------------------------------ list helpers

(= (cyclic-producer:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (cyclic-producer:mem $x (cdr-atom $xs)))))

(= (cyclic-producer:append $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (cyclic-producer:append (cdr-atom $xs) $ys))))

(= (cyclic-producer:add-uniq $x $xs)
   (if (cyclic-producer:mem $x $xs) $xs (cons-atom $x $xs)))

(= (cyclic-producer:union $xs $ys)
   (if (== $xs ()) $ys
     (cyclic-producer:union (cdr-atom $xs) (cyclic-producer:add-uniq (car-atom $xs) $ys))))

(= (cyclic-producer:diff $xs $ys)
   (if (== $xs ()) ()
     (let $h (car-atom $xs)
       (if (cyclic-producer:mem $h $ys)
         (cyclic-producer:diff (cdr-atom $xs) $ys)
         (cons-atom $h (cyclic-producer:diff (cdr-atom $xs) $ys))))))

(= (cyclic-producer:subset $xs $ys)
   (if (== $xs ()) True
     (if (cyclic-producer:mem (car-atom $xs) $ys)
       (cyclic-producer:subset (cdr-atom $xs) $ys)
       False)))

(= (cyclic-producer:assoc $k $pairs)
   (if (== $pairs ()) None
     (let $p (car-atom $pairs)
       (if (== (car-atom $p) $k) (Some (car-atom (cdr-atom $p)))
         (cyclic-producer:assoc $k (cdr-atom $pairs))))))

(= (cyclic-producer:max2 $a $b) (if (< $a $b) $b $a))
(= (cyclic-producer:is-odd $n)
   (if (< $n 2) (== $n 1) (cyclic-producer:is-odd (- $n 2))))

; --------------------------- Producer A: Zielonka parity game solver & measure builder

; Enumerate all positions reachable from $root in the full arena (both players' edges).
(= (cyclic-producer:enum-arena-bfs $comp $lts $frontier $seen)
   (if (== $frontier ()) $seen
     (let* (($u (car-atom $frontier))
            ($succs (cyclic-mu:successors $comp $lts $u))
            ($fresh (cyclic-producer:diff $succs $seen))
            ($seen1 (cyclic-producer:union $fresh $seen))
            ($front1 (cyclic-producer:append (cdr-atom $frontier) $fresh)))
       (cyclic-producer:enum-arena-bfs $comp $lts $front1 $seen1))))

; Filter positions to subgraph $sub
(= (cyclic-producer:succs-in $comp $lts $sub $u)
   (cyclic-producer:filter-in $sub (cyclic-mu:successors $comp $lts $u)))

(= (cyclic-producer:filter-in $sub $xs)
   (if (== $xs ()) ()
     (let $h (car-atom $xs)
       (if (cyclic-producer:mem $h $sub)
         (cons-atom $h (cyclic-producer:filter-in $sub (cdr-atom $xs)))
         (cyclic-producer:filter-in $sub (cdr-atom $xs))))))

(= (cyclic-producer:first-in $target $xs)
   (if (== $xs ()) None
     (if (cyclic-producer:mem (car-atom $xs) $target) (Some (car-atom $xs))
       (cyclic-producer:first-in $target (cdr-atom $xs)))))

; Attractor of $target for player $player in subgraph $sub:
;   Returns (AttrRes $attr-set $attr-choices)
(= (cyclic-producer:attr-step $comp $lts $sub $player $target $todo $acc-set $acc-ch)
   (if (== $todo ()) (AttrRes $acc-set $acc-ch)
     (let $u (car-atom $todo)
       (if (cyclic-producer:mem $u $acc-set)
         (cyclic-producer:attr-step $comp $lts $sub $player $target (cdr-atom $todo) $acc-set $acc-ch)
         (let $succs (cyclic-producer:succs-in $comp $lts $sub $u)
           (if (== (cyclic-mu:owner $comp $u) $player)
             (case (cyclic-producer:first-in $target $succs)
               (((Some $v)
                  (cyclic-producer:attr-step $comp $lts $sub $player $target (cdr-atom $todo)
                    (cons-atom $u $acc-set) (cons-atom ($u $v) $acc-ch)))
                (None
                  (cyclic-producer:attr-step $comp $lts $sub $player $target (cdr-atom $todo)
                    $acc-set $acc-ch))))
             (if (and (not (== $succs ())) (cyclic-producer:subset $succs $target))
               (cyclic-producer:attr-step $comp $lts $sub $player $target (cdr-atom $todo)
                 (cons-atom $u $acc-set) $acc-ch)
               (cyclic-producer:attr-step $comp $lts $sub $player $target (cdr-atom $todo)
                 $acc-set $acc-ch))))))))

(= (cyclic-producer:attr $comp $lts $sub $player $cur $ch)
   (case (cyclic-producer:attr-step $comp $lts $sub $player $cur $sub $cur $ch)
     (((AttrRes $next $nch)
        (if (== (size-atom $next) (size-atom $cur))
          (AttrRes $cur $ch)
          (cyclic-producer:attr $comp $lts $sub $player $next $nch))))))

; Max priority in $sub
(= (cyclic-producer:max-prio $comp $lts $obs $sub $cur)
   (if (== $sub ()) $cur
     (cyclic-producer:max-prio $comp $lts $obs (cdr-atom $sub)
       (cyclic-producer:max2 $cur (cyclic-mu:priority $comp $lts $obs (car-atom $sub))))))

(= (cyclic-producer:filter-prio $comp $lts $obs $sub $p)
   (if (== $sub ()) ()
     (let $u (car-atom $sub)
       (if (== (cyclic-mu:priority $comp $lts $obs $u) $p)
         (cons-atom $u (cyclic-producer:filter-prio $comp $lts $obs (cdr-atom $sub) $p))
         (cyclic-producer:filter-prio $comp $lts $obs (cdr-atom $sub) $p)))))

(= (cyclic-producer:merge-choices $c1 $c2)
   (if (== $c1 ()) $c2
     (let* (($p (car-atom $c1))
            ($k (car-atom $p)))
       (case (cyclic-producer:assoc $k $c2)
         (((Some $v) (cyclic-producer:merge-choices (cdr-atom $c1) $c2))
          (None (cons-atom $p (cyclic-producer:merge-choices (cdr-atom $c1) $c2))))))))

(= (cyclic-producer:pick-stay-choices $comp $lts $stay-set $todo $acc)
   (if (== $todo ()) $acc
     (let $u (car-atom $todo)
       (if (== (cyclic-mu:owner $comp $u) Verifier)
         (case (cyclic-producer:assoc $u $acc)
           (((Some $v) (cyclic-producer:pick-stay-choices $comp $lts $stay-set (cdr-atom $todo) $acc))
            (None
              (case (cyclic-producer:first-in $stay-set (cyclic-mu:successors $comp $lts $u))
                (((Some $v) (cyclic-producer:pick-stay-choices $comp $lts $stay-set (cdr-atom $todo)
                              (cons-atom ($u $v) $acc)))
                 (None (cyclic-producer:pick-stay-choices $comp $lts $stay-set (cdr-atom $todo) $acc)))))))
         (cyclic-producer:pick-stay-choices $comp $lts $stay-set (cdr-atom $todo) $acc)))))

; Zielonka recursive parity solver.
;   Returns (ZRes $win-ver $ver-choices $win-fal $fal-choices)
(= (cyclic-producer:zielonka $comp $lts $obs $sub)
   (if (== $sub ()) (ZRes () () () ())
     (let* (($p (cyclic-producer:max-prio $comp $lts $obs $sub 0))
            ($owner (if (cyclic-producer:is-odd $p) Falsifier Verifier))
            ($opp   (if (cyclic-producer:is-odd $p) Verifier Falsifier))
            ($u-set (cyclic-producer:filter-prio $comp $lts $obs $sub $p)))
       (case (cyclic-producer:attr $comp $lts $sub $owner $u-set ())
         (((AttrRes $a-set $a-ch)
            (let $sub1 (cyclic-producer:diff $sub $a-set)
              (case (cyclic-producer:zielonka $comp $lts $obs $sub1)
                (((ZRes $w0 $ch0 $w1 $ch1)
                   (let $w-opp (if (== $owner Verifier) $w1 $w0)
                     (if (== $w-opp ())
                       ; Whole $sub is won by $owner.
                       (if (== $owner Verifier)
                         (let $ch-full (cyclic-producer:pick-stay-choices $comp $lts $sub $u-set
                                         (cyclic-producer:merge-choices $a-ch $ch0))
                           (ZRes $sub $ch-full () ()))
                         (ZRes () () $sub (cyclic-producer:merge-choices $a-ch $ch1)))
                       ; Opponent wins $w-opp: compute opponent attractor B and recurse on $sub \ B.
                       (case (cyclic-producer:attr $comp $lts $sub $opp $w-opp ())
                         (((AttrRes $b-set $b-ch)
                            (let $sub2 (cyclic-producer:diff $sub $b-set)
                              (case (cyclic-producer:zielonka $comp $lts $obs $sub2)
                                (((ZRes $w0b $ch0b $w1b $ch1b)
                                   (if (== $owner Verifier)
                                     (ZRes $w0b $ch0b
                                           (cyclic-producer:union $w1b $b-set)
                                           (cyclic-producer:merge-choices $ch1b
                                             (cyclic-producer:merge-choices $b-ch $ch1)))
                                     (ZRes (cyclic-producer:union $w0b $b-set)
                                           (cyclic-producer:merge-choices $ch0b
                                             (cyclic-producer:merge-choices $b-ch $ch0))
                                           $w1b $ch1b)))))))))))))))))))))

; Build explicit ProgressMeasure ranks for a root-reachable winning strategy via
; fixed-point longest-path relaxation below each odd threshold.
(= (cyclic-producer:rank-max-succs $comp $lts $obs $choices $t $ranks $u $succs $cur)
   (if (== $succs ()) $cur
     (let* (($v (car-atom $succs))
            ($pu (cyclic-mu:priority $comp $lts $obs $u))
            ($pv (cyclic-mu:priority $comp $lts $obs $v))
            ($rest (cyclic-producer:rank-max-succs $comp $lts $obs $choices $t $ranks $u (cdr-atom $succs) $cur)))
       (if (and (<= $pu $t) (<= $pv $t))
         (let* (($rv (case (cyclic-producer:assoc ($t $v) $ranks) (((Some $x) $x) (None 0))))
                ($need (if (== $pu $t) (+ $rv 1) $rv)))
           (cyclic-producer:max2 $rest $need))
         $rest))))

(= (cyclic-producer:rank-relax-one $comp $lts $obs $choices $t $ranks $todo)
   (if (== $todo ()) ()
     (let* (($u (car-atom $todo))
            ($old (case (cyclic-producer:assoc ($t $u) $ranks) (((Some $x) $x) (None 0))))
            ($nw (cyclic-producer:rank-max-succs $comp $lts $obs $choices $t $ranks $u
                   (cyclic-mu:ctrl-succs $comp $lts $choices $u) $old)))
       (cons-atom (($t $u) $nw)
         (cyclic-producer:rank-relax-one $comp $lts $obs $choices $t $ranks (cdr-atom $todo))))))

(= (cyclic-producer:rank-iter $k $comp $lts $obs $choices $t $ranks $active)
   (if (<= $k 0) $ranks
     (cyclic-producer:rank-iter (- $k 1) $comp $lts $obs $choices $t
       (cyclic-producer:rank-relax-one $comp $lts $obs $choices $t $ranks $active) $active)))

(= (cyclic-producer:init-ranks-t $t $active)
   (if (== $active ()) ()
     (cons-atom (($t (car-atom $active)) 0) (cyclic-producer:init-ranks-t $t (cdr-atom $active)))))

(= (cyclic-producer:build-ranks-all $comp $lts $obs $choices $active $odds)
   (if (== $odds ()) ()
     (let* (($t (car-atom $odds))
            ($r0 (cyclic-producer:init-ranks-t $t $active))
            ($rt (cyclic-producer:rank-iter (+ (size-atom $active) 1) $comp $lts $obs $choices $t $r0 $active)))
       (cyclic-producer:append $rt
         (cyclic-producer:build-ranks-all $comp $lts $obs $choices $active (cdr-atom $odds))))))

; Extract lexical back-links from reachable active positions
(= (cyclic-producer:extract-backlinks (Compiled $nodes $md) $choices $todo)
   (if (== $todo ()) ()
     (let* (($u (car-atom $todo))
            ($rest (cyclic-producer:extract-backlinks (Compiled $nodes $md) $choices (cdr-atom $todo))))
       (case $u
         (((Pos $s $addr $pol)
            (case (cyclic-mu:node-at $nodes $addr)
              (((Some (Node $a (NVar $baddr $bk $bd) $d $np))
                 (cons-atom (BackLink $u (Pos $s $baddr $pol)) $rest))
               ($other $rest)))))))))

; Filter choices to those whose key lies in $reach
(= (cyclic-producer:restrict-choices $reach $choices)
   (if (== $choices ()) ()
     (let $p (car-atom $choices)
       (if (cyclic-producer:mem (car-atom $p) $reach)
         (cons-atom $p (cyclic-producer:restrict-choices $reach (cdr-atom $choices)))
         (cyclic-producer:restrict-choices $reach (cdr-atom $choices))))))

; Main Producer A entry point:
;   Synthesizes a candidate (ProducedProof $strategy $measure $proof-graph)
;   or (ProducedDisproof $dual-strategy) for ($lts, $obs, $phi, $start).
(= (cyclic-producer:synthesize-parity $lts $obs $phi $start)
   (case (cyclic-mu:compile $phi)
     (((CompileError $tag $det) (ProducerUnsupported (CompileError $tag $det)))
      ((Compiled $ns $md)
        (let* (($comp (Compiled $ns $md))
               ($root (Pos $start 0 True))
               ($arena (cyclic-producer:enum-arena-bfs $comp $lts ($root) ($root))))
          (case (cyclic-producer:zielonka $comp $lts $obs $arena)
            (((ZRes $w0 $ch0 $w1 $ch1)
               (if (cyclic-producer:mem $root $w0)
                 (let* (($reach (cyclic-mu:reachable-ctrl $comp $lts $ch0 $root))
                        ($rch (cyclic-producer:restrict-choices $reach $ch0))
                        ($strat (Strategy MaxEven $reach $rch))
                        ($odds (cyclic-mu:collect-odd-prios $comp $lts $obs $reach ()))
                        ($ranks (cyclic-producer:build-ranks-all $comp $lts $obs $rch $reach $odds))
                        ($meas (Measure $ranks))
                        ($bls (cyclic-producer:extract-backlinks $comp $rch $reach))
                        ($pg (ProofGraph MaxEven $root $reach $rch $bls ())))
                   (ProducedProof $strat $meas $pg))
                 ; Root lost: synthesize a verifier strategy at the DUAL position (Pos $start 0 False).
                 (let* (($droot (Pos $start 0 False))
                        ($darena (cyclic-producer:enum-arena-bfs $comp $lts ($droot) ($droot))))
                   (case (cyclic-producer:zielonka $comp $lts $obs $darena)
                     (((ZRes $dw0 $dch0 $dw1 $dch1)
                        (let* (($dreach (cyclic-mu:reachable-ctrl $comp $lts $dch0 $droot))
                               ($drch (cyclic-producer:restrict-choices $dreach $dch0)))
                          (ProducedDisproof (Strategy MaxEven $dreach $drch))))))))))))))))

; ------------------------- Producer C: Horn CyclicCert potential synthesizer

(= (cyclic-producer:extract-vids $obligs)
   (if (== $obligs ()) ()
     (case (car-atom $obligs)
       (((Oblig $vid $r $qs $cl $qrho) (cons-atom $vid (cyclic-producer:extract-vids (cdr-atom $obligs))))))))

(= (cyclic-producer:cedges-to-wedges $cedges)
   (if (== $cedges ()) ()
     (case (car-atom $cedges)
       (((CEdge $u $bi $v $d) (cons-atom (WEdge $u $v $d) (cyclic-producer:cedges-to-wedges (cdr-atom $cedges))))))))

(= (cyclic-producer:synthesize-cyclic-horn $rmap $obligs $cedges)
   (let* (($verts (cyclic-producer:extract-vids $obligs))
          ($wedges (cyclic-producer:cedges-to-wedges $cedges)))
     (case (cyclic-horn:check-no-nonneg-cycle $verts $wedges)
       (((NoNonNegCycleOk $scale $pots)
          (ProducedCyclicCert (CyclicCert $rmap $scale $pots $obligs $cedges)))
        ($bad (ProducerFailed $bad))))))
