; Was the choice already made? Every edge occurrence has equal weight
; within a state. The first theory remembers, the second draws afresh.
!(import! &self tmetta)
!(bind! &model (new-space))
!(bind! &book (new-space))
!(add-atom &model (edge early start 0 zero))
!(add-atom &model (edge early start 1 one))
!(add-atom &model (edge early zero 0 zero))
!(add-atom &model (edge early one 1 one))
!(add-atom &model (edge late start 0 start))
!(add-atom &model (edge late start 1 start))

(= (probe $h $s) (match &model (edge $h $s $b $t) (Seen $b $t)))
(= (once-bit $h) (let (Seen $b $s) (probe $h start) $b))
(= (twice-bit $h)
   (let (Seen $b $s) (probe $h start)
     (let (Seen $c $t) (probe $h $s) (Pair $b $c))))

!(once-bit early)
!(once-bit late)
!(twice-bit early)
!(twice-bit late)

; A finite experiment menu. Compare likelihoods by cross multiplication.
(= (ask one $h) (once-bit $h))
(= (ask two $h) (twice-bit $h))
(= (size $q $h) (count (reify (ask $q $h))))
(= (hits $q $h $o)
   (count (reify (let $r (ask $q $h) (if (== $r $o) yes (empty))))))
(= (weights $q $o)
   (let* (($a (hits $q early $o)) ($b (hits $q late $o))
          ($x (size $q early)) ($y (size $q late))
          ($u (* $a $y)) ($v (* $b $x))) (Odds $u $v)))
(= (distinct $q)
   (let $o (amb (ask $q early) (ask $q late))
     (let (Odds $a $b) (weights $q $o) (if (== $a $b) (empty) $o))))
(= (choose-test)
   (if (> (count (reify (distinct one))) 0) one
     (if (> (count (reify (distinct two))) 0) two indistinguishable)))
(= (revise $q $o)
   (let (Odds $a $b) (weights $q $o)
     (let $total (+ $a $b)
       (if (== $total 0) anomaly (EarlyMass $a $total)))))

!(choose-test)
!(let $q (choose-test)
   (let $o (ask $q late) (let $p (revise $q $o) (Observed $q $o $p))))
!(revise two (Pair 0 2))

; Admit one recorded event, not the entire catalogue of possibilities.
!(add-atom &book (pending e1 two (Pair 0 0)))
(= (record $id)
   (let (Input $q $o) (match &book (pending $id $q $o) (Input $q $o))
     (let $p (revise $q $o)
       (transform &book (take (pending $id $q $o)) (entry $id $q $o $p)))))
!(reflect (record e1))
!(reflect (record e1))

; Change a hypothesis, not the observed evidence. The two theories
; now make identical predictions on this menu.
!(count (transform &model (take (edge early start 0 zero)) (edge early start 0 start)))
!(count (transform &model (take (edge early start 1 one)) (edge early start 1 start)))
!(choose-test)
!(revise two (Pair 0 0))
!(get-atoms &book)

; A different experiment: one terminal read after arming. Compare
; two authorized simulated suffixes after the SAME arming action.
(= (coin) (amb 0 1))
!(delay $cell (coin) (Pair (run (force $cell)) (run (force $cell))))
!(let $code (hold (coin)) (Pair (run $code) (run $code)))
