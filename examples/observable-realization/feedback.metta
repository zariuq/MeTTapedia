; A pair of observers. Their local update is a program over proposals.
; Synchronous iteration and solving their equations are different clients.
!(import! &self tmetta)
(= (update swap $input (Pair $a $b))
   (if (== $a $b) (Pair $input $input) (Pair $b $a)))
(= (update opposite $input (Pair $a $b))
   (let $other (- 1 $a) (Pair $a $other)))
(= (update agree $input (Pair $a $b)) (Pair $a $a))
(= (update liar $input (Pair $a $b))
   (let $other (- 1 $a) (Pair $other $b)))

; The visible input is a report, not necessarily the actual pair of bits.
; Enumerate compatible simulated worlds before testing a public question.
(= (visible full $x $y) $y)
(= (visible first $x $y) (if (== $x 1) $y 0))
(= (test (Table $a $b $c $d) (Pair $x $y))
   (if (== $x 0) (if (== $y 0) $a $b) (if (== $y 0) $c $d)))
(= (update (duo $view $rule) (Report $x $seen) (Pair $a $b))
   (let* (($y (amb 0 1)) ($actual (visible $view $x $y)))
     (if (== $actual $seen)
       (let* (($flip (ask $rule (Pair $x $y)))
              ($other (if (== $flip 0) $a (- 1 $a))))
         (Pair $a $other))
       (empty))))

(= (solutions $kind $input)
   (let* (($a (amb 0 1)) ($b (amb 0 1))
          ($proposed (Pair $a $b)) ($actual (update $kind $input $proposed)))
     (if (== $actual $proposed) $actual (empty))))

; Give the same candidate to a question supplied as code.
(= (left (Pair $a $b)) $a)
(= (different (Pair $a $b)) (if (== $a $b) 0 1))
(= (ask (lam (ctx $body (idx 0))) $pair) (run (ctx $body $pair)))
(= (witnesses $kind $input $question $bit)
   (count (reify
     (let $s (solutions $kind $input)
       (let $v (ask $question $s) (if (== $v $bit) $s (empty)))))))
(= (verdict $kind $input $question)
   (let* (($zero (witnesses $kind $input $question 0))
          ($one (witnesses $kind $input $question 1)))
     (if (== $zero 0)
         (if (== $one 0) inconsistent (Settled 1))
         (if (== $one 0) (Settled 0) undetermined))))

(= (publish $view $table $x $seen)
   (verdict (duo $view (lam (test $table (idx 0))))
            (Report $x $seen) (lam (different (idx 0)))))

!(let* (($x (Pair 0 1)) ($y (update swap 1 $x)) ($z (update swap 1 $y)))
   (Rounds $x $y $z))
!(solutions swap 1)
!(verdict swap 1 (lam (left (idx 0))))
!(verdict swap 0 (lam (left (idx 0))))
!(solutions opposite 0)
!(verdict opposite 0 (lam (left (idx 0))))
!(verdict opposite 0 (lam (different (idx 0))))
!(verdict liar 0 (lam (different (idx 0))))

; Keep one definition view, replace the current policy and ask again.
; The question, input and two agent names have not changed.
(= (stance) opposite)
!(let* (($world (equations:snapshot &self))
        ($question (lam (different (idx 0))))
        ($old (stance))
        ($then (verdict $old 0 $question))
        ($_ (transform &self (take (= (stance) opposite)) (= (stance) agree)))
        ($live (stance))
        ($now (verdict $live 0 $question))
        ($pinned (equations:reduce $world (hold (stance))))
        ($again (verdict $pinned 0 $question)))
   (Revision $then $now $again))

; One bit of memory changes the observation at a later silent tick.
(= (ever $archive)
   (foldl-atom $archive 0 $past $input (if (== $past 1) 1 $input)))
!(ever (0 0 0 0))
!(ever (0 1 0 0))

; Four entries in 00,01,10,11 order. Publish disagreement, not orientation.
!(publish full  (Table 0 1 0 1) 0 0)
!(publish first (Table 0 1 0 1) 0 0)
!(publish first (Table 0 0 0 1) 0 0)
!(publish first (Table 0 0 0 1) 1 1)
!(publish first (Table 0 0 0 1) 0 1)
