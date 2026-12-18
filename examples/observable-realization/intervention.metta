; Two independent fair bits. Reading B may disturb A, never B.
!(import! &self tmetta)

(= (probe A $mode (Bits $a $b)) (Reply $a (Bits $a $b)))
(= (probe B quiet (Bits $a $b)) (Reply $b (Bits $a $b)))
(= (probe B flip (Bits $a $b))
   (let $changed (- 1 $a) (Reply $b (Bits $changed $b))))

; The plan is data. Follow the actual successor, not a fresh copy.
(= (play stop $mode $state) end)
(= (play (Then $action $later) $mode $state)
   (let (Reply $bit $next) (probe $action $mode $state)
     (let $tail (play $later $mode $next) (Saw $bit $tail))))
(= (outcomes $plan $mode)
   (let* (($a (amb 0 1)) ($b (amb 0 1)))
     (play $plan $mode (Bits $a $b))))

; Search the plans by length. A transcript's multiplicity out of four
; is its likelihood. Compare counts rather than just distinct reports.
(= (plans $n)
   (if (== $n 0) stop
     (let* (($smaller (- $n 1)) ($p (amb A B)) ($rest (plans $smaller)))
       (Then $p $rest))))
(= (hits $plan $mode $tape)
   (count (reify (let $r (outcomes $plan $mode) (if (== $r $tape) yes (empty))))))
(= (difference $plan)
   (let $tape (outcomes $plan quiet)
     (if (== (hits $plan quiet $tape) (hits $plan flip $tape)) (empty) $tape)))
(= (discover $n)
   (let $plan (plans $n)
     (if (> (count (reify (difference $plan))) 0) $plan (empty))))

!(count (reify (discover 1)))
!(count (reify (discover 2)))
!(discover 3)
!(let $p (discover 3) (outcomes $p quiet))
!(let $p (discover 3) (outcomes $p flip))
!(count (reify (difference (Then A (Then B (Then B (Then A stop)))))))

; This action's reply is not used. Omitting the action changes the result.
(= (changed (Saw $a (Saw $unused (Saw $b end)))) (if (== $a $b) no yes))
!(let $p (discover 3) (let $log (outcomes $p quiet) (changed $log)))
!(let $p (discover 3) (let $log (outcomes $p flip) (changed $log)))
