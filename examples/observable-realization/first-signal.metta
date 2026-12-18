; The archive is reusable. The specimen can be sampled only once.
!(import! &self tmetta)
!(bind! &archive (new-space))
!(bind! &sample (new-space))
!(add-atom &archive (Signal 0 0))
!(add-atom &archive (Signal 1 0))
!(add-atom &archive (Signal 2 1))
!(add-atom &archive (Signal 3 1))
!(add-atom &sample (Full (Bits 1 0 1 0)))

(= (at 0 (Bits $a $b $c $d)) $a)
(= (at 1 (Bits $a $b $c $d)) $b)
(= (at 2 (Bits $a $b $c $d)) $c)
(= (at 3 (Bits $a $b $c $d)) $d)
(= (access (Used $i $bit) $j) 0)
(= (access (Full $tape) $i)
   (let $b (at $i $tape)
     (let $_ (transform &sample (take (Full $tape)) (Used $i $b)) $b)))
(= (read-once $i)
   (let $old (match &sample $cell $cell) (access $old $i)))

; On finding the first signal, invoke the given callback with its position.
(= (apply-at (lam (ctx $body (idx 0))) $x) (run (ctx $body $x)))
(= (scan $i $budget $callback)
   (if (== $budget 0) pending
     (let $on (match &archive (Signal $i $value) $value)
       (if (== $on 1) (apply-at $callback $i)
         (let* (($next (+ $i 1)) ($less (- $budget 1)))
           (scan $next $less $callback))))))

(= (verify $i $a $b)
   (if (== $a $b) (Confirmed $i $a $b) (Mismatch $i $a $b)))
(= (confirm $i)
   (delay $cell (read-once $i)
     (let* (($a (force $cell)) ($b (force $cell))) (verify $i $a $b))))
(= (unshared $i)
   (let* (($a (read-once $i)) ($b (read-once $i))) (verify $i $a $b)))

!(scan 0 2 (lam (confirm (idx 0))))
!(get-atoms &sample)
!(scan 0 4 (lam (confirm (idx 0))))
!(get-atoms &sample)

; Restore a simulated input to test the unshared program independently.
!(count (transform &sample (take (Used 2 1)) (Full (Bits 1 0 1 0))))
!(scan 0 4 (lam (unshared (idx 0))))
!(get-atoms &sample)
