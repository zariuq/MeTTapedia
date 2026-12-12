; Run in PeTTa extended. An entered call retains its candidates, but each
; reached head attempt still reads the live equality. Fresh calls see the
; new class, and neither edit removes the written equation itself.
(=e shrink-call shrink-peer)
(= (shrink-call $x first)
   (let $_ (remove-atom &self (=e shrink-call shrink-peer)) (quote edited)))
(= (shrink-peer $x second) (quote (peer $x)))
!(shrink-old (collapse (let $result (shrink-call token $side)
  (quote (picked $side $result)))))
!(shrink-fresh (collapse (shrink-call token second)))
!(shrink-written (collapse (shrink-peer token second)))

(= (grow-call $x first)
   (let $_ (add-atom &self (=e grow-call grow-peer)) (quote edited)))
(= (grow-peer $x second) (quote (peer $x)))
!(grow-old (collapse (let $result (grow-call token $side)
  (quote (picked $side $result)))))
!(grow-fresh (collapse (grow-call token second)))
!(grow-written (collapse (grow-peer token second)))

(=e steady-call steady-peer)
(= (steady-call $x first) (quote edited))
(= (steady-peer $x second) (quote (peer $x)))
!(steady (collapse (let $result (steady-call token $side)
  (quote (picked $side $result)))))
