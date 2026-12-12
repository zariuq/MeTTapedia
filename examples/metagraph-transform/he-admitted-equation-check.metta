; The literal directional clause must never bind the caller. The ordinary
; clause can bind it, and the directional pattern carries it into the body.
(=% (mixed rigid rigid) (let $ignored (println! forbidden-effect) forbidden))
(= (mixed rigid rigid) (let $ignored (println! ordinary-effect) ordinary-body))
(=% (mixed $x $x) (let $ignored (println! directional-effect) (kept $x $private)))
!(collapse (mixed $open $open))
!(collapse (mixed $left $right))

; A later alternative is still owed by the lease after this body removes
; its source. The next fresh call takes only the remaining rule.
(=% (changed $x)
  (let $_ (remove-atom &self (=% (changed a) (let $_ (println! later-effect) later)))
    first))
(=% (changed a) (let $_ (println! later-effect) later))
!(collapse (changed a))
!(collapse (changed a))

; Operator terms are first-order constructor data too.
(=% ((check-k $x) $y) (kept-operator $x))
!((check-k $argument) tail)
