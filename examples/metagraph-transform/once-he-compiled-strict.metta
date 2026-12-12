; The recursive suffix is in a strict operand, not in the root suffix.
(= (strict-operand) first-value)
(= (strict-operand) (strict-suffix 4))
(= (strict-suffix 0) second-value)
(= (strict-suffix $n)
   (if (> $n 0) (strict-suffix (- $n 1)) (superpose ())))
(= (strict-root) (let $value (strict-operand) (delivered $value)))
(= (strict-root) too-late)
!(collapse (once (strict-root)))

; Only the reached operand must be finite. This head has an independent
; cyclic suffix, but the reached subcall has no path to it.
(= (finite-operand) first-finite)
(= (finite-operand) second-finite)
(= (mixed-root) (let $v (finite-operand) (delivered $v)))
(= (mixed-root) (mixed-root))
!(collapse (once (mixed-root)))
