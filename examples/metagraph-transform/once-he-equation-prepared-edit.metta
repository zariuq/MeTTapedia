(= (two-answers)
   (let $side-effect (println! (ran fresh-a)) replacement))
(= (two-answers)
   (let $side-effect (println! (ran fresh-b)) replacement))
(= (selected-value) (+ 39 3))

; Keep a single occurrence of the same head in one enclosing evaluation.
; The prepared body is replaced by a branching body, then by a new scalar.
!(let* (($old (once (selected-value)))
        ($drop-old (remove-atom &self (= (selected-value) (+ 39 3))))
        ($add-branch (add-atom &self (= (selected-value) (two-answers))))
        ($branch (once (selected-value)))
        ($drop-branch (remove-atom &self (= (selected-value) (two-answers))))
        ($add-new (add-atom &self (= (selected-value) (+ 43 2))))
        ($new (once (selected-value))))
   (observed $old $branch $new))

; The declaration concerns the next call's argument, not the previous
; answer. The first call evaluates the operand; the held call must not.
(= (effectful-operand)
   (let $side-effect (println! (ran operand)) sample))
(= (ignores-argument $ignored) kept)
!(let* (($eager (once (ignores-argument (effectful-operand))))
        ($install (add-atom &self (: ignores-argument (-> Atom Atom))))
        ($held (once (ignores-argument (effectful-operand)))))
   (observed-demand $eager $held))
