; The payload has one slot, but its element is still a caller variable.
; Two equal pending alternatives own that binding independently.
(: shape-choice (-> Atom Atom Atom %Undefined%))
(= (shape-choice $fn $payload editor) (quote edit))
(= (shape-choice $fn $payload resume) ($fn $payload))
(= (shape-choice $fn $payload resume) ($fn $payload))

(= (reveal-shape $value)
   (let* (($_ (remove-atom &self (= (shape-choice $f $arg resume) ($f $arg))))
          ($_ (remove-atom &self (= (late-fill (vec a)) (quote done))))
          ($_ (remove-atom &self (= (late-fill (vec b)) (quote done))))
          ($_ (add-atom &self (= (late-fill (vec $value)) (quote done)))))
       (quote exposed)))

(= (restore-shape-choices)
   (let* (($_ (add-atom &self (= (shape-choice $f $arg resume) ($f $arg))))
          ($_ (add-atom &self (= (shape-choice $f $arg resume) ($f $arg)))))
       (quote armed)))

(= (observe-shape $value)
   (let $answer (shape-choice late-fill (vec $unknown) $phase)
     (if (== $phase editor)
         (reveal-shape $value)
         (quote (bound $unknown $answer)))))

; A cut takes the edit result but does not open either deleted alternative.
!(cut (once (observe-shape a)))
!(fresh (collapse (shape-choice late-fill (vec a) resume)))
!(restore-shape-choices)

; Same visible arity, same saved declaration, different fresh bindings.
!(with-b (collapse (observe-shape b)))
!(fresh (collapse (shape-choice late-fill (vec b) resume)))
!(restore-shape-choices)
!(with-a (collapse (observe-shape a)))
!(fresh (collapse (shape-choice late-fill (vec a) resume)))
