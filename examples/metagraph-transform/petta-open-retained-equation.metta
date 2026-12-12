; The first candidate clashes. Each remaining alternative owns a
; substitution of the same caller unknowns.
(= (open-resume wrong-head $payload $out) impossible)
(= (open-resume $fn $payload left)
   (let* (($_ (remove-atom &self (= (open-resume $old-fn $old-payload right)
                                    ($old-fn $old-payload))))
          ($_ (add-atom &self (= (open-resume $new-fn $new-val new) (quote replacement))))
          ($_ (add-atom &self (= (late-bound (box settled)) (quote done)))))
       (quote edited)))
(= (open-resume $fn $payload right) ($fn $payload))
(= (open-resume $fn $payload right) ($fn $payload))

!(observed (collapse (let $result (open-resume late-bound (box $shared) $side)
    (if (== $side left)
        (quote (left $result))
        (quote (matched $side $shared $result))))))
!(fresh (collapse (open-resume late-bound (box ignored) new)))
!(right-now (collapse (open-resume late-bound (box settled) right)))
