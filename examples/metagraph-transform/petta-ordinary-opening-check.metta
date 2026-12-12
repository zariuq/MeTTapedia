; The first head compares the two nested keys: left and right cannot unify.
; The remaining copies bind x and side but leave tail shared with the body.
(= (opening (box $r) (shape (f $r)) (pair $r $tail) bound (keys $k $k))
   (quote impossible))
(= (opening (box $r) (shape (f $r)) (pair $r $tail) bound (keys $first $second))
   (quote (opened $r $tail)))
(= (opening (box $r) (shape (f $r)) (pair $r $tail) bound (keys $first $second))
   (quote (opened $r $tail)))

(= (fill-tail (only yes)) (quote complete))

!(observed
   (collapse
     (let (opened $grounded $remains)
          (opening (box $x) (shape (f rigid)) (pair $x $y) $side
                   (keys (left $y) (right $y)))
          (let $_ (fill-tail (only $remains))
              (quote (visible $x $y $side $grounded $remains))))))
