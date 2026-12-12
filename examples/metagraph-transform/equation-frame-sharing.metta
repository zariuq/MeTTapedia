; A caller variable and an outer private variable reach two child calls.
; Each child also returns a fresh private variable twice.
(= (frame-child $x $up) (frame-part $x $up $v $v))
(= (frame-child $x $up) (frame-part $x $up $v $v))
(= (frame-check $x)
   (let (frame-part $a $p $l $ll) (frame-child $x $outer)
     (let (frame-part $b $q $r $rr) (frame-child $x $outer)
       (alias-word (== $a $x) (== $b $x) (== $p $outer) (== $q $outer)
                   (== $l $ll) (== $r $rr) (== $l $r) (== $l $outer) (== $r $x)))))
!(collapse (frame-check $input))
!(once (frame-check $input))

