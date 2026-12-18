; Count pairs with the same prefix at the cut. For k=0 the zero-length
; paths agree. Each shared step has two extensions; a split step has
; four, only two of which agree. No sampling or division is needed.
(= (bit) (amb 0 1))
(= (pair shared) (delay $x (bit) (Pair (run (force $x)) (run (force $x)))))
(= (pair fresh) (let* (($x (bit)) ($y (bit))) (Pair $x $y)))
(= (observe $modes)
   (foldl-atom $modes True $ok $mode
      (let (Pair $x $y) (pair $mode) (if $ok (== $x $y) False))))
(= (count-pairs $modes)
   (let* (($same (count (reify (let True (observe $modes) yes))))
          ($total (count (reify (observe $modes)))))
     (Mass $same $total)))
(= (extend (Mass $yes $all) $mode)
   (let* (($a (* $yes 2))
          ($b (* $all (if (== $mode shared) 2 4)))) (Mass $a $b)))
(= (scan $modes)
   (foldl-atom $modes (Mass 1 1) $v $mode (extend $v $mode)))

; A stronger baseline drops a failed pair immediately. Compute the
; denominator independently so no conditioning on success occurs.
(= (pruned $modes)
   (let* (($all (foldl-atom $modes 1 $n $m (* $n (if (== $m shared) 2 4))))
          ($yes (count (reify
            (foldl-atom $modes True $a $m
              (let (Pair $x $y) (pair $m) (if (== $x $y) True (empty))))))))
      (Mass $yes $all)))

; The multiplicities of independent coordinates also admit two
; separate products. No enumeration or retained partial evidence.
(= (products $modes)
   (let* (($yes (foldl-atom $modes 1 $n $m (* $n 2)))
          ($all (foldl-atom $modes 1 $n $m (* $n (if (== $m shared) 2 4)))))
      (Mass $yes $all)))
!(count-pairs (shared fresh fresh))
!(pruned (shared fresh fresh))
!(products (shared fresh fresh))
!(scan (shared fresh fresh))
!(scan (fresh fresh fresh fresh fresh fresh fresh fresh fresh fresh))
