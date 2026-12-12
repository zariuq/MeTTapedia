; The host functions the relations of LeanKernelHost.metta ask, over the space's atoms:
;   (lk:const NAME RECORD)      the environment: the record of each admitted constant
;   (lk:lean-name KEY NAME)     the names the logic refers to, by key (kn:quot, ...)
;   (lk:n ID PRE STR)           the export's names, as the reader stores them
;   (lk:fresh-base B)           the first id no name of the export and no key uses
; A text's character codes are its Unicode scalar values, as binary naturals.
; The quotient is initialized when the environment holds a quotient record.
; A name without an atom has no record: the answer is (opt:none).
;   (lk:eqns-for HEAD EQNS)     the equations installed under the head constant HEAD, in order of
;                               admission (binding.metta); a head without an atom has none.

(= (lkhost:eqns-for $n)
   (let $ds (collapse (match &self (lk:eqns-for $n $x) $x))
     (if (== $ds ()) (eqns:nil) (car-atom $ds))))

(= (lkhost:env-const $n)
   (let $cs (collapse (match &self (lk:const $n $ci) $ci))
     (if (== $cs ()) (opt:none) (opt:some (car-atom $cs)))))

(= (lkhost:lean-name $k)
   (let $ns (collapse (match &self (lk:lean-name $k $n) $n))
     (if (== $ns ()) (opt:none) (opt:some (car-atom $ns)))))

(= (lkhost:quot-init)
   (if (== (collapse (match &self (lk:const $n (ci:quotInfo $m $u $t $k)) $n)) ()) (bool:f) (bool:t)))

(= (lkhost:text-eq $a $b) (if (== $a $b) (bool:t) (bool:f)))

!(import! &self str)

(= (lkhost:text-codes $t) (lkhost:nums (str:codepoint-values $t)))
(= (lkhost:nums $cs)
   (if (== (size-atom $cs) 0) (nums:nil)
       (let* (($c (car-atom $cs)) ($rest (cdr-atom $cs)))
         (nums:cons (lkhost:num $c) (lkhost:nums $rest)))))
(= (lkhost:num $n) (if (== $n 0) (num:zero) (num:pos (lkhost:pos $n))))
(= (lkhost:pos $n)
   (if (== $n 1) (pos:one)
       (let $half (/ (- $n (% $n 2)) 2)
         (if (== (% $n 2) 0) (pos:bit0 (lkhost:pos $half)) (pos:bit1 (lkhost:pos $half))))))

; The recursor of the type former TYPE, by its text among the export's names: TYPE.rec at K = 0,
; TYPE.rec_K above.  A name the export lacks gets a fresh id past (lk:fresh-base B), one for each
; type former and K, so that, like Spec's names, distinct names stay distinct.
(= (lkhost:rec-name $t $k)
   (let* (($pre (lkhost:name-value $t))
          ($n (lkhost:unary-value $k))
          ($s (if (== $n 0) "rec" (str:concat "rec_" (repr $n))))
          ($ids (collapse (match &self (lk:n $i $pre $s) $i))))
     (if (== $ids ()) (lkhost:fresh-name $pre $n) (lkhost:name (car-atom $ids)))))
(= (lkhost:fresh-name $a $b)
   (let $base (match &self (lk:fresh-base $x) $x)
     (lkhost:name (+ $base (+ $b (/ (* (+ $a $b) (+ (+ $a $b) 1)) 2))))))
(= (lkhost:name-value (nm:nil)) 0)
(= (lkhost:name-value (nm:o $m)) (* 2 (lkhost:name-value $m)))
(= (lkhost:name-value (nm:i $m)) (+ 1 (* 2 (lkhost:name-value $m))))
(= (lkhost:unary-value (nat:z)) 0)
(= (lkhost:unary-value (nat:s $m)) (+ 1 (lkhost:unary-value $m)))
(= (lkhost:name $n)
   (if (== $n 0) (nm:nil)
       (let $half (/ (- $n (% $n 2)) 2)
         (if (== (% $n 2) 0) (nm:o (lkhost:name $half)) (nm:i (lkhost:name $half))))))
