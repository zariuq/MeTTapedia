; certificate verifier and query engine for convergent
; term-rewriting models extracted from saturated ATP runs (Vampire / E / Relay).
;
; Explicit object syntax (never conflates host MeTTa variables with FOL vars):
;   Term: (Var x) | (Const c) | (App f (t1 ... tk)) | (Hole) | (OpaqueTail)
;   Rule: (Rule lhs rhs)
;   Sig:  (Sig (c1 c2 ...) ((f1 ar1) (f2 ar2) ...))
;   Eq:   (Eq s t) | (Neq s t)

; ============================================================================
; 1. Basic list & set utilities
; ============================================================================

(= (trs:null $xs) (== $xs ()))

(= (trs:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($h $t) (decons-atom $xs)
         (cons-atom $h (trs:append $t $ys)))))

(= (trs:reverse-acc $xs $acc)
   (if (== $xs ()) $acc
       (let ($h $t) (decons-atom $xs)
         (trs:reverse-acc $t (cons-atom $h $acc)))))
(= (trs:reverse $xs) (trs:reverse-acc $xs ()))

(= (trs:mem $x $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (== $h $x) True (trs:mem $x $t)))))

(= (trs:nodup $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (trs:mem $h $t) False (trs:nodup $t)))))

(= (trs:all $pred $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if ($pred $h) (trs:all $pred $t) False))))

(= (trs:any $pred $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if ($pred $h) True (trs:any $pred $t)))))

(= (trs:map $fn $xs)
   (if (== $xs ()) ()
       (let ($h $t) (decons-atom $xs)
         (cons-atom ($fn $h) (trs:map $fn $t)))))

(= (trs:len $xs)
   (if (== $xs ()) 0
       (let ($h $t) (decons-atom $xs) (+ 1 (trs:len $t)))))

(= (trs:max $a $b) (if (> $a $b) $a $b))

(= (trs:assoc $k $alist)
   (if (== $alist ()) None
       (let (($ak $av) $rest) (decons-atom $alist)
         (if (== $ak $k) (Some $av) (trs:assoc $k $rest)))))

(= (trs:is-int $x)
   (if (== (get-type $x) Number)
       (== (repr $x) (repr (floor-math $x)))
       False))

; ============================================================================
; 2. Term inspection, signature well-formedness, size, depth, variables
; ============================================================================

(= (trs:sig-has-const (Sig $cs $fs) $c) (trs:mem $c $cs))

(= (trs:sig-arity (Sig $cs $fs) $f) (trs:assoc $f $fs))

(= (trs:sig-valid (Sig $cs $fs))
   (and (not (== $cs ()))
        (and (trs:nodup $cs)
             (and (trs:nodup (trs:map trs:fst $fs))
                  (trs:all trs:valid-fdecl $fs)))))

(= (trs:fst ($a $b)) $a)
(= (trs:snd ($a $b)) $b)
(= (trs:valid-fdecl ($f $ar)) (if (trs:is-int $ar) (> $ar 0) False))

(= (trs:wf-term $sig $allow-vars $t)
   (case $t
     (((Var $x) $allow-vars)
      ((Const $c) (trs:sig-has-const $sig $c))
      ((App $f $args)
       (case (trs:sig-arity $sig $f)
         (((Some $ar)
           (if (== (trs:len $args) $ar)
               (trs:wf-terms $sig $allow-vars $args)
               False))
          ($other False))))
      ($other False))))

(= (trs:wf-terms $sig $allow-vars $ts)
   (if (== $ts ()) True
       (let ($h $t) (decons-atom $ts)
         (if (trs:wf-term $sig $allow-vars $h)
             (trs:wf-terms $sig $allow-vars $t)
             False))))

(= (trs:vars-acc $t $acc)
   (case $t
     (((Var $x) (if (trs:mem $x $acc) $acc (cons-atom $x $acc)))
      ((Const $c) $acc)
      ((App $f $args) (trs:vars-list-acc $args $acc))
      ($other $acc))))

(= (trs:vars-list-acc $ts $acc)
   (if (== $ts ()) $acc
       (let ($h $t) (decons-atom $ts)
         (trs:vars-list-acc $t (trs:vars-acc $h $acc)))))

(= (trs:vars $t) (trs:vars-acc $t ()))

(= (trs:subset $xs $ys)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (trs:mem $h $ys) (trs:subset $t $ys) False))))

(= (trs:occurs $x $t)
   (case $t
     (((Var $y) (== $x $y))
      ((Const $c) False)
      ((App $f $args) (trs:occurs-list $x $args))
      ($other False))))

(= (trs:occurs-list $x $ts)
   (if (== $ts ()) False
       (let ($h $t) (decons-atom $ts)
         (if (trs:occurs $x $h) True (trs:occurs-list $x $t)))))

(= (trs:size $t)
   (case $t
     (((Var $x) 1)
      ((Const $c) 1)
      ((Hole) 1)
      ((OpaqueTail) 1)
      ((App $f $args) (+ 1 (trs:size-list $args)))
      ($other 1))))

(= (trs:size-list $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (+ (trs:size $h) (trs:size-list $t)))))

(= (trs:depth $t)
   (case $t
     (((Var $x) 0)
      ((Const $c) 0)
      ((Hole) 0)
      ((OpaqueTail) 0)
      ((App $f $args) (+ 1 (trs:depth-list $args)))
      ($other 0))))

(= (trs:depth-list $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (trs:max (trs:depth $h) (trs:depth-list $t)))))

(= (trs:max-lhs-depth $rules)
   (if (== $rules ()) 0
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (trs:max (trs:depth $l) (trs:max-lhs-depth $rest)))))

(= (trs:wf-rule $sig (Rule $l $r))
   (case $l
     (((Var $x) False)
      ($nonvar
       (and (trs:wf-term $sig True $l)
            (and (trs:wf-term $sig True $r)
                 (trs:subset (trs:vars $r) (trs:vars $l))))))))

(= (trs:wf-rules $sig $rules)
   (if (== $rules ()) True
       (let ($h $t) (decons-atom $rules)
         (if (trs:wf-rule $sig $h) (trs:wf-rules $sig $t) False))))

; ============================================================================
; 3. Substitutions, non-left-linear-safe matching, occurs-check MGU
; ============================================================================

(= (trs:subst $env $t)
   (case $t
     (((Var $x)
       (case (trs:assoc $x $env)
         (((Some $v) $v)
          (None (Var $x)))))
      ((Const $c) (Const $c))
      ((Hole) (Hole))
      ((OpaqueTail) (OpaqueTail))
      ((App $f $args) (App $f (trs:subst-list $env $args)))
      ($other $other))))

(= (trs:subst-list $env $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (trs:subst $env $h) (trs:subst-list $env $t)))))

(= (trs:rename $tag $t)
   (case $t
     (((Var $x) (Var ($tag $x)))
      ((Const $c) (Const $c))
      ((App $f $args) (App $f (trs:rename-list $tag $args)))
      ($other $other))))

(= (trs:rename-list $tag $ts)
   (if (== $ts ()) ()
       (let ($h $t) (decons-atom $ts)
         (cons-atom (trs:rename $tag $h) (trs:rename-list $tag $t)))))

; Exact pattern matching (handles non-left-linear repeated variables)
(= (trs:match $pat $t $env)
   (case $pat
     (((Var $x)
       (case (trs:assoc $x $env)
         (((Some $bound) (if (== $bound $t) (Ok $env) Fail))
          (None (Ok (cons-atom ($x $t) $env))))))
      ((Const $c)
       (if (== $t (Const $c)) (Ok $env) Fail))
      ((App $f $pargs)
       (case $t
         (((App $g $targs)
           (if (and (== $f $g) (== (trs:len $pargs) (trs:len $targs)))
               (trs:match-list $pargs $targs $env)
               Fail))
          ($other Fail))))
      ($other Fail))))

(= (trs:match-list $ps $ts $env)
   (if (== $ps ()) (Ok $env)
       (let* ((($ph $pt) (decons-atom $ps))
              (($th $tt) (decons-atom $ts)))
         (case (trs:match $ph $th $env)
           (((Ok $env2) (trs:match-list $pt $tt $env2))
            (Fail Fail))))))

; Martelli-Montanari unification with strict occurs check
(= (trs:subst-env $x $val $env)
   (if (== $env ()) ()
       (let (($k $v) $rest) (decons-atom $env)
         (cons-atom ($k (trs:subst (($x $val)) $v))
                    (trs:subst-env $x $val $rest)))))

(= (trs:subst-pairs $x $val $pairs)
   (if (== $pairs ()) ()
       (let (($a $b) $rest) (decons-atom $pairs)
         (cons-atom ((trs:subst (($x $val)) $a) (trs:subst (($x $val)) $b))
                    (trs:subst-pairs $x $val $rest)))))

(= (trs:zip-pairs $xs $ys $acc)
   (if (== $xs ()) $acc
       (let* ((($xh $xt) (decons-atom $xs))
              (($yh $yt) (decons-atom $ys)))
         (cons-atom ($xh $yh) (trs:zip-pairs $xt $yt $acc)))))

(= (trs:unify $pairs $env)
   (if (== $pairs ()) (Ok $env)
       (let (($a $b) $rest) (decons-atom $pairs)
         (if (== $a $b)
             (trs:unify $rest $env)
             (case $a
               (((Var $x)
                 (if (trs:occurs $x $b) Fail
                     (trs:unify (trs:subst-pairs $x $b $rest)
                                (cons-atom ($x $b) (trs:subst-env $x $b $env)))))
                ($nonvar-a
                 (case $b
                   (((Var $y)
                     (if (trs:occurs $y $a) Fail
                         (trs:unify (trs:subst-pairs $y $a $rest)
                                    (cons-atom ($y $a) (trs:subst-env $y $a $env)))))
                    ((App $g $bargs)
                     (case $a
                       (((App $f $aargs)
                         (if (and (== $f $g) (== (trs:len $aargs) (trs:len $bargs)))
                             (trs:unify (trs:zip-pairs $aargs $bargs $rest) $env)
                             Fail))
                        ($other Fail))))
                    ($other Fail))))))))))

; ============================================================================
; 4. Rewriting, normalization, and irreducibility
; ============================================================================

(= (trs:step-root $rules $t)
   (if (== $rules ()) NoStep
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (case (trs:match $l $t ())
           (((Ok $env) (Stepped (trs:subst $env $r)))
            (Fail (trs:step-root $rest $t)))))))

(= (trs:step-args $rules $args)
   (if (== $args ()) NoStep
       (let ($h $t) (decons-atom $args)
         (case (trs:step $rules $h)
           (((Stepped $h2) (Stepped (cons-atom $h2 $t)))
            (NoStep
             (case (trs:step-args $rules $t)
               (((Stepped $t2) (Stepped (cons-atom $h $t2)))
                (NoStep NoStep)))))))))

; Leftmost-outermost / root-first step (terminating + confluent => unique NF)
(= (trs:step $rules $t)
   (case (trs:step-root $rules $t)
     (((Stepped $u) (Stepped $u))
      (NoStep
       (case $t
         (((App $f $args)
           (case (trs:step-args $rules $args)
             (((Stepped $args2) (Stepped (App $f $args2)))
              (NoStep NoStep))))
          ($other NoStep)))))))

(= (trs:norm $rules $fuel $t)
   (if (<= $fuel 0)
       (case (trs:step $rules $t)
         ((NoStep (NF $t))
          ((Stepped $u) (FuelExhausted $t))))
       (case (trs:step $rules $t)
         ((NoStep (NF $t))
          ((Stepped $u) (trs:norm $rules (- $fuel 1) $u))))))

(= (trs:is-normal $rules $t)
   (== (trs:step $rules $t) NoStep))

; ============================================================================
; 5. Termination certificate checkers (Linear Polynomial & LPO)
; ============================================================================

; --- 5a. Linear polynomial interpretation ---
; (LinearCert ((c w) ...) ((f bias (a1 ... ak)) ...))

(= (trs:lin-valid-consts $cs $cw)
   (if (== $cs ()) True
       (let ($c $rest) (decons-atom $cs)
         (case (trs:assoc $c $cw)
           (((Some $w) (if (trs:is-int $w)
                           (if (>= $w 0) (trs:lin-valid-consts $rest $cw) False)
                           False))
            (None False))))))

(= (trs:all-pos-ints $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (trs:is-int $h) (if (> $h 0) (trs:all-pos-ints $t) False) False))))

(= (trs:lin-valid-funcs $fs $fw)
   (if (== $fs ()) True
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (trs:assoc $f $fw)
           (((Some ($bias $coeffs))
             (if (trs:is-int $bias)
                 (if (and (>= $bias 0)
                          (and (== (trs:len $coeffs) $ar)
                               (trs:all-pos-ints $coeffs)))
                     (trs:lin-valid-funcs $rest $fw)
                     False)
                 False))
            ($other False))))))

(= (trs:lin-const $cw $fw $t)
   (case $t
     (((Var $x) 0)
      ((Const $c) (case (trs:assoc $c $cw) (((Some $w) $w) (None 0))))
      ((App $f $args)
       (case (trs:assoc $f $fw)
         (((Some ($bias $coeffs)) (+ $bias (trs:lin-const-args $cw $fw $coeffs $args)))
          ($other 0))))
      ($other 0))))

(= (trs:lin-const-args $cw $fw $coeffs $args)
   (if (== $args ()) 0
       (let* ((($a $at) (decons-atom $coeffs))
              (($t $tt) (decons-atom $args)))
         (+ (* $a (trs:lin-const $cw $fw $t))
            (trs:lin-const-args $cw $fw $at $tt)))))

(= (trs:lin-var $fw $v $t)
   (case $t
     (((Var $x) (if (== $x $v) 1 0))
      ((Const $c) 0)
      ((App $f $args)
       (case (trs:assoc $f $fw)
         (((Some ($bias $coeffs)) (trs:lin-var-args $fw $v $coeffs $args))
          ($other 0))))
      ($other 0))))

(= (trs:lin-var-args $fw $v $coeffs $args)
   (if (== $args ()) 0
       (let* ((($a $at) (decons-atom $coeffs))
              (($t $tt) (decons-atom $args)))
         (+ (* $a (trs:lin-var $fw $v $t))
            (trs:lin-var-args $fw $v $at $tt)))))

(= (trs:lin-vars-ge $fw $l $r $vs)
   (if (== $vs ()) True
       (let ($v $rest) (decons-atom $vs)
         (if (>= (trs:lin-var $fw $v $l) (trs:lin-var $fw $v $r))
             (trs:lin-vars-ge $fw $l $r $rest)
             False))))

(= (trs:lin-check-rule $cw $fw (Rule $l $r))
   (and (> (trs:lin-const $cw $fw $l) (trs:lin-const $cw $fw $r))
        (trs:lin-vars-ge $fw $l $r (trs:append (trs:vars $l) (trs:vars $r)))))

(= (trs:lin-check-rules $cw $fw $rules)
   (if (== $rules ()) True
       (let ($h $t) (decons-atom $rules)
         (if (trs:lin-check-rule $cw $fw $h)
             (trs:lin-check-rules $cw $fw $t)
             False))))

(= (trs:check-linear-interp (Sig $cs $fs) (LinearCert $cw $fw) $rules)
   (if (trs:lin-valid-consts $cs $cw)
       (if (trs:lin-valid-funcs $fs $fw)
           (trs:lin-check-rules $cw $fw $rules)
           False)
       False))

; --- 5b. Lexicographic Path Ordering (LPO) ---
; (LPOCert (sym1 sym2 ...)) where earlier symbol has strictly higher precedence

(= (trs:prec-rank $sym $prec $idx)
   (if (== $prec ()) -1
       (let ($h $t) (decons-atom $prec)
         (if (== $h $sym) $idx (trs:prec-rank $sym $t (+ $idx 1))))))

(= (trs:prec-gt $prec $f $g)
   (let* (($rf (trs:prec-rank $f $prec 0))
          ($rg (trs:prec-rank $g $prec 0)))
     (and (>= $rf 0) (and (>= $rg 0) (< $rf $rg)))))

(= (trs:lpo-valid-prec (Sig $cs $fs) $prec)
   (and (trs:nodup $prec)
        (and (trs:subset $cs $prec)
             (trs:subset (trs:map trs:fst $fs) $prec))))

(= (trs:term-head-args $t)
   (case $t
     (((Const $c) (Sym $c ()))
      ((App $f $args) (Sym $f $args))
      ($other NotSym))))

(= (trs:lpo-ge $prec $s $t)
   (or (== $s $t) (trs:lpo-gt $prec $s $t)))

(= (trs:lpo-any-ge $prec $ss $t)
   (if (== $ss ()) False
       (let ($h $rest) (decons-atom $ss)
         (if (trs:lpo-ge $prec $h $t) True (trs:lpo-any-ge $prec $rest $t)))))

(= (trs:lpo-all-gt $prec $s $ts)
   (if (== $ts ()) True
       (let ($h $rest) (decons-atom $ts)
         (if (trs:lpo-gt $prec $s $h) (trs:lpo-all-gt $prec $s $rest) False))))

(= (trs:lpo-lex-gt $prec $ss $ts)
   (if (== $ss ()) False
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts)))
         (if (== $sh $th)
             (trs:lpo-lex-gt $prec $st $tt)
             (trs:lpo-gt $prec $sh $th)))))

(= (trs:lpo-gt $prec $s $t)
   (case $s
     (((Var $x) False)
      ($nonvar-s
       (case $t
         (((Var $y) (trs:occurs $y $s))
          ($nonvar-t
           (case ((trs:term-head-args $s) (trs:term-head-args $t))
             ((((Sym $f $sargs) (Sym $g $targs))
               (if (trs:lpo-any-ge $prec $sargs $t) True
                   (if (trs:prec-gt $prec $f $g)
                       (trs:lpo-all-gt $prec $s $targs)
                       (if (and (== $f $g) (== (trs:len $sargs) (trs:len $targs)))
                           (and (trs:lpo-lex-gt $prec $sargs $targs)
                                (trs:lpo-all-gt $prec $s $targs))
                           False))))
              ($other False))))))))))

(= (trs:lpo-check-rules $prec $rules)
   (if (== $rules ()) True
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (if (trs:lpo-gt $prec $l $r)
             (trs:lpo-check-rules $prec $rest)
             False))))

(= (trs:check-lpo $sig (LPOCert $prec) $rules)
   (if (trs:lpo-valid-prec $sig $prec)
       (trs:lpo-check-rules $prec $rules)
       False))

(= (trs:check-termination $sig $cert $rules)
   (case $cert
     (((LinearCert $cw $fw) (trs:check-linear-interp $sig (LinearCert $cw $fw) $rules))
      ((LPOCert $prec) (trs:check-lpo $sig (LPOCert $prec) $rules))
      ($other False))))

; ============================================================================
; 6. Exact critical-pair enumeration & joinability (Newman's lemma)
; ============================================================================

; Collect all non-variable subterms of $t together with their context path:
; returns list of (Pos $path $subterm) where $path is list of argument indices
(= (trs:nonvar-positions $t $path)
   (case $t
     (((Var $x) ())
      ((Const $c) ((Pos $path $t)))
      ((App $f $args)
       (cons-atom (Pos $path $t)
                  (trs:nonvar-positions-args $args $path 0)))
      ($other ()))))

(= (trs:nonvar-positions-args $args $path $i)
   (if (== $args ()) ()
       (let ($h $t) (decons-atom $args)
         (trs:append (trs:nonvar-positions $h (trs:append $path ($i)))
                     (trs:nonvar-positions-args $t $path (+ $i 1))))))

(= (trs:replace-at $t $path $new)
   (if (== $path ()) $new
       (let ($i $rest) (decons-atom $path)
         (case $t
           (((App $f $args) (App $f (trs:replace-arg $args $i $rest $new)))
            ($other $t))))))

(= (trs:replace-arg $args $i $rest $new)
   (if (== $args ()) ()
       (let ($h $t) (decons-atom $args)
         (if (== $i 0)
             (cons-atom (trs:replace-at $h $rest $new) $t)
             (cons-atom $h (trs:replace-arg $t (- $i 1) $rest $new))))))

(= (trs:joinable $rules $fuel $u $v)
   (case ((trs:norm $rules $fuel $u) (trs:norm $rules $fuel $v))
     ((((NF $nu) (NF $nv))
       (if (== $nu $nv) JoinOk (NotJoined $u $v $nu $nv)))
      ($other (FuelOut $u $v)))))

(= (trs:check-cp-positions $rules $fuel $i1 $l1 $r1 $i2 $l2 $r2 $positions)
   (if (== $positions ()) Ok
       (let ((Pos $path $sub) $rest) (decons-atom $positions)
         (if (and (== $i1 $i2) (== $path ()))
             (trs:check-cp-positions $rules $fuel $i1 $l1 $r1 $i2 $l2 $r2 $rest)
             (case (trs:unify (($sub $l2)) ())
               ((Fail (trs:check-cp-positions $rules $fuel $i1 $l1 $r1 $i2 $l2 $r2 $rest))
                ((Ok $mgu)
                 (let* (($u (trs:subst $mgu $r1))
                        ($v (trs:subst $mgu (trs:replace-at $l1 $path $r2))))
                   (case (trs:joinable $rules $fuel $u $v)
                     ((JoinOk (trs:check-cp-positions $rules $fuel $i1 $l1 $r1 $i2 $l2 $r2 $rest))
                      ($fail (NotConfluent $i1 $i2 $path $fail))))))))))))

(= (trs:check-cp-inner $rules $fuel $i1 $l1 $r1 $positions $rlist $i2)
   (if (== $rlist ()) Ok
       (let ((Rule $l2 $r2) $rest) (decons-atom $rlist)
         (let* (($rl2 (trs:rename R $l2))
                ($rr2 (trs:rename R $r2)))
           (case (trs:check-cp-positions $rules $fuel $i1 $l1 $r1 $i2 $rl2 $rr2 $positions)
             ((Ok (trs:check-cp-inner $rules $fuel $i1 $l1 $r1 $positions $rest (+ $i2 1)))
              ($fail $fail)))))))

(= (trs:check-cp-outer $rules $fuel $rlist $i1)
   (if (== $rlist ()) Ok
       (let ((Rule $l1 $r1) $rest) (decons-atom $rlist)
         (let* (($rl1 (trs:rename L $l1))
                ($rr1 (trs:rename L $r1))
                ($positions (trs:nonvar-positions $rl1 ())))
           (case (trs:check-cp-inner $rules $fuel $i1 $rl1 $rr1 $positions $rules 0)
             ((Ok (trs:check-cp-outer $rules $fuel $rest (+ $i1 1)))
              ($fail $fail)))))))

(= (trs:check-confluence $rules $fuel)
   (trs:check-cp-outer $rules $fuel $rules 0))

; ============================================================================
; 7. Problem axiom satisfaction & negated-goal separation
; ============================================================================

(= (trs:check-pos-eqs $sig $rules $fuel $eqs)
   (if (== $eqs ()) Ok
       (let ((Eq $s $t) $rest) (decons-atom $eqs)
         (if (and (trs:wf-term $sig True $s) (trs:wf-term $sig True $t))
             (case (trs:joinable $rules $fuel $s $t)
               ((JoinOk (trs:check-pos-eqs $sig $rules $fuel $rest))
                ($fail (AxiomNotJoined $s $t $fail))))
             (MalformedAxiom $s $t)))))

(= (trs:check-neg-eqs $sig $rules $fuel $neqs)
   (if (== $neqs ()) Ok
       (let ((Neq $s $t) $rest) (decons-atom $neqs)
         ; Ground disequation (no variables): distinct normal forms certify s != t in TermModel.
         (if (and (trs:wf-term $sig False $s) (trs:wf-term $sig False $t))
             (case ((trs:norm $rules $fuel $s) (trs:norm $rules $fuel $t))
               ((((NF $ns) (NF $nt))
                 (if (== $ns $nt)
                     (GoalNotSeparated $s $t $ns)
                     (trs:check-neg-eqs $sig $rules $fuel $rest)))
                ($other (GoalFuelOut $s $t))))
             (NonGroundGoal $s $t)))))

; ============================================================================
; 8. Exact cardinality certificates: FiniteCover vs. PumpingRay
; ============================================================================

; --- 8a. Finite closed normal cover ---
(= (trs:tuples $dom $k)
   (if (== $k 0) (())
       (let $sub (trs:tuples $dom (- $k 1))
         (trs:tuples-extend $dom $sub))))

(= (trs:tuples-extend $dom $sub)
   (if (== $dom ()) ()
       (let ($d $rest) (decons-atom $dom)
         (trs:append (trs:prepend-all $d $sub) (trs:tuples-extend $rest $sub)))))

(= (trs:prepend-all $d $sub)
   (if (== $sub ()) ()
       (let ($s $rest) (decons-atom $sub)
         (cons-atom (cons-atom $d $s) (trs:prepend-all $d $rest)))))

(= (trs:check-cover-elements $sig $rules $cover)
   (if (== $cover ()) True
       (let ($t $rest) (decons-atom $cover)
         (if (and (trs:wf-term $sig False $t) (trs:is-normal $rules $t))
             (trs:check-cover-elements $sig $rules $rest)
             False))))

(= (trs:check-cover-consts $rules $fuel $cover $cs)
   (if (== $cs ()) Ok
       (let ($c $rest) (decons-atom $cs)
         (case (trs:norm $rules $fuel (Const $c))
           (((NF $u)
             (if (trs:mem $u $cover)
                 (trs:check-cover-consts $rules $fuel $cover $rest)
                 (MissingConstNF $c $u)))
            ($other (CoverFuelOut (Const $c))))))))

(= (trs:check-cover-tuples $rules $fuel $cover $f $tuples)
   (if (== $tuples ()) (Ok ())
       (let ($args $rest) (decons-atom $tuples)
         (case (trs:norm $rules $fuel (App $f $args))
           (((NF $u)
             (if (trs:mem $u $cover)
                 (case (trs:check-cover-tuples $rules $fuel $cover $f $rest)
                   (((Ok $rows) (Ok (cons-atom ($args $u) $rows)))
                    ($fail $fail)))
                 (MissingAppNF (App $f $args) $u)))
            ($other (CoverFuelOut (App $f $args))))))))

(= (trs:check-cover-funcs $rules $fuel $cover $fs)
   (if (== $fs ()) (Ok ())
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (trs:check-cover-tuples $rules $fuel $cover $f (trs:tuples $cover $ar))
           (((Ok $rows)
             (case (trs:check-cover-funcs $rules $fuel $cover $rest)
               (((Ok $tables) (Ok (cons-atom ($f $rows) $tables)))
                ($fail $fail))))
            ($fail $fail))))))

(= (trs:check-finite-cover (Sig $cs $fs) $rules $fuel $cover)
   (if (and (not (== $cover ()))
            (and (trs:nodup $cover)
                 (trs:check-cover-elements (Sig $cs $fs) $rules $cover)))
       (case (trs:check-cover-consts $rules $fuel $cover $cs)
         ((Ok
           (case (trs:check-cover-funcs $rules $fuel $cover $fs)
             (((Ok $tables) (CertifiedFinite (trs:len $cover) $cover $tables))
              ($fail (InvalidFiniteCover $fail)))))
          ($fail (InvalidFiniteCover $fail))))
       (InvalidFiniteCover BadCoverElements)))

; --- 8b. Single-hole infinite pumping ray (handles both left-linear and non-left-linear) ---

(= (trs:count-holes $t)
   (case $t
     (((Hole) 1)
      ((Const $c) 0)
      ((App $f $args) (trs:count-holes-list $args))
      ($other 999999))))

(= (trs:count-holes-list $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (+ (trs:count-holes $h) (trs:count-holes-list $t)))))

(= (trs:wf-ctx $sig $t)
   (case $t
     (((Hole) True)
      ((Const $c) (trs:sig-has-const $sig $c))
      ((App $f $args)
       (case (trs:sig-arity $sig $f)
         (((Some $ar)
           (if (== (trs:len $args) $ar) (trs:wf-ctx-list $sig $args) False))
          ($other False))))
      ($other False))))

(= (trs:wf-ctx-list $sig $ts)
   (if (== $ts ()) True
       (let ($h $t) (decons-atom $ts)
         (if (trs:wf-ctx $sig $h) (trs:wf-ctx-list $sig $t) False))))

(= (trs:ctx-fill $ctx $t)
   (case $ctx
     (((Hole) $t)
      ((Const $c) (Const $c))
      ((App $f $args) (App $f (trs:ctx-fill-list $args $t)))
      ($other $other))))

(= (trs:ctx-fill-list $xs $t)
   (if (== $xs ()) ()
       (let ($h $rest) (decons-atom $xs)
         (cons-atom (trs:ctx-fill $h $t) (trs:ctx-fill-list $rest $t)))))

(= (trs:ctx-iter $ctx $k $base)
   (if (<= $k 0) $base
       (trs:ctx-fill $ctx (trs:ctx-iter $ctx (- $k 1) $base))))

(= (trs:has-tail $t)
   (case $t
     (((OpaqueTail) True)
      ((App $f $args) (trs:has-tail-list $args))
      ($other False))))

(= (trs:has-tail-list $ts)
   (if (== $ts ()) False
       (let ($h $t) (decons-atom $ts)
         (if (trs:has-tail $h) True (trs:has-tail-list $t)))))

; Max size of any closed (hole-free) sibling subterm in $ctx
(= (trs:max-sibling-size $ctx)
   (case $ctx
     (((Hole) 0)
      ((Const $c) 1)
      ((App $f $args)
       (if (== (trs:count-holes $ctx) 0)
           (trs:size $ctx)
           (trs:max-sibling-size-list $args)))
      ($other 0))))

(= (trs:max-sibling-size-list $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (trs:max (trs:max-sibling-size $h) (trs:max-sibling-size-list $t)))))

; Sound symbolic over-approximation of matching $pat against an abstract spine term $t
; where (OpaqueTail) represents any ground term of size > max-sibling-size($ctx).
; Returns PossibleMatch if any ground instance of (OpaqueTail) could possibly match,
; and Impossible only when no ground instance of (OpaqueTail) can ever match.
(= (trs:sym-compat $a $b)
   (let* (($ta (trs:has-tail $a))
          ($tb (trs:has-tail $b)))
     (if (and (not $ta) (not $tb))
         (== $a $b)
         (if (and $ta $tb)
             ; Two terms both containing OpaqueTail (single hole) can only be equal
             ; if they are literally identical ASTs (same height above OpaqueTail).
             (== $a $b)
             ; One is a closed sibling (size <= maxSib) and the other contains OpaqueTail
             ; (size > maxSib), so they can never be equal.
             False))))

(= (trs:sym-match $pat $t $env)
   (case $pat
     (((Var $x)
       (case (trs:assoc $x $env)
         (((Some $bound)
           (if (trs:sym-compat $bound $t) (Ok $env) Impossible))
          (None (Ok (cons-atom ($x $t) $env))))))
      ($nonvar-pat
       (case $t
         (((OpaqueTail) (Ok $env)) ; conservative: OpaqueTail could match any non-var pattern!
          ((Const $c) (if (== $pat (Const $c)) (Ok $env) Impossible))
          ((App $g $targs)
           (case $pat
             (((App $f $pargs)
               (if (and (== $f $g) (== (trs:len $pargs) (trs:len $targs)))
                   (trs:sym-match-list $pargs $targs $env)
                   Impossible))
              ($other Impossible))))
          ($other Impossible)))))))

(= (trs:sym-match-list $ps $ts $env)
   (if (== $ps ()) (Ok $env)
       (let* ((($ph $pt) (decons-atom $ps))
              (($th $tt) (decons-atom $ts)))
         (case (trs:sym-match $ph $th $env)
           (((Ok $env2) (trs:sym-match-list $pt $tt $env2))
            (Impossible Impossible))))))

(= (trs:any-rule-sym-matches $rules $node)
   (if (== $rules ()) False
       (let ((Rule $l $r) $rest) (decons-atom $rules)
         (case (trs:sym-match $l $node ())
           (((Ok $env) True)
            (Impossible (trs:any-rule-sym-matches $rest $node)))))))

; Collect all spine nodes of the OUTERMOST copy of $ctx inside ($ctx filled with $below)
(= (trs:top-spine-nodes $ctx $below)
   (case $ctx
     (((Hole) ())
      ((App $f $args)
       (cons-atom (trs:ctx-fill $ctx $below)
                  (trs:top-spine-nodes-args $args $below)))
      ($other ()))))

(= (trs:top-spine-nodes-args $args $below)
   (if (== $args ()) ()
       (let ($h $t) (decons-atom $args)
         (if (> (trs:count-holes $h) 0)
             (trs:top-spine-nodes $h $below)
             (trs:top-spine-nodes-args $t $below)))))

; Check all concrete iterates k = 0 . $limit are ground-normal
(= (trs:check-prefix-normal $rules $ctx $base $k $limit)
   (if (> $k $limit) Ok
       (let $term (trs:ctx-iter $ctx $k $base)
         (if (trs:is-normal $rules $term)
             (trs:check-prefix-normal $rules $ctx $base (+ $k 1) $limit)
             (RayReducibleAt $k $term)))))

; Check no rule symbolically matches any spine node in the top copy of $ctx
; sitting above D copies of $ctx over (OpaqueTail)
(= (trs:check-spine-safe $rules $nodes)
   (if (== $nodes ()) Ok
       (let ($n $rest) (decons-atom $nodes)
         (if (trs:any-rule-sym-matches $rules $n)
             (RaySpineNotSafe $n)
             (trs:check-spine-safe $rules $rest)))))

(= (trs:find-k0 $ctx $base $maxsib $k)
   (if (> (trs:size (trs:ctx-iter $ctx $k $base)) $maxsib)
       $k
       (trs:find-k0 $ctx $base $maxsib (+ $k 1))))

(= (trs:check-pumping-ray $sig $rules $ctx $base)
   (if (and (trs:wf-ctx $sig $ctx)
            (and (not (== $ctx (Hole)))
                 (and (== (trs:count-holes $ctx) 1)
                      (trs:wf-term $sig False $base))))
       (let* (($d (trs:max-lhs-depth $rules))
              ($maxsib (trs:max-sibling-size $ctx))
              ($k0 (trs:find-k0 $ctx $base $maxsib 0))
              ($limit (+ $k0 (+ $d 1))))
         (case (trs:check-prefix-normal $rules $ctx $base 0 $limit)
           ((Ok
             (let* (($below (trs:ctx-iter $ctx (+ $d 1) (OpaqueTail)))
                    ($nodes (trs:top-spine-nodes $ctx $below)))
               (case (trs:check-spine-safe $rules $nodes)
                 ((Ok (CertifiedInfiniteQuotient $ctx $base (PrefixChecked $limit) (DepthBound $d)))
                  ($fail (InvalidPumpingRay $fail))))))
            ($fail (InvalidPumpingRay $fail)))))
       (InvalidPumpingRay MalformedContextOrBase)))

(= (trs:check-cardinality $sig $rules $fuel $card-cert)
   (case $card-cert
     (((FiniteCover $S) (trs:check-finite-cover $sig $rules $fuel $S))
      ((PumpingRay $ctx $base) (trs:check-pumping-ray $sig $rules $ctx $base))
      (CardinalityUnknown CardinalityUnknown)
      ($other (InvalidCardinalityCert $other)))))

; ============================================================================
; 9. Top-level TRS model certificate verifier &  query API
; ============================================================================

(= (trs:verify-certificate (Problem $sig $pos-eqs $neg-eqs)
                           (TRSCert $rules $term-cert $card-cert $fuel))
   (if (not (trs:sig-valid $sig))
       (Rejected InvalidSignature)
       (if (not (trs:wf-rules $sig $rules))
           (Rejected MalformedRules)
           (if (not (trs:check-termination $sig $term-cert $rules))
               (Rejected TerminationFailed)
               (case (trs:check-confluence $rules $fuel)
                 ((Ok
                   (case (trs:check-pos-eqs $sig $rules $fuel $pos-eqs)
                     ((Ok
                       (case (trs:check-neg-eqs $sig $rules $fuel $neg-eqs)
                         ((Ok
                           (case (trs:check-cardinality $sig $rules $fuel $card-cert)
                             (((InvalidFiniteCover $w) (Rejected (InvalidFiniteCover $w)))
                              ((InvalidPumpingRay $w) (Rejected (InvalidPumpingRay $w)))
                              ((InvalidCardinalityCert $w) (Rejected (InvalidCardinalityCert $w)))
                              ($card-ok (AcceptedModel $card-ok)))))
                          ($fail (Rejected $fail)))))
                      ($fail (Rejected $fail)))))
                  ($fail (Rejected $fail))))))))

; Live query API inside a certified convergent TRS model
(= (trs:eval $rules $fuel $t) (trs:norm $rules $fuel $t))

(= (trs:query-eq $rules $fuel $s $t)
   (case ((trs:norm $rules $fuel $s) (trs:norm $rules $fuel $t))
     ((((NF $ns) (NF $nt)) (if (== $ns $nt) (Equal $ns) (Distinct $ns $nt)))
      ($other FuelExhausted))))
