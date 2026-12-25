; certificate verifier and query engine for multi-variable,
; multi-symbol affine + Presburger infinite FOL models over N.
;
; Mirrors Mettapedia/Logic/SaturatedModels/AffineFOLModels.lean:
;   - Carrier: N (nonempty, infinite)
;   - Constants c -> nat >= 0
;   - k-ary functions f(x1..xk) -> bias + sum(ci * xi) with bias, ci >= 0
;   - k-ary relations r(x1..xk) -> (bias + sum(ci * xi) <= 0) over Z
;   - Clauses: list of literals (Pos (Rel r args)) | (Neg (Rel r args))
;                              | (Pos (Eq s t))    | (Neg (Eq s t))
;   - Per-clause certificates:
;       (Farkas ((lit-idx sub-idx weight) ...))        [weight >= 0, yields K > 0, coeffs >= 0]
;       (EqEntail pos-lit-idx k ((neg-lit-idx w) ...)) [k != 0, signed sum == k * (s - t)]
;       (ModContra m ((neg-lit-idx w) ...))            [m > 1, m | all coeffs, not (m | const)]

; ============================================================================
; 1. Utilities
; ============================================================================

(= (aff:is-int $x)
   (if (== (get-type $x) Number)
       (== (repr $x) (repr (floor-math $x)))
       False))

(= (aff:len $xs)
   (if (== $xs ()) 0
       (let ($h $t) (decons-atom $xs) (+ 1 (aff:len $t)))))

(= (aff:nth $xs $i)
   (if (== $xs ()) None
       (let ($h $t) (decons-atom $xs)
         (if (== $i 0) (Some $h) (aff:nth $t (- $i 1))))))

(= (aff:mem $x $xs)
   (if (== $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (== $h $x) True (aff:mem $x $t)))))

(= (aff:nodup $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (aff:mem $h $t) False (aff:nodup $t)))))

(= (aff:assoc $k $alist)
   (if (== $alist ()) None
       (let (($ak $av) $rest) (decons-atom $alist)
         (if (== $ak $k) (Some $av) (aff:assoc $k $rest)))))

(= (aff:append $xs $ys)
   (if (== $xs ()) $ys
       (let ($h $t) (decons-atom $xs) (cons-atom $h (aff:append $t $ys)))))

(= (aff:fst ($a $b)) $a)

(= (aff:map $fn $xs)
   (if (== $xs ()) ()
       (let ($h $t) (decons-atom $xs) (cons-atom ($fn $h) (aff:map $fn $t)))))

; ============================================================================
; 2. Model well-formedness & affine form arithmetic
;    Form: (Form const ((v c) ...))
; ============================================================================

(= (aff:all-nat $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (aff:is-int $h) (if (>= $h 0) (aff:all-nat $t) False) False))))

(= (aff:all-int $xs)
   (if (== $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (aff:is-int $h) (aff:all-int $t) False))))

(= (aff:valid-consts $cs $cvals)
   (if (== $cs ()) True
       (let ($c $rest) (decons-atom $cs)
         (case (aff:assoc $c $cvals)
           (((Some $v) (if (aff:is-int $v)
                           (if (>= $v 0) (aff:valid-consts $rest $cvals) False)
                           False))
            (None False))))))

(= (aff:valid-funcs $fs $fdefs)
   (if (== $fs ()) True
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (aff:assoc $f $fdefs)
           (((Some ($bias $coeffs))
             (if (aff:is-int $bias)
                 (if (and (>= $bias 0)
                          (and (== (aff:len $coeffs) $ar)
                               (aff:all-nat $coeffs)))
                     (aff:valid-funcs $rest $fdefs)
                     False)
                 False))
            ($other False))))))

(= (aff:valid-rels $rs $rdefs)
   (if (== $rs ()) True
       (let (($r $ar) $rest) (decons-atom $rs)
         (case (aff:assoc $r $rdefs)
           (((Some ($bias $coeffs))
             (if (aff:is-int $bias)
                 (if (and (== (aff:len $coeffs) $ar)
                          (aff:all-int $coeffs))
                     (aff:valid-rels $rest $rdefs)
                     False)
                 False))
            ($other False))))))

(= (aff:valid-model (FOLSig $cs $fs $rs) (AffModel $cvals $fdefs $rdefs))
   (if (aff:nodup $cs)
       (if (aff:nodup (aff:map aff:fst $fs))
           (if (aff:nodup (aff:map aff:fst $rs))
               (if (aff:valid-consts $cs $cvals)
                   (if (aff:valid-funcs $fs $fdefs)
                       (aff:valid-rels $rs $rdefs)
                       False)
                   False)
               False)
           False)
       False))

; Sparse variable-coefficient vector operations
(= (aff:coeff-of $v $cs)
   (case (aff:assoc $v $cs)
     (((Some $c) $c)
      (None 0))))

(= (aff:add-coeff $v $delta $cs)
   (if (== $delta 0) $cs
       (if (== $cs ()) (($v $delta))
           (let (($k $c) $rest) (decons-atom $cs)
             (if (== $k $v)
                 (let $sum (+ $c $delta)
                   (if (== $sum 0) $rest (cons-atom ($k $sum) $rest)))
                 (cons-atom ($k $c) (aff:add-coeff $v $delta $rest)))))))

(= (aff:add-coeffs $xs $ys)
   (if (== $xs ()) $ys
       (let (($v $c) $rest) (decons-atom $xs)
         (aff:add-coeffs $rest (aff:add-coeff $v $c $ys)))))

(= (aff:scale-coeffs $k $xs)
   (if (or (== $k 0) (== $xs ())) ()
       (let (($v $c) $rest) (decons-atom $xs)
         (cons-atom ($v (* $k $c)) (aff:scale-coeffs $k $rest)))))

(= (aff:form-zero) (Form 0 ()))

(= (aff:form-add (Form $c1 $v1) (Form $c2 $v2))
   (Form (+ $c1 $c2) (aff:add-coeffs $v1 $v2)))

(= (aff:form-scale $k (Form $c $vs))
   (Form (* $k $c) (aff:scale-coeffs $k $vs)))

(= (aff:form-sub $f1 $f2)
   (aff:form-add $f1 (aff:form-scale -1 $f2)))

(= (aff:form-eq (Form $c1 $v1) (Form $c2 $v2))
   (if (== $c1 $c2)
       (let (Form $dc $dv) (aff:form-sub (Form $c1 $v1) (Form $c2 $v2))
         (and (== $dc 0) (== $dv ())))
       False))

; ============================================================================
; 3. Exact affine compilation of terms, atoms, and negated literal constraints
; ============================================================================

(= (aff:compile-term (AffModel $cvals $fdefs $rdefs) $t)
   (case $t
     (((Var $x) (Ok (Form 0 (($x 1)))))
      ((Const $c)
       (case (aff:assoc $c $cvals)
         (((Some $v) (Ok (Form $v ())))
          (None (Err (UnknownConst $c))))))
      ((App $f $args)
       (case (aff:assoc $f $fdefs)
         (((Some ($bias $coeffs))
           (if (== (aff:len $args) (aff:len $coeffs))
               (aff:compile-linear (AffModel $cvals $fdefs $rdefs) (Form $bias ()) $coeffs $args)
               (Err (ArityMismatch $f))))
          (None (Err (UnknownFunc $f))))))
      ($other (Err (BadTerm $t))))))

(= (aff:compile-linear $model $acc $coeffs $args)
   (if (== $args ()) (Ok $acc)
       (let* ((($c $ct) (decons-atom $coeffs))
              (($a $at) (decons-atom $args)))
         (case (aff:compile-term $model $a)
           (((Ok $fa)
             (aff:compile-linear $model (aff:form-add $acc (aff:form-scale $c $fa)) $ct $at))
            ($err $err))))))

(= (aff:compile-atom (AffModel $cvals $fdefs $rdefs) (Rel $r $args))
   (case (aff:assoc $r $rdefs)
     (((Some ($bias $coeffs))
       (if (== (aff:len $args) (aff:len $coeffs))
           (aff:compile-linear (AffModel $cvals $fdefs $rdefs) (Form $bias ()) $coeffs $args)
           (Err (RelArityMismatch $r))))
      (None (Err (UnknownRel $r))))))

; Negated constraints (F <= 0) for falsifying a literal:
;   Pos (Rel r args):  F > 0  ==> 1 - F <= 0  (sub-idx 0)
;   Neg (Rel r args):  F <= 0               (sub-idx 0)
;   Neg (Eq s t):      s = t  ==> s - t <= 0 (sub-idx 0), t - s <= 0 (sub-idx 1)
;   Pos (Eq s t):      no linear inequality constraint
(= (aff:neg-constraint $model $lit $sub)
   (case $lit
     (((Pos (Rel $r $args))
       (if (== $sub 0)
           (case (aff:compile-atom $model (Rel $r $args))
             (((Ok (Form $c $vs)) (Ok (Form (- 1 $c) (aff:scale-coeffs -1 $vs))))
              ($err $err)))
           (Err BadSubIdx)))
      ((Neg (Rel $r $args))
       (if (== $sub 0) (aff:compile-atom $model (Rel $r $args)) (Err BadSubIdx)))
      ((Neg (Eq $s $t))
       (case ((aff:compile-term $model $s) (aff:compile-term $model $t))
         ((((Ok $fs) (Ok $ft))
           (if (== $sub 0) (Ok (aff:form-sub $fs $ft))
               (if (== $sub 1) (Ok (aff:form-sub $ft $fs)) (Err BadSubIdx))))
          ($other (Err BadEqTerm)))))
      ($other (Err NoIneqConstraintForLit)))))

; ============================================================================
; 4. Three clause certificate checkers
; ============================================================================

; --- 4a. Farkas inequality contradiction ---
(= (aff:combine-farkas $model $clause $items $acc)
   (if (== $items ()) (Ok $acc)
       (let (($lidx $sub $w) $rest) (decons-atom $items)
         (if (if (aff:is-int $w) (>= $w 0) False)
             (case (aff:nth $clause $lidx)
               (((Some $lit)
                 (case (aff:neg-constraint $model $lit $sub)
                   (((Ok $f) (aff:combine-farkas $model $clause $rest
                               (aff:form-add $acc (aff:form-scale $w $f))))
                    ($err $err))))
                (None (Err (BadLitIdx $lidx)))))
             (Err (NegativeWeight $w))))))

(= (aff:all-coeffs-nonneg $vs)
   (if (== $vs ()) True
       (let (($v $c) $rest) (decons-atom $vs)
         (if (>= $c 0) (aff:all-coeffs-nonneg $rest) False))))

(= (aff:check-farkas $model $clause $items)
   (case (aff:combine-farkas $model $clause $items (aff:form-zero))
     (((Ok (Form $k $vs))
       (if (and (> $k 0) (aff:all-coeffs-nonneg $vs))
           Ok
           (Rejected (FarkasNotContradictory $k $vs))))
      ($err (Rejected $err)))))

; --- 4b. Signed equality combination helper (for EqEntail and ModContra) ---
(= (aff:combine-eq-signed $model $clause $items $acc)
   (if (== $items ()) (Ok $acc)
       (let (($lidx $w) $rest) (decons-atom $items)
         (if (aff:is-int $w)
             (case (aff:nth $clause $lidx)
               (((Some (Neg (Eq $s $t)))
                 (case ((aff:compile-term $model $s) (aff:compile-term $model $t))
                   ((((Ok $fs) (Ok $ft))
                     (aff:combine-eq-signed $model $clause $rest
                       (aff:form-add $acc (aff:form-scale $w (aff:form-sub $fs $ft)))))
                    ($other (Err BadEqTerm)))))
                ($other (Err (NotNegEqLit $lidx)))))
             (Err (BadSignedWeight $w))))))

(= (aff:check-eq-entail $model $clause $pos-idx $k $items)
   (if (if (aff:is-int $k) (not (== $k 0)) False)
       (case (aff:nth $clause $pos-idx)
         (((Some (Pos (Eq $s $t)))
           (case ((aff:compile-term $model $s) (aff:compile-term $model $t))
             ((((Ok $fs) (Ok $ft))
               (case (aff:combine-eq-signed $model $clause $items (aff:form-zero))
                 (((Ok $comb)
                   (if (aff:form-eq $comb (aff:form-scale $k (aff:form-sub $fs $ft)))
                       Ok
                       (Rejected (EqEntailMismatch $comb $k))))
                  ($err (Rejected $err)))))
              ($other (Rejected BadPosEqTerm)))))
          ($other (Rejected (NotPosEqLit $pos-idx)))))
       (Rejected (ZeroOrBadFactor $k))))

; --- 4c. Modular congruence contradiction ---
(= (aff:all-coeffs-div $m $vs)
   (if (== $vs ()) True
       (let (($v $c) $rest) (decons-atom $vs)
         (if (== (% $c $m) 0) (aff:all-coeffs-div $m $rest) False))))

(= (aff:check-mod-contra $model $clause $m $items)
   (if (if (aff:is-int $m) (> $m 1) False)
       (case (aff:combine-eq-signed $model $clause $items (aff:form-zero))
         (((Ok (Form $c $vs))
           (if (and (not (== (% $c $m) 0)) (aff:all-coeffs-div $m $vs))
               Ok
               (Rejected (ModContraFailed $m $c $vs))))
          ($err (Rejected $err))))
       (Rejected (BadModulus $m))))

(= (aff:check-clause $model $clause $cert)
   (case $cert
     (((Farkas $items) (aff:check-farkas $model $clause $items))
      ((EqEntail $pos-idx $k $items) (aff:check-eq-entail $model $clause $pos-idx $k $items))
      ((ModContra $m $items) (aff:check-mod-contra $model $clause $m $items))
      ($other (Rejected (UnknownClauseCert $other))))))

(= (aff:check-clauses $model $clauses $certs $idx)
   (if (== $clauses ())
       (if (== $certs ()) Ok (Rejected ExtraCertificates))
       (if (== $certs ())
           (Rejected (MissingCertificateAt $idx))
           (let* ((($c $crest) (decons-atom $clauses))
                  (($cert $cert-rest) (decons-atom $certs)))
             (case (aff:check-clause $model $c $cert)
               ((Ok (aff:check-clauses $model $crest $cert-rest (+ $idx 1)))
                ($fail (Rejected (ClauseFailed $idx $fail)))))))))

(= (aff:verify-certificate (FOLProblem $sig $clauses) (AffCert $model $certs))
   (if (not (aff:valid-model $sig $model))
       (Rejected InvalidAffineModel)
       (case (aff:check-clauses $model $clauses $certs 0)
         ((Ok (AcceptedInfiniteAffineModel Nat $model))
          ($fail $fail)))))

; ============================================================================
; 5. Live query evaluator inside the certified infinite affine model
; ============================================================================

(= (aff:eval-form (Form $c $vs) $env)
   (+ $c (aff:eval-form-vars $vs $env)))

(= (aff:eval-form-vars $vs $env)
   (if (== $vs ()) 0
       (let (($v $k) $rest) (decons-atom $vs)
         (let $val (case (aff:assoc $v $env) (((Some $n) $n) (None 0)))
           (+ (* $k $val) (aff:eval-form-vars $rest $env))))))

(= (aff:eval-term $model $env $t)
   (case (aff:compile-term $model $t)
     (((Ok $f) (Value (aff:eval-form $f $env)))
      ($err $err))))

(= (aff:eval-atom $model $env $a)
   (case (aff:compile-atom $model $a)
     (((Ok $f) (<= (aff:eval-form $f $env) 0))
      ($err $err))))
