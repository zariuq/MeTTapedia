; general history-free Ordered Completion & Ground Joinability (GJ)
; certificate verifier and query engine for both KBO and LPO.
;
; Mirrors Mettapedia/Logic/SaturatedModels/TermOrders.lean and
;         Mettapedia/Logic/SaturatedModels/OrderedCompletionCert.lean:
;   - Zero hardcoded algebraic schemas (no CommSchema / ACSchema).
;   - Zero bounded ground sampling.
;   - Zero producer trust: independently checks signature extension, KBO/LPO
;     admissibility, enumerates all required extended critical pairs across all
;     active orientations & non-variable positions (including extra-variable root
;     self-overlaps), replays GJ proof trees with KBOClosure / LPOClosure and
;     complete 3-way trichotomy splits, verifies every open original input axiom
;     via GJ, and verifies every original ground disequality via exact minimal-
;     constant ground ordered normalization.
;
; Certificate format:
;   (OrderedCompletionCert
;     ext-sig               ; (Sig ext-cs ext-fs) extending orig-sig
;     ord-spec              ; (KBOSpec w0 ((sym w) ...) prec) | (LPOSpec prec)
;     eqs                   ; ((Eq l1 r1) ...)
;     cp-proofs             ; (((i1 d1 path i2 d2) gj-proof) ...)
;     axiom-proofs          ; (gj-proof-for-orig-pos-0 ...)
;     fuel)                 ; nonneg int fuel for direct & ground normalization
;
; Requires trs_model.metta loaded in the same session.

; ============================================================================
; 1. Basic helpers & signature extension check
; ============================================================================

(= (occ:is-nat $x)
   (if (trs:is-int $x) (>= $x 0) False))

(= (occ:nth $xs $i)
   (if (not (occ:is-nat $i)) None
       (if (== $xs ()) None
           (let ($h $t) (decons-atom $xs)
             (if (== $i 0) (Some $h) (occ:nth $t (- $i 1)))))))

(= (occ:valid-path $p)
   (if (== $p ()) True
       (let ($h $t) (decons-atom $p)
         (if (occ:is-nat $h) (occ:valid-path $t) False))))

(= (occ:subterm-at $t $path)
   (if (== $path ()) (Some $t)
       (let ($i $rest) (decons-atom $path)
         (case $t
           (((App $f $args)
             (case (occ:nth $args $i)
               (((Some $child) (occ:subterm-at $child $rest))
                (None None))))
            ($other None))))))

(= (occ:all-f-in $orig-fs $ext-fs)
   (if (== $orig-fs ()) True
       (let (($f $ar) $rest) (decons-atom $orig-fs)
         (case (trs:assoc $f $ext-fs)
           (((Some $ear) (if (== $ar $ear) (occ:all-f-in $rest $ext-fs) False))
            (None False))))))

; Check ext-sig is valid and extends orig-sig preserving all arities
(= (occ:sig-extends (Sig $ocs $ofs) (Sig $ecs $efs))
   (if (trs:sig-valid (Sig $ecs $efs))
       (if (trs:subset $ocs $ecs)
           (occ:all-f-in $ofs $efs)
           False)
       False))

(= (occ:wf-eqs $sig $eqs)
   (if (== $eqs ()) True
       (let ($e $rest) (decons-atom $eqs)
         (case $e
           (((Eq $l $r)
             (if (trs:wf-term $sig True $l)
                 (if (trs:wf-term $sig True $r)
                     (occ:wf-eqs $sig $rest)
                     False)
                 False))
            ($other False))))))

(= (occ:wf-negs $sig $negs)
   (if (== $negs ()) True
       (let ($e $rest) (decons-atom $negs)
         (case $e
           (((Neq $l $r)
             (if (trs:wf-term $sig False $l)
                 (if (trs:wf-term $sig False $r)
                     (occ:wf-negs $sig $rest)
                     False)
                 False))
            ($other False))))))

(= (occ:wf-env $sig $env)
   (if (== $env ()) True
       (let ($pair $rest) (decons-atom $env)
         (case $pair
           ((($x $t) (if (trs:wf-term $sig True $t) (occ:wf-env $sig $rest) False))
            ($other False))))))

; ============================================================================
; 2. KBO & LPO Admissibility and Open Term Comparison
;    Precedence list convention: earlier in $prec = strictly higher precedence.
; ============================================================================

(= (occ:all-syms (Sig $cs $fs))
   (trs:append $cs (trs:map trs:fst $fs)))

(= (occ:valid-prec $sig $prec)
   (if (trs:nodup $prec)
       (trs:subset (occ:all-syms $sig) $prec)
       False))

(= (occ:kbo-check-consts $w0 $sw $cs)
   (if (== $cs ()) True
       (let ($c $rest) (decons-atom $cs)
         (case (trs:assoc $c $sw)
           (((Some $w)
             (if (trs:is-int $w)
                 (if (>= $w $w0) (occ:kbo-check-consts $w0 $sw $rest) False)
                 False))
            (None False))))))

(= (occ:kbo-check-funcs $sw $prec $fs)
   (if (== $fs ()) True
       (let (($f $ar) $rest) (decons-atom $fs)
         (case (trs:assoc $f $sw)
           (((Some $w)
             (if (trs:is-int $w)
                 (if (>= $w 0)
                     (if (and (== $ar 1) (== $w 0))
                         ; Admissibility: unary weight-0 symbol must be strictly maximal (rank 0).
                         (if (== (trs:prec-rank $f $prec 0) 0)
                             (occ:kbo-check-funcs $sw $prec $rest)
                             False)
                         (occ:kbo-check-funcs $sw $prec $rest))
                     False)
                 False))
            (None False))))))

(= (occ:valid-order $sig $ord)
   (case $ord
     (((KBOSpec $w0 $sw $prec)
       (if (trs:is-int $w0)
           (if (> $w0 0)
               (if (occ:valid-prec $sig $prec)
                   (let (Sig $cs $fs) $sig
                     (if (occ:kbo-check-consts $w0 $sw $cs)
                         (occ:kbo-check-funcs $sw $prec $fs)
                         False))
                   False)
               False)
           False))
      ((LPOSpec $prec) (occ:valid-prec $sig $prec))
      ($other False))))

; KBO weight & variable counts
(= (occ:sym-weight $sw $sym)
   (case (trs:assoc $sym $sw) (((Some $w) $w) (None 0))))

(= (occ:kbo-weight $w0 $sw $t)
   (case $t
     (((Var $x) $w0)
      ((Const $c) (occ:sym-weight $sw $c))
      ((App $f $args) (+ (occ:sym-weight $sw $f) (occ:kbo-weight-list $w0 $sw $args)))
      ($other 0))))

(= (occ:kbo-weight-list $w0 $sw $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (+ (occ:kbo-weight $w0 $sw $h) (occ:kbo-weight-list $w0 $sw $t)))))

(= (occ:var-count $x $t)
   (case $t
     (((Var $y) (if (== $x $y) 1 0))
      ((Const $c) 0)
      ((App $f $args) (occ:var-count-list $x $args))
      ($other 0))))

(= (occ:var-count-list $x $ts)
   (if (== $ts ()) 0
       (let ($h $t) (decons-atom $ts)
         (+ (occ:var-count $x $h) (occ:var-count-list $x $t)))))

(= (occ:vars-dom-check $s $t $vs)
   (if (== $vs ()) True
       (let ($v $rest) (decons-atom $vs)
         (if (>= (occ:var-count $v $s) (occ:var-count $v $t))
             (occ:vars-dom-check $s $t $rest)
             False))))

(= (occ:vars-dom $s $t)
   (occ:vars-dom-check $s $t (trs:append (trs:vars $s) (trs:vars $t))))

(= (occ:vars-eq-check $s $t $vs)
   (if (== $vs ()) True
       (let ($v $rest) (decons-atom $vs)
         (if (== (occ:var-count $v $s) (occ:var-count $v $t))
             (occ:vars-eq-check $s $t $rest)
             False))))

(= (occ:vars-eq $s $t)
   (occ:vars-eq-check $s $t (trs:append (trs:vars $s) (trs:vars $t))))

(= (occ:kbo-lex $w0 $sw $prec $ss $ts)
   (if (== $ss ()) False
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts)))
         (if (== $sh $th)
             (occ:kbo-lex $w0 $sw $prec $st $tt)
             (occ:kbo-gt $w0 $sw $prec $sh $th)))))

; Direct open KBO (mirrors kboGt in TermOrders.lean)
(= (occ:kbo-gt $w0 $sw $prec $s $t)
   (case $s
     (((Var $x) False)
      ($nonvar-s
       (if (not (occ:vars-dom $s $t)) False
           (let* (($ws (occ:kbo-weight $w0 $sw $s))
                  ($wt (occ:kbo-weight $w0 $sw $t)))
             (if (> $ws $wt) True
                 (if (< $ws $wt) False
                     ; Equal weights
                     (case $t
                       (((Var $y)
                         (case $s
                           (((App $f $sargs)
                             (if (and (== (trs:len $sargs) 1) (== (occ:sym-weight $sw $f) 0))
                                 (trs:occurs $y $s)
                                 False))
                            ($other False))))
                        ($nonvar-t
                         (case ((trs:term-head-args $s) (trs:term-head-args $t))
                           ((((Sym $f $sargs) (Sym $g $targs))
                             (if (trs:prec-gt $prec $f $g) True
                                 (if (and (== $f $g) (== (trs:len $sargs) (trs:len $targs)))
                                     (occ:kbo-lex $w0 $sw $prec $sargs $targs)
                                     False)))
                            ($other False))))))))))))))

; Direct open comparison for either KBO or LPO
(= (occ:direct-gt $ord $s $t)
   (case $ord
     (((KBOSpec $w0 $sw $prec) (occ:kbo-gt $w0 $sw $prec $s $t))
      ((LPOSpec $prec) (trs:lpo-gt $prec $s $t))
      ($other False))))

; ============================================================================
; 3. Exact Minimal Ground Constant & Ground-Ordered Normalization
;    (Exact even for extra-variable equations like m(X0,X0) = m(X1,X1))
; ============================================================================

(= (occ:const-lt $ord $c1 $c2)
   (occ:direct-gt $ord (Const $c2) (Const $c1)))

(= (occ:min-const-loop $ord $best $cs)
   (if (== $cs ()) $best
       (let ($c $rest) (decons-atom $cs)
         (if (occ:const-lt $ord $c $best)
             (occ:min-const-loop $ord $c $rest)
             (occ:min-const-loop $ord $best $rest)))))

(= (occ:min-const (Sig $cs $fs) $ord)
   (let ($c0 $rest) (decons-atom $cs)
     (occ:min-const-loop $ord $c0 $rest)))

(= (occ:bind-extra-vars $cmin $vs $env)
   (if (== $vs ()) $env
       (let ($v $rest) (decons-atom $vs)
         (case (trs:assoc $v $env)
           (((Some $val) (occ:bind-extra-vars $cmin $rest $env))
            (None (occ:bind-extra-vars $cmin $rest (cons-atom ($v (Const $cmin)) $env))))))))

(= (occ:gstep-one $ord $cmin $l $r $t)
   (case (trs:match $l $t ())
     (((Ok $env)
       (let* (($env2 (occ:bind-extra-vars $cmin (trs:vars $r) $env))
              ($rhs (trs:subst $env2 $r)))
         (if (occ:direct-gt $ord $t $rhs) (Stepped $rhs) NoStep)))
      (Fail NoStep))))

(= (occ:gstep-root $ord $cmin $eqs $t)
   (if (== $eqs ()) NoStep
       (let ((Eq $l $r) $rest) (decons-atom $eqs)
         (case (occ:gstep-one $ord $cmin $l $r $t)
           (((Stepped $u) (Stepped $u))
            (NoStep
             (case (occ:gstep-one $ord $cmin $r $l $t)
               (((Stepped $u) (Stepped $u))
                (NoStep (occ:gstep-root $ord $cmin $rest $t))))))))))

(= (occ:gstep-args $ord $cmin $eqs $args)
   (if (== $args ()) NoStep
       (let ($h $t) (decons-atom $args)
         (case (occ:gstep $ord $cmin $eqs $h)
           (((Stepped $h2) (Stepped (cons-atom $h2 $t)))
            (NoStep
             (case (occ:gstep-args $ord $cmin $eqs $t)
               (((Stepped $t2) (Stepped (cons-atom $h $t2)))
                (NoStep NoStep)))))))))

(= (occ:gstep $ord $cmin $eqs $t)
   (case (occ:gstep-root $ord $cmin $eqs $t)
     (((Stepped $u) (Stepped $u))
      (NoStep
       (case $t
         (((App $f $args)
           (case (occ:gstep-args $ord $cmin $eqs $args)
             (((Stepped $args2) (Stepped (App $f $args2)))
              (NoStep NoStep))))
          ($other NoStep)))))))

(= (occ:gnorm $ord $cmin $eqs $fuel $t)
   (if (<= $fuel 0)
       (case (occ:gstep $ord $cmin $eqs $t)
         ((NoStep (NF $t))
          ((Stepped $u) (FuelExhausted $t))))
       (case (occ:gstep $ord $cmin $eqs $t)
         ((NoStep (NF $t))
          ((Stepped $u) (occ:gnorm $ord $cmin $eqs (- $fuel 1) $u))))))

; Strictly oriented rule extraction (sound for open terms by gt_subst)
(= (occ:oriented-rules $ord $eqs)
   (if (== $eqs ()) ()
       (let ((Eq $l $r) $rest) (decons-atom $eqs)
         (if (occ:direct-gt $ord $l $r)
             (cons-atom (Rule $l $r) (occ:oriented-rules $ord $rest))
             (if (occ:direct-gt $ord $r $l)
                 (cons-atom (Rule $r $l) (occ:oriented-rules $ord $rest))
                 (occ:oriented-rules $ord $rest))))))

; ============================================================================
; 4. EqClosure & KBOClosure / LPOClosure Proof Checkers
;    Mirrors EqClosure, KBOClosure, LPOClosure in TermOrders.lean.
; ============================================================================

(= (occ:pair-mem-sym $s $t $pairs)
   (if (== $pairs ()) False
       (let (($a $b) $rest) (decons-atom $pairs)
         (if (or (and (== $a $s) (== $b $t)) (and (== $a $t) (== $b $s)))
             True
             (occ:pair-mem-sym $s $t $rest)))))

(= (occ:pair-mem $s $t $pairs)
   (if (== $pairs ()) False
       (let (($a $b) $rest) (decons-atom $pairs)
         (if (and (== $a $s) (== $b $t)) True (occ:pair-mem $s $t $rest)))))

(= (occ:check-eqc $sig $eqC $s $t $p)
   (case $p
     (((EqRefl) (== $s $t))
      ((EqBase) (occ:pair-mem-sym $s $t $eqC))
      ((EqTrans $u $p1 $p2)
       (if (trs:wf-term $sig True $u)
           (if (occ:check-eqc $sig $eqC $s $u $p1)
               (occ:check-eqc $sig $eqC $u $t $p2)
               False)
           False))
      ((EqApp $ps)
       (case ($s $t)
         ((((App $f $ss) (App $g $ts))
           (if (and (== $f $g) (and (== (trs:len $ss) (trs:len $ts)) (== (trs:len $ss) (trs:len $ps))))
               (occ:check-eqc-list $sig $eqC $ss $ts $ps)
               False))
          ($other False))))
      ($other False))))

(= (occ:check-eqc-list $sig $eqC $ss $ts $ps)
   (if (== $ss ()) True
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts))
              (($ph $pt) (decons-atom $ps)))
         (if (occ:check-eqc $sig $eqC $sh $th $ph)
             (occ:check-eqc-list $sig $eqC $st $tt $pt)
             False))))

(= (occ:check-ctx-args $sig $ord $eqC $gtC $ss $ts $pos $idx $p-pos $eqps)
   (if (== $ss ()) (== $eqps ())
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts)))
         (if (== $idx $pos)
             (if (occ:check-ord $sig $ord $eqC $gtC $sh $th $p-pos)
                 (occ:check-ctx-args $sig $ord $eqC $gtC $st $tt $pos (+ $idx 1) $p-pos $eqps)
                 False)
             (if (== $eqps ()) False
                 (let ($ep $erest) (decons-atom $eqps)
                   (if (occ:check-eqc $sig $eqC $sh $th $ep)
                       (occ:check-ctx-args $sig $ord $eqC $gtC $st $tt $pos (+ $idx 1) $p-pos $erest)
                       False)))))))

(= (occ:check-lex-prefix $sig $ord $eqC $gtC $ss $ts $pos $idx $eqps $p-pos)
   (if (== $ss ()) False
       (let* ((($sh $st) (decons-atom $ss))
              (($th $tt) (decons-atom $ts)))
         (if (== $idx $pos)
             (if (== $eqps ())
                 (occ:check-ord $sig $ord $eqC $gtC $sh $th $p-pos)
                 False)
             (if (== $eqps ()) False
                 (let ($ep $erest) (decons-atom $eqps)
                   (if (occ:check-eqc $sig $eqC $sh $th $ep)
                       (occ:check-lex-prefix $sig $ord $eqC $gtC $st $tt $pos (+ $idx 1) $erest $p-pos)
                       False)))))))

(= (occ:check-ord-all $sig $ord $eqC $gtC $s $ts $ps)
   (if (== $ts ()) (== $ps ())
       (if (== $ps ()) False
           (let* ((($th $tt) (decons-atom $ts))
                  (($ph $pt) (decons-atom $ps)))
             (if (occ:check-ord $sig $ord $eqC $gtC $s $th $ph)
                 (occ:check-ord-all $sig $ord $eqC $gtC $s $tt $pt)
                 False)))))

(= (occ:check-ord $sig $ord $eqC $gtC $s $t $p)
   (case $p
     (((OrdBase) (occ:pair-mem $s $t $gtC))
      ((OrdDirect) (occ:direct-gt $ord $s $t))
      ((OrdTrans $u $p1 $p2)
       (if (trs:wf-term $sig True $u)
           (if (occ:check-ord $sig $ord $eqC $gtC $s $u $p1)
               (occ:check-ord $sig $ord $eqC $gtC $u $t $p2)
               False)
           False))
      ((OrdEqL $s2 $eqp $p1)
       (if (trs:wf-term $sig True $s2)
           (if (occ:check-eqc $sig $eqC $s $s2 $eqp)
               (occ:check-ord $sig $ord $eqC $gtC $s2 $t $p1)
               False)
           False))
      ((OrdEqR $t2 $eqp $p1)
       (if (trs:wf-term $sig True $t2)
           (if (occ:check-eqc $sig $eqC $t $t2 $eqp)
               (occ:check-ord $sig $ord $eqC $gtC $s $t2 $p1)
               False)
           False))
      ((OrdCtx $pos $p-pos $eqps)
       (if (not (occ:is-nat $pos)) False
           (case ($s $t)
             ((((App $f $ss) (App $g $ts))
               (if (and (== $f $g) (and (== (trs:len $ss) (trs:len $ts)) (< $pos (trs:len $ss))))
                   (occ:check-ctx-args $sig $ord $eqC $gtC $ss $ts $pos 0 $p-pos $eqps)
                   False))
              ($other False)))))
      ((OrdSubEq $pos $eqp)
       (case $s
         (((App $f $ss)
           (case (occ:nth $ss $pos)
             (((Some $si) (occ:check-eqc $sig $eqC $si $t $eqp))
              (None False))))
          ($other False))))
      ((OrdSubGt $pos $p1)
       (case $s
         (((App $f $ss)
           (case (occ:nth $ss $pos)
             (((Some $si) (occ:check-ord $sig $ord $eqC $gtC $si $t $p1))
              (None False))))
          ($other False))))
      ((OrdKBOHead)
       (case $ord
         (((KBOSpec $w0 $sw $prec)
           (case ((trs:term-head-args $s) (trs:term-head-args $t))
             ((((Sym $f $ss) (Sym $g $ts))
               (if (== (occ:kbo-weight $w0 $sw $s) (occ:kbo-weight $w0 $sw $t))
                   (if (occ:vars-eq $s $t)
                       (trs:prec-gt $prec $f $g)
                       False)
                   False))
              ($other False))))
          ($other False))))
      ((OrdKBOLex $pos $eqps $p-pos)
       (if (not (occ:is-nat $pos)) False
           (case $ord
             (((KBOSpec $w0 $sw $prec)
               (case ($s $t)
                 ((((App $f $ss) (App $g $ts))
                   (if (and (== $f $g) (and (== (trs:len $ss) (trs:len $ts)) (< $pos (trs:len $ss))))
                       (if (== (occ:kbo-weight $w0 $sw $s) (occ:kbo-weight $w0 $sw $t))
                           (if (occ:vars-eq $s $t)
                               (occ:check-lex-prefix $sig $ord $eqC $gtC $ss $ts $pos 0 $eqps $p-pos)
                               False)
                           False)
                       False))
                  ($other False))))
              ($other False)))))
      ((OrdLPOPrec $ps)
       (case $ord
         (((LPOSpec $prec)
           (case ((trs:term-head-args $s) (trs:term-head-args $t))
             ((((Sym $f $ss) (Sym $g $ts))
               (if (trs:prec-gt $prec $f $g)
                   (occ:check-ord-all $sig $ord $eqC $gtC $s $ts $ps)
                   False))
              ($other False))))
          ($other False))))
      ((OrdLPOLex $pos $eqps $p-pos $ps-all)
       (if (not (occ:is-nat $pos)) False
           (case $ord
             (((LPOSpec $prec)
               (case ($s $t)
                 ((((App $f $ss) (App $g $ts))
                   (if (and (== $f $g) (and (== (trs:len $ss) (trs:len $ts)) (< $pos (trs:len $ss))))
                       (if (occ:check-lex-prefix $sig $ord $eqC $gtC $ss $ts $pos 0 $eqps $p-pos)
                           (occ:check-ord-all $sig $ord $eqC $gtC $s $ts $ps-all)
                           False)
                       False))
                  ($other False))))
              ($other False)))))
      ($other False))))

; ============================================================================
; 5. GJ Proof Verifier (mirrors GJ inductive type in Lean 4)
; ============================================================================

(= (occ:subst-pairs-env $env $pairs)
   (if (== $pairs ()) ()
       (let (($a $b) $rest) (decons-atom $pairs)
         (cons-atom ((trs:subst $env $a) (trs:subst $env $b))
                    (occ:subst-pairs-env $env $rest)))))

(= (occ:get-dir-eq $eqs $idx $dir)
   (case (occ:nth $eqs $idx)
     (((Some (Eq $l $r))
       (case $dir ((Fwd (Some ($l $r))) (Bwd (Some ($r $l))) ($bad None))))
      ($other None))))

(= (occ:check-gj-list $sig $ord $eqs $orules $eqC $gtC $ss $ts $ps)
   (if (== $ss ()) (== $ps ())
       (if (== $ps ()) False
           (let* ((($sh $st) (decons-atom $ss))
                  (($th $tt) (decons-atom $ts))
                  (($ph $pt) (decons-atom $ps)))
             (if (occ:check-gj $sig $ord $eqs $orules $eqC $gtC $sh $th $ph)
                 (occ:check-gj-list $sig $ord $eqs $orules $eqC $gtC $st $tt $pt)
                 False)))))

(= (occ:check-gj $sig $ord $eqs $orules $eqC $gtC $s $t $p)
   (case $p
     (((GJRefl) (== $s $t))
      ((GJEqC $eqp) (occ:check-eqc $sig $eqC $s $t $eqp))
      ((GJInfeasible $u $ordp)
       (if (trs:wf-term $sig True $u)
           (occ:check-ord $sig $ord $eqC $gtC $u $u $ordp)
           False))
      ((GJDirectJoin $fuel)
       (if (not (occ:is-nat $fuel)) False
           (case ((trs:norm $orules $fuel $s) (trs:norm $orules $fuel $t))
             ((((NF $ns) (NF $nt)) (== $ns $nt))
              ($other False)))))
      ((GJNormThen $fuel $rest)
       (if (not (occ:is-nat $fuel)) False
           (case ((trs:norm $orules $fuel $s) (trs:norm $orules $fuel $t))
             ((((NF $ns) (NF $nt)) (occ:check-gj $sig $ord $eqs $orules $eqC $gtC $ns $nt $rest))
              ($other False)))))
      ((GJStepL $idx $dir $path $env $ordp $rest)
       (if (not (occ:valid-path $path)) False
           (if (not (occ:wf-env $sig $env)) False
               (case (occ:get-dir-eq $eqs $idx $dir)
                 (((Some ($l $r))
                   (let* (($sl (trs:subst $env $l))
                          ($sr (trs:subst $env $r)))
                     (case (occ:subterm-at $s $path)
                       (((Some $sub)
                         (if (== $sub $sl)
                             (if (occ:check-ord $sig $ord $eqC $gtC $sl $sr $ordp)
                                 (occ:check-gj $sig $ord $eqs $orules $eqC $gtC
                                               (trs:replace-at $s $path $sr) $t $rest)
                                 False)
                             False))
                        (None False)))))
                  (None False))))))
      ((GJStepR $idx $dir $path $env $ordp $rest)
       (if (not (occ:valid-path $path)) False
           (if (not (occ:wf-env $sig $env)) False
               (case (occ:get-dir-eq $eqs $idx $dir)
                 (((Some ($l $r))
                   (let* (($sl (trs:subst $env $l))
                          ($sr (trs:subst $env $r)))
                     (case (occ:subterm-at $t $path)
                       (((Some $sub)
                         (if (== $sub $sl)
                             (if (occ:check-ord $sig $ord $eqC $gtC $sl $sr $ordp)
                                 (occ:check-gj $sig $ord $eqs $orules $eqC $gtC
                                               $s (trs:replace-at $t $path $sr) $rest)
                                 False)
                             False))
                        (None False)))))
                  (None False))))))
      ((GJSymm $p1) (occ:check-gj $sig $ord $eqs $orules $eqC $gtC $t $s $p1))
      ((GJCong $ps)
       (case ($s $t)
         ((((App $f $ss) (App $g $ts))
           (if (and (== $f $g) (== (trs:len $ss) (trs:len $ts)))
               (occ:check-gj-list $sig $ord $eqs $orules $eqC $gtC $ss $ts $ps)
               False))
          ($other False))))
      ((GJSplit $u $v $p-gt $p-eq $p-lt)
       (if (not (trs:wf-term $sig True $u)) False
           (if (not (trs:wf-term $sig True $v)) False
               (if (occ:check-gj $sig $ord $eqs $orules $eqC (cons-atom ($u $v) $gtC) $s $t $p-gt)
                   (if (occ:check-gj $sig $ord $eqs $orules (cons-atom ($u $v) $eqC) $gtC $s $t $p-eq)
                       (occ:check-gj $sig $ord $eqs $orules $eqC (cons-atom ($v $u) $gtC) $s $t $p-lt)
                       False)
                   False))))
      ((GJVarElim $x $v $eqp $rest)
       (if (not (trs:wf-term $sig True $v)) False
           (if (occ:check-eqc $sig $eqC (Var $x) $v $eqp)
               (let $env (($x $v))
                 (occ:check-gj $sig $ord $eqs $orules
                               (occ:subst-pairs-env $env $eqC)
                               (occ:subst-pairs-env $env $gtC)
                               (trs:subst $env $s)
                               (trs:subst $env $t)
                               $rest))
               False)))
      ($other False))))

; ============================================================================
; 6. Independent Complete Extended Critical-Pair Coverage Check
;    Enumerates every active orientation (both Fwd & Bwd unless provably
;    infeasible by direct-gt), every non-variable position, INCLUDING root
;    self-overlaps when vars(r) is not a subset of vars(l).
; ============================================================================

; Build list of active oriented equations (DirEq idx dir l r)
(= (occ:active-dir-eqs $ord $eqs $idx)
   (if (== $eqs ()) ()
       (let ((Eq $l $r) $rest) (decons-atom $eqs)
         (let $tail (occ:active-dir-eqs $ord $rest (+ $idx 1))
           (if (occ:direct-gt $ord $l $r)
               ; Bwd is provably infeasible (l > r for all groundings).
               (cons-atom (DirEq $idx Fwd $l $r) $tail)
               (if (occ:direct-gt $ord $r $l)
                   ; Fwd is provably infeasible (r > l for all groundings).
                   (cons-atom (DirEq $idx Bwd $r $l) $tail)
                   ; Unorientable: both directions can fire.
                   (cons-atom (DirEq $idx Fwd $l $r)
                              (cons-atom (DirEq $idx Bwd $r $l) $tail))))))))

(= (occ:check-cp-positions $sig $ord $eqs $orules $cp-proofs $i1 $d1 $l1 $r1 $i2 $d2 $l2 $r2 $positions)
   (if (== $positions ()) Ok
       (let ((Pos $path $sub) $rest) (decons-atom $positions)
         (case (trs:unify (($sub $l2)) ())
           ((Fail (occ:check-cp-positions $sig $ord $eqs $orules $cp-proofs $i1 $d1 $l1 $r1 $i2 $d2 $l2 $r2 $rest))
            ((Ok $mgu)
             (let* (($lhs (trs:subst $mgu $r1))
                    ($rhs (trs:subst $mgu (trs:replace-at $l1 $path $r2)))
                    ($gtC (((trs:subst $mgu $l1) $lhs)
                           ((trs:subst $mgu $l2) (trs:subst $mgu $r2))))
                    ($key ($i1 $d1 $path $i2 $d2)))
               (if (== $lhs $rhs)
                   (occ:check-cp-positions $sig $ord $eqs $orules $cp-proofs $i1 $d1 $l1 $r1 $i2 $d2 $l2 $r2 $rest)
                   (case (trs:assoc $key $cp-proofs)
                     (((Some $proof)
                       (if (occ:check-gj $sig $ord $eqs $orules () $gtC $lhs $rhs $proof)
                           (occ:check-cp-positions $sig $ord $eqs $orules $cp-proofs $i1 $d1 $l1 $r1 $i2 $d2 $l2 $r2 $rest)
                           (Err (CPProofFailed $key $lhs $rhs))))
                      (None
                       ; Allow direct join by strictly oriented rules if zero extra proof was needed?
                       ; no. : every nontrivial critical pair must have an explicit proof entry.
                       (Err (MissingCPProof $key $lhs $rhs)))))))))))))

(= (occ:check-cp-inner $sig $ord $eqs $orules $cp-proofs $i1 $d1 $rl1 $rr1 $positions $deqs)
   (if (== $deqs ()) Ok
       (let ((DirEq $i2 $d2 $l2 $r2) $rest) (decons-atom $deqs)
         (let* (($rl2 (trs:rename R $l2))
                ($rr2 (trs:rename R $r2)))
           (case (occ:check-cp-positions $sig $ord $eqs $orules $cp-proofs $i1 $d1 $rl1 $rr1 $i2 $d2 $rl2 $rr2 $positions)
             ((Ok (occ:check-cp-inner $sig $ord $eqs $orules $cp-proofs $i1 $d1 $rl1 $rr1 $positions $rest))
              ($err $err)))))))

(= (occ:check-cp-outer $sig $ord $eqs $orules $cp-proofs $all-deqs $cur-deqs)
   (if (== $cur-deqs ()) Ok
       (let ((DirEq $i1 $d1 $l1 $r1) $rest) (decons-atom $cur-deqs)
         (let* (($rl1 (trs:rename L $l1))
                ($rr1 (trs:rename L $r1))
                ($positions (trs:nonvar-positions $rl1 ())))
           (case (occ:check-cp-inner $sig $ord $eqs $orules $cp-proofs $i1 $d1 $rl1 $rr1 $positions $all-deqs)
             ((Ok (occ:check-cp-outer $sig $ord $eqs $orules $cp-proofs $all-deqs $rest))
              ($err $err)))))))

; ============================================================================
; 7. Original Axiom GJ Subsumption & Ground Disequality Separation
; ============================================================================

(= (occ:check-orig-pos $sig $ord $eqs $orules $pos-eqs $proofs $idx)
   (if (== $pos-eqs ()) Ok
       (if (== $proofs ()) (Err (MissingAxiomProof $idx))
           (let* ((((Eq $l $r) $prest) (decons-atom $pos-eqs))
                  (($pf $pfrest) (decons-atom $proofs)))
             (if (occ:check-gj $sig $ord $eqs $orules () () $l $r $pf)
                 (occ:check-orig-pos $sig $ord $eqs $orules $prest $pfrest (+ $idx 1))
                 (Err (AxiomGJFailed $idx $l $r)))))))

(= (occ:check-orig-negs $ord $cmin $eqs $fuel $negs)
   (if (== $negs ()) Ok
       (let ((Neq $s $t) $rest) (decons-atom $negs)
         (case ((occ:gnorm $ord $cmin $eqs $fuel $s) (occ:gnorm $ord $cmin $eqs $fuel $t))
           ((((NF $ns) (NF $nt))
             (if (== $ns $nt)
                 (Err (GoalNotSeparated $s $t $ns))
                 (occ:check-orig-negs $ord $cmin $eqs $fuel $rest)))
            ($other (Err (GoalNormFuelExhausted $s $t))))))))

; ============================================================================
; 8. Top-Level History-Free Ordered-Completion Model Verifier & Live Queries
; ============================================================================

(= (occ:verify-certificate $prob $cert)
   (case ($prob $cert)
     ((((Problem $orig-sig $orig-pos $orig-neg)
        (OrderedCompletionCert $ext-sig $ord $eqs $cp-proofs $ax-proofs $fuel))
       (if (not (occ:is-nat $fuel))
           (Rejected InvalidFuel)
           (if (not (occ:sig-extends $orig-sig $ext-sig))
               (Rejected InvalidSignatureExtension)
               (if (not (occ:valid-order $ext-sig $ord))
                   (Rejected InvalidOrderSpec)
                   (if (not (occ:wf-eqs $ext-sig $eqs))
                       (Rejected MalformedEquations)
                       (if (not (occ:wf-eqs $orig-sig $orig-pos))
                           (Rejected MalformedOriginalAxioms)
                           (if (not (occ:wf-negs $orig-sig $orig-neg))
                               (Rejected MalformedOrNonGroundGoals)
                               (let* (($orules (occ:oriented-rules $ord $eqs))
                                      ($deqs (occ:active-dir-eqs $ord $eqs 0))
                                      ($cmin (occ:min-const $ext-sig $ord)))
                                 (case (occ:check-cp-outer $ext-sig $ord $eqs $orules $cp-proofs $deqs $deqs)
                                   ((Ok
                                     (case (occ:check-orig-pos $ext-sig $ord $eqs $orules $orig-pos $ax-proofs 0)
                                       ((Ok
                                         (case (occ:check-orig-negs $ord $cmin $eqs $fuel $orig-neg)
                                           ((Ok (AcceptedOrderedCompletionModel
                                                  (EqCount (trs:len $eqs))
                                                  (ActiveDirCount (trs:len $deqs))
                                                  (MinConst $cmin)))
                                            ((Err $reason) (Rejected $reason)))))
                                        ((Err $reason) (Rejected $reason)))))
                                    ((Err $reason) (Rejected $reason))))))))))))
      ($other (Rejected MalformedCertificate)))))

; Live ground queries in a certified history-free ordered-completion model.
(= (occ:query-nf $ext-sig $ord $eqs $fuel $t)
   (occ:gnorm $ord (occ:min-const $ext-sig $ord) $eqs $fuel $t))

(= (occ:query-eq $ext-sig $ord $eqs $fuel $s $t)
   (let $cmin (occ:min-const $ext-sig $ord)
     (case ((occ:gnorm $ord $cmin $eqs $fuel $s) (occ:gnorm $ord $cmin $eqs $fuel $t))
       ((((NF $ns) (NF $nt))
         (if (== $ns $nt) (Equal $ns) (Distinct $ns $nt)))
        ($other QueryFuelExhausted)))))
