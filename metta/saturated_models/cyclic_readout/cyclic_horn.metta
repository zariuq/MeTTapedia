; cyclic-horn: Horn programs, finite derivation trees, deterministic tree
; automata (DTA), closure verification, symbolic cyclic justification
; certificates with Bellman-Ford scaled potentials, and constructive
; derivation extraction.
;
; Every exported name begins with `cyclic-horn:`. Imports only `pattern`, to see whether a term
; is free of variables. Evidence has to be: a variable in it would be bound by the check itself,
; or the check would wait for its value.

!(import! &self pattern)

; ------------------------------------------------------------------ list helpers

(= (cyclic-horn:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (cyclic-horn:mem $x (cdr-atom $xs)))))

(= (cyclic-horn:append $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (cyclic-horn:append (cdr-atom $xs) $ys))))

(= (cyclic-horn:add-uniq $x $xs)
   (if (cyclic-horn:mem $x $xs) $xs (cons-atom $x $xs)))

; A pair whose first part is data (a symbol of the program, a variable, a vertex). Written as
; ($x $y) it would be a call if the client has a function with the name that $x holds.
(= (cyclic-horn:pair $x $y) (cons-atom $x (cons-atom $y ())))

(= (cyclic-horn:assoc $k $pairs)
   (if (== $pairs ()) None
     (let $p (car-atom $pairs)
       (if (== (car-atom $p) $k) (Some (car-atom (cdr-atom $p)))
         (cyclic-horn:assoc $k (cdr-atom $pairs))))))

(= (cyclic-horn:remove-one $x $xs)
   (if (== $xs ()) None
     (if (== (car-atom $xs) $x) (Some (cdr-atom $xs))
       (case (cyclic-horn:remove-one $x (cdr-atom $xs))
         (((Some $rest) (Some (cons-atom (car-atom $xs) $rest)))
          (None None))))))

; Multiset inclusion (subbag): every occurrence in $xs is matched by a distinct occurrence in $ys.
(= (cyclic-horn:subbag $xs $ys)
   (if (== $xs ()) True
     (case (cyclic-horn:remove-one (car-atom $xs) $ys)
       (((Some $ys1) (cyclic-horn:subbag (cdr-atom $xs) $ys1))
        (None False)))))

(= (cyclic-horn:nodup $xs)
   (if (== $xs ()) True
     (if (cyclic-horn:mem (car-atom $xs) (cdr-atom $xs)) False
       (cyclic-horn:nodup (cdr-atom $xs)))))

(= (cyclic-horn:max2 $a $b) (if (< $a $b) $b $a))

; A natural number: no fraction, no float, nothing below zero, and nothing that is no number.
(= (cyclic-horn:natural $x)
   (if (== (get-type $x) (Typed Number))
     (if (== (- $x $x) 0) (if (== (// $x 1) $x) (>= $x 0) False) False)
     False))
(= (cyclic-horn:whole $x)
   (if (cyclic-horn:natural $x) True
     (if (== (get-type $x) (Typed Number)) (cyclic-horn:natural (- 0 $x)) False)))
; Is a budget used up? One that is no natural number buys nothing. (A comparison with a word has
; no answer, and a run that waits for one never ends.)
(= (cyclic-horn:spent $budget) (if (cyclic-horn:natural $budget) (== $budget 0) True))

; ----------------------------------------------------- terms, atoms, variables, weight

; Terms: (Const c), (Var x), (App f (t1 ... tk))
; Atoms: (Atom rel (t1 ... tk))
; Clauses: (Clause head (b1 ... bm))

(= (cyclic-horn:occ-term $t)
   (case $t
     (((Const $c) ())
      ((Var $x) (cons-atom $x ()))
      ((App $f $args) (cyclic-horn:occ-list $args)))))

(= (cyclic-horn:occ-list $ts)
   (if (== $ts ()) ()
     (cyclic-horn:append (cyclic-horn:occ-term (car-atom $ts))
       (cyclic-horn:occ-list (cdr-atom $ts)))))

(= (cyclic-horn:occ-atom (Atom $r $args))
   (cyclic-horn:occ-list $args))

(= (cyclic-horn:nsym-term $t)
   (case $t
     (((Const $c) 1)
      ((Var $x) 0)
      ((App $f $args) (+ 1 (cyclic-horn:nsym-list $args))))))

(= (cyclic-horn:nsym-list $ts)
   (if (== $ts ()) 0
     (+ (cyclic-horn:nsym-term (car-atom $ts)) (cyclic-horn:nsym-list (cdr-atom $ts)))))

(= (cyclic-horn:nsym-atom (Atom $r $args))
   (cyclic-horn:nsym-list $args))

(= (cyclic-horn:subst-term $g $t)
   (case $t
     (((Const $c) (Const $c))
      ((Var $x)
        (case (cyclic-horn:assoc $x $g)
          (((Some $gt) $gt)
           (None (Var $x)))))
      ((App $f $args) (App $f (cyclic-horn:subst-list $g $args))))))

(= (cyclic-horn:subst-list $g $ts)
   (if (== $ts ()) ()
     (cons-atom (cyclic-horn:subst-term $g (car-atom $ts))
       (cyclic-horn:subst-list $g (cdr-atom $ts)))))

(= (cyclic-horn:subst-atom $g (Atom $r $args))
   (Atom $r (cyclic-horn:subst-list $g $args)))

; Match a pattern term against a ground term, producing a grounding alist or Fail.
(= (cyclic-horn:match-term $p $t $acc)
   (if (== $acc Fail) Fail
     (case $p
       (((Var $x)
          (case (cyclic-horn:assoc $x $acc)
            ((None (cons-atom (cyclic-horn:pair $x $t) $acc))
             ((Some $old) (if (== $old $t) $acc Fail)))))
        ((Const $c)
          (if (== $t (Const $c)) $acc Fail))
        ((App $f $pargs)
          (case $t
            (((App $f2 $targs)
               (if (and (== $f $f2) (== (size-atom $pargs) (size-atom $targs)))
                 (cyclic-horn:match-list $pargs $targs $acc)
                 Fail))
             ($other Fail))))))))

(= (cyclic-horn:match-list $ps $ts $acc)
   (if (== $ps ()) $acc
     (cyclic-horn:match-list (cdr-atom $ps) (cdr-atom $ts)
       (cyclic-horn:match-term (car-atom $ps) (car-atom $ts) $acc))))

(= (cyclic-horn:match-atom (Atom $r1 $as1) (Atom $r2 $as2))
   (if (and (== $r1 $r2) (== (size-atom $as1) (size-atom $as2)))
     (cyclic-horn:match-list $as1 $as2 ())
     Fail))

; ---------------------------------------------- finite derivation trees & verification

; Derivation tree: (Deriv $clause $grounding $subderivs)
(= (cyclic-horn:deriv-height (Deriv $c $g $subs))
   (+ 1 (cyclic-horn:max-heights $subs)))

(= (cyclic-horn:max-heights $ds)
   (if (== $ds ()) 0
     (cyclic-horn:max2 (cyclic-horn:deriv-height (car-atom $ds))
       (cyclic-horn:max-heights (cdr-atom $ds)))))

(= (cyclic-horn:deriv-size (Deriv $c $g $subs))
   (+ 1 (cyclic-horn:sum-sizes $subs)))

(= (cyclic-horn:sum-sizes $ds)
   (if (== $ds ()) 0
     (+ (cyclic-horn:deriv-size (car-atom $ds)) (cyclic-horn:sum-sizes (cdr-atom $ds)))))

(= (cyclic-horn:verify-deriv-subs $prog $g $bs $ds)
   (if (== $bs ())
     (if (== $ds ()) Ok (Refused ExtraSubderivations $ds))
     (if (== $ds ())
       (Refused MissingSubderivation (car-atom $bs))
       (case (cyclic-horn:verify-deriv-at $prog (cyclic-horn:subst-atom $g (car-atom $bs)) (car-atom $ds))
         (((VerifiedSuccess DerivChecked $a $h $sz)
            (cyclic-horn:verify-deriv-subs $prog $g (cdr-atom $bs) (cdr-atom $ds)))
          ($bad $bad))))))

(= (cyclic-horn:is-ground-term $t)
   (case $t
     (((Const $c) True)
      ((Var $x) False)
      ((App $f $args) (cyclic-horn:is-ground-list $args))
      ($other False))))

(= (cyclic-horn:is-ground-list $ts)
   (if (== $ts ()) True
     (and (cyclic-horn:is-ground-term (car-atom $ts))
          (cyclic-horn:is-ground-list (cdr-atom $ts)))))

(= (cyclic-horn:is-ground-atom $a)
   (case $a
     (((Atom $r $args) (cyclic-horn:is-ground-list $args))
      ($other False))))

(= (cyclic-horn:verify-deriv $prog $goal $deriv)
   (if (pattern:closed $deriv) (cyclic-horn:verify-deriv-at $prog $goal $deriv)
     (Refused EvidenceNotClosed)))

(= (cyclic-horn:verify-deriv-at $prog $goal $deriv)
   (if (not (cyclic-horn:is-ground-atom $goal))
     (Refused NonGroundGoal $goal)
     (case $deriv
       (((Deriv (Clause $hd $body) $g $subs)
          (if (not (cyclic-horn:mem (Clause $hd $body) $prog))
            (Refused ClauseNotInProgram (Clause $hd $body))
            (if (not (== (cyclic-horn:subst-atom $g $hd) $goal))
              (Refused HeadMismatch (cyclic-horn:subst-atom $g $hd) $goal)
              (case (cyclic-horn:verify-deriv-subs $prog $g $body $subs)
                ((Ok (VerifiedSuccess DerivChecked $goal
                       (cyclic-horn:deriv-height $deriv)
                       (cyclic-horn:deriv-size $deriv)))
                 ($bad $bad))))))
        ($other (MalformedEvidence ExpectedDeriv $other))))))

; ------------------------------------------ deterministic tree automata & closure

; DTA: (DTA $states $const-map $fun-map $rel-map)
;   $const-map: (($c $q) ...)
;   $fun-map:   ((($f $qs) $q) ...)
;   $rel-map:   ((($r $qs) True|False) ...)

(= (cyclic-horn:dta-eval-term (DTA $ss $cm $fm $rm) $qrho $t)
   (case $t
     (((Const $c)
        (case (cyclic-horn:assoc $c $cm)
          (((Some $q) (Some $q))
           (None None))))
      ((Var $x)
        (cyclic-horn:assoc $x $qrho))
      ((App $f $args)
        (case (cyclic-horn:dta-eval-list (DTA $ss $cm $fm $rm) $qrho $args)
          (((Some $qs) (cyclic-horn:assoc (cyclic-horn:pair $f $qs) $fm))
           (None None)))))))

(= (cyclic-horn:dta-eval-list $dta $qrho $ts)
   (if (== $ts ()) (Some ())
     (case (cyclic-horn:dta-eval-term $dta $qrho (car-atom $ts))
       (((Some $q)
          (case (cyclic-horn:dta-eval-list $dta $qrho (cdr-atom $ts))
            (((Some $qs) (Some (cons-atom $q $qs)))
             (None None))))
        (None None)))))

(= (cyclic-horn:dta-accepts-at (DTA $ss $cm $fm $rm) $qrho (Atom $r $args))
   (case (cyclic-horn:dta-eval-list (DTA $ss $cm $fm $rm) $qrho $args)
     (((Some $qs)
        (case (cyclic-horn:assoc (cyclic-horn:pair $r $qs) $rm)
          (((Some True) True)
           ($other False))))
      (None False))))

; Strict tri-valued atom evaluation: NEVER turns an undefined constant, missing function
; symbol, arity error, or missing predicate tuple into Boolean False!
; Returns (EvalBool True), (EvalBool False), or (EvalError $why $detail).
(= (cyclic-horn:dta-eval-atom-strict (DTA $ss $cm $fm $rm) $qrho (Atom $r $args))
   (case (cyclic-horn:dta-eval-list (DTA $ss $cm $fm $rm) $qrho $args)
     (((Some $qs)
        (case (cyclic-horn:assoc (cyclic-horn:pair $r $qs) $rm)
          (((Some True)  (EvalBool True))
           ((Some False) (EvalBool False))
           (None         (EvalError MissingRelTuple (cyclic-horn:pair $r $qs))))))
      (None (EvalError UndefinedTermInAtom (Atom $r $args))))))

(= (cyclic-horn:dta-accepts $dta $gatom)
   (cyclic-horn:dta-accepts-at $dta () $gatom))

; --------------------------- full signature extraction & DTA signature validation

(= (cyclic-horn:sig-add-arity $sym $ar $list)
   (case (cyclic-horn:assoc $sym $list)
     (((Some $old)
        (if (== $old $ar) (OkAr $list)
          (Refused MalformedSignature ArityConflict $sym $old $ar)))
      (None (OkAr (cons-atom (cyclic-horn:pair $sym $ar) $list))))))

(= (cyclic-horn:sig-collect-term $t $cs $fs)
   (case $t
     (((Const $c) (OkTermSig (cyclic-horn:add-uniq $c $cs) $fs))
      ((Var $x)   (OkTermSig $cs $fs))
      ((App $f $args)
        (case (cyclic-horn:sig-add-arity $f (size-atom $args) $fs)
          (((OkAr $fs1) (cyclic-horn:sig-collect-terms $args $cs $fs1))
           ($bad $bad))))
      ($other (Refused MalformedSignature BadTerm $other)))))

(= (cyclic-horn:sig-collect-terms $ts $cs $fs)
   (if (== $ts ()) (OkTermSig $cs $fs)
     (case (cyclic-horn:sig-collect-term (car-atom $ts) $cs $fs)
       (((OkTermSig $cs1 $fs1)
          (cyclic-horn:sig-collect-terms (cdr-atom $ts) $cs1 $fs1))
        ($bad $bad)))))

(= (cyclic-horn:sig-collect-atom $atom $cs $fs $rs)
   (case $atom
     (((Atom $r $args)
        (case (cyclic-horn:sig-add-arity $r (size-atom $args) $rs)
          (((OkAr $rs1)
             (case (cyclic-horn:sig-collect-terms $args $cs $fs)
               (((OkTermSig $cs1 $fs1) (OkAtomSig $cs1 $fs1 $rs1))
                ($bad $bad))))
           ($bad $bad))))
      ($other (Refused MalformedSignature BadAtom $other)))))

(= (cyclic-horn:sig-collect-atoms $atoms $cs $fs $rs)
   (if (== $atoms ()) (OkAtomSig $cs $fs $rs)
     (case (cyclic-horn:sig-collect-atom (car-atom $atoms) $cs $fs $rs)
       (((OkAtomSig $cs1 $fs1 $rs1)
          (cyclic-horn:sig-collect-atoms (cdr-atom $atoms) $cs1 $fs1 $rs1))
        ($bad $bad)))))

(= (cyclic-horn:sig-collect-clauses $clauses $cs $fs $rs)
   (if (== $clauses ()) (OkAtomSig $cs $fs $rs)
     (case (car-atom $clauses)
       (((Clause $hd $body)
          (case (cyclic-horn:sig-collect-atom $hd $cs $fs $rs)
            (((OkAtomSig $cs1 $fs1 $rs1)
               (case (cyclic-horn:sig-collect-atoms $body $cs1 $fs1 $rs1)
                 (((OkAtomSig $cs2 $fs2 $rs2)
                    (cyclic-horn:sig-collect-clauses (cdr-atom $clauses) $cs2 $fs2 $rs2))
                  ($bad $bad))))
             ($bad $bad))))
        ($other (Refused MalformedSignature BadClause $other))))))

(= (cyclic-horn:check-const-fun-disjoint $cs $fs)
   (if (== $cs ()) Ok
     (let $c (car-atom $cs)
       (case (cyclic-horn:assoc $c $fs)
         (((Some $ar) (Refused MalformedSignature SymbolUsedAsConstAndFun $c $ar))
          (None (cyclic-horn:check-const-fun-disjoint (cdr-atom $cs) $fs)))))))

(= (cyclic-horn:extract-signature $prog $extra-atoms)
   (case (cyclic-horn:sig-collect-clauses $prog () () ())
     (((OkAtomSig $cs1 $fs1 $rs1)
        (case (cyclic-horn:sig-collect-atoms $extra-atoms $cs1 $fs1 $rs1)
          (((OkAtomSig $cs2 $fs2 $rs2)
             (case (cyclic-horn:check-const-fun-disjoint $cs2 $fs2)
               ((Ok (OkSig (Sig $cs2 $fs2 $rs2)))
                ($bad $bad))))
           ($bad $bad))))
      ($bad $bad))))

(= (cyclic-horn:check-sig-consts $cm $cs)
   (if (== $cs ()) Ok
     (let $c (car-atom $cs)
       (case (cyclic-horn:assoc $c $cm)
         (((Some $_) (cyclic-horn:check-sig-consts $cm (cdr-atom $cs)))
          (None (Refused IncompleteDTASignature MissingConst $c)))))))

(= (cyclic-horn:check-sig-funs $nstates $fm $farities $fs)
   (if (== $fs ()) Ok
     (let* (($p (car-atom $fs))
            ($f (index-atom $p 0))
            ($ar (index-atom $p 1)))
       (case (cyclic-horn:assoc $f $farities)
         ((None (Refused IncompleteDTASignature MissingFun $f $ar))
          ((Some $got-ar)
            (if (not (== $got-ar $ar))
              (Refused IncompleteDTASignature FunArityMismatch $f $got-ar $ar)
              (let* (($need (cyclic-horn:pow $nstates $ar))
                     ($got (cyclic-horn:count-fun-entries $f $fm)))
                (if (not (== $got $need))
                  (Refused MalformedDTA NonTotalFunTable $f $got $need)
                  (cyclic-horn:check-sig-funs $nstates $fm $farities (cdr-atom $fs)))))))))))

(= (cyclic-horn:count-rel-entries $r $rm)
   (if (== $rm ()) 0
     (let* (($entry (car-atom $rm))
            ($key (index-atom $entry 0)))
       (+ (if (== (index-atom $key 0) $r) 1 0)
          (cyclic-horn:count-rel-entries $r (cdr-atom $rm))))))

(= (cyclic-horn:check-sig-rels $nstates $rm $rarities $rs)
   (if (== $rs ()) Ok
     (let* (($p (car-atom $rs))
            ($r (index-atom $p 0))
            ($ar (index-atom $p 1)))
       (case (cyclic-horn:assoc $r $rarities)
         ((None (Refused IncompleteDTASignature MissingRel $r $ar))
          ((Some $got-ar)
            (if (not (== $got-ar $ar))
              (Refused IncompleteDTASignature RelArityMismatch $r $got-ar $ar)
              (let* (($need (cyclic-horn:pow $nstates $ar))
                     ($got (cyclic-horn:count-rel-entries $r $rm)))
                (if (not (== $got $need))
                  (Refused IncompleteDTASignature NonTotalRelTable $r $got $need)
                  (cyclic-horn:check-sig-rels $nstates $rm $rarities (cdr-atom $rs)))))))))))

(= (cyclic-horn:uniq-vars $xs $acc)
   (if (== $xs ()) $acc
     (cyclic-horn:uniq-vars (cdr-atom $xs) (cyclic-horn:add-uniq (car-atom $xs) $acc))))

(= (cyclic-horn:clause-vars (Clause $hd $body))
   (cyclic-horn:uniq-vars
     (cyclic-horn:append (cyclic-horn:occ-atom $hd) (cyclic-horn:occ-atoms $body)) ()))

(= (cyclic-horn:occ-atoms $as)
   (if (== $as ()) ()
     (cyclic-horn:append (cyclic-horn:occ-atom (car-atom $as))
       (cyclic-horn:occ-atoms (cdr-atom $as)))))

(= (cyclic-horn:all-body-accept $dta $qrho $body)
   (if (== $body ()) True
     (if (cyclic-horn:dta-accepts-at $dta $qrho (car-atom $body))
       (cyclic-horn:all-body-accept $dta $qrho (cdr-atom $body))
       False)))

(= (cyclic-horn:all-body-accept-strict $dta $qrho $body)
   (if (== $body ()) (EvalBool True)
     (case (cyclic-horn:dta-eval-atom-strict $dta $qrho (car-atom $body))
       (((EvalBool True)  (cyclic-horn:all-body-accept-strict $dta $qrho (cdr-atom $body)))
        ((EvalBool False) (EvalBool False))
        ($err $err)))))

; Exhaustive DTA closure check over all state assignments to clause variables.
; Uses strict tri-valued evaluation so undefined symbols ALWAYS fail instead of acting as False!
(= (cyclic-horn:check-clause-assigns $dta $clause $vars $ss $qrho)
   (if (== $vars ())
     (case $clause
       (((Clause $hd $body)
          (case (cyclic-horn:all-body-accept-strict $dta $qrho $body)
            (((EvalBool True)
               (case (cyclic-horn:dta-eval-atom-strict $dta $qrho $hd)
                 (((EvalBool True) Ok)
                  ((EvalBool False) (Refused ClosureViolation $clause $qrho))
                  ((EvalError $w $d) (Refused IncompleteDTASignature $w $d)))))
             ((EvalBool False) Ok)
             ((EvalError $w $d) (Refused IncompleteDTASignature $w $d)))))))
     (cyclic-horn:check-clause-var $dta $clause (car-atom $vars) (cdr-atom $vars) $ss $ss $qrho)))

(= (cyclic-horn:check-clause-var $dta $clause $v $rest-vars $all-ss $rem-ss $qrho)
   (if (== $rem-ss ()) Ok
     (case (cyclic-horn:check-clause-assigns $dta $clause $rest-vars $all-ss
             (cons-atom (cyclic-horn:pair $v (car-atom $rem-ss)) $qrho))
       ((Ok (cyclic-horn:check-clause-var $dta $clause $v $rest-vars $all-ss (cdr-atom $rem-ss) $qrho))
        ($bad $bad)))))

(= (cyclic-horn:verify-closed-list $dta $ss $clauses)
   (if (== $clauses ()) Ok
     (let* (($c (car-atom $clauses))
            ($vs (cyclic-horn:clause-vars $c)))
       (case (cyclic-horn:check-clause-assigns $dta $c $vs $ss ())
         ((Ok (cyclic-horn:verify-closed-list $dta $ss (cdr-atom $clauses)))
          ($bad $bad))))))

; ----------------------------- DTA well-formedness, inhabitation & exact cover

(= (cyclic-horn:all-mem $xs $ys)
   (if (== $xs ()) True
     (if (cyclic-horn:mem (car-atom $xs) $ys)
       (cyclic-horn:all-mem (cdr-atom $xs) $ys)
       False)))

(= (cyclic-horn:check-const-map $ss $cm $seen)
   (if (== $cm ()) Ok
     (let $entry (car-atom $cm)
       (if (not (== (size-atom $entry) 2))
         (Refused MalformedDTA BadConstEntry $entry)
         (let* (($c (index-atom $entry 0))
                ($q (index-atom $entry 1)))
           (if (cyclic-horn:mem $c $seen)
             (Refused MalformedDTA DuplicateConst $c)
             (if (not (cyclic-horn:mem $q $ss))
               (Refused MalformedDTA UnknownConstState $c $q)
               (cyclic-horn:check-const-map $ss (cdr-atom $cm) (cons-atom $c $seen)))))))))

(= (cyclic-horn:check-fun-map $ss $fm $seen $arities)
   (if (== $fm ()) (Ok $arities)
     (let $entry (car-atom $fm)
       (if (not (== (size-atom $entry) 2))
         (Refused MalformedDTA BadFunEntry $entry)
         (let* (($key (index-atom $entry 0))
                ($q (index-atom $entry 1)))
           (if (not (== (size-atom $key) 2))
             (Refused MalformedDTA BadFunKey $key)
             (let* (($f (index-atom $key 0))
                    ($qs (index-atom $key 1))
                    ($ar (size-atom $qs)))
               (if (cyclic-horn:mem $key $seen)
                 (Refused MalformedDTA DuplicateFunTransition $key)
                 (if (or (not (cyclic-horn:mem $q $ss)) (not (cyclic-horn:all-mem $qs $ss)))
                   (Refused MalformedDTA UnknownFunState $entry)
                   (case (cyclic-horn:assoc $f $arities)
                     (((Some $old-ar)
                        (if (not (== $old-ar $ar))
                          (Refused MalformedDTA InconsistentFunArity $f $old-ar $ar)
                          (cyclic-horn:check-fun-map $ss (cdr-atom $fm) (cons-atom $key $seen) $arities)))
                      (None
                        (cyclic-horn:check-fun-map $ss (cdr-atom $fm) (cons-atom $key $seen)
                          (cons-atom (cyclic-horn:pair $f $ar) $arities))))))))))))))

(= (cyclic-horn:pow $base $exp)
   (if (<= $exp 0) 1 (* $base (cyclic-horn:pow $base (- $exp 1)))))

(= (cyclic-horn:count-fun-entries $f $fm)
   (if (== $fm ()) 0
     (let* (($entry (car-atom $fm))
            ($key (index-atom $entry 0)))
       (+ (if (== (index-atom $key 0) $f) 1 0)
          (cyclic-horn:count-fun-entries $f (cdr-atom $fm))))))

(= (cyclic-horn:check-fun-total $nstates $fm $arities)
   (if (== $arities ()) Ok
     (let* (($p (car-atom $arities))
            ($f (index-atom $p 0))
            ($ar (index-atom $p 1))
            ($need (cyclic-horn:pow $nstates $ar))
            ($got (cyclic-horn:count-fun-entries $f $fm)))
       (if (not (== $got $need))
         (Refused MalformedDTA NonTotalFunTable $f $got $need)
         (cyclic-horn:check-fun-total $nstates $fm (cdr-atom $arities))))))

(= (cyclic-horn:check-rel-map $ss $rm $seen $arities)
   (if (== $rm ()) (Ok $arities)
     (let $entry (car-atom $rm)
       (if (not (== (size-atom $entry) 2))
         (Refused MalformedDTA BadRelEntry $entry)
         (let* (($key (index-atom $entry 0))
                ($val (index-atom $entry 1)))
           (if (not (== (size-atom $key) 2))
             (Refused MalformedDTA BadRelKey $key)
             (let* (($r (index-atom $key 0))
                    ($qs (index-atom $key 1))
                    ($ar (size-atom $qs)))
               (if (not (or (== $val True) (== $val False)))
                 (Refused MalformedDTA NonBoolRelValue $entry)
                 (if (cyclic-horn:mem $key $seen)
                   (Refused MalformedDTA DuplicateRelEntry $key)
                   (if (not (cyclic-horn:all-mem $qs $ss))
                     (Refused MalformedDTA UnknownRelState $entry)
                     (case (cyclic-horn:assoc $r $arities)
                       (((Some $old-ar)
                          (if (not (== $old-ar $ar))
                            (Refused MalformedDTA InconsistentRelArity $r $old-ar $ar)
                            (cyclic-horn:check-rel-map $ss (cdr-atom $rm) (cons-atom $key $seen) $arities)))
                        (None
                          (cyclic-horn:check-rel-map $ss (cdr-atom $rm) (cons-atom $key $seen)
                            (cons-atom (cyclic-horn:pair $r $ar) $arities)))))))))))))))

(= (cyclic-horn:check-dta-wf-arities $dta)
   (case $dta
     (((DTA $ss $cm $fm $rm)
        (if (== $ss ())
          (Refused MalformedDTA EmptyStates)
          (if (not (cyclic-horn:nodup $ss))
            (Refused MalformedDTA DuplicateStates $ss)
            (case (cyclic-horn:check-const-map $ss $cm ())
              ((Ok
                 (case (cyclic-horn:check-fun-map $ss $fm () ())
                   (((Ok $farities)
                      (case (cyclic-horn:check-fun-total (size-atom $ss) $fm $farities)
                        ((Ok
                           (case (cyclic-horn:check-rel-map $ss $rm () ())
                             (((Ok $rarities) (OkDTA $farities $rarities))
                              ($bad $bad))))
                         ($bad $bad))))
                    ($bad $bad))))
               ($bad $bad))))))
      ($other (MalformedEvidence ExpectedDTA $other)))))

(= (cyclic-horn:check-dta-wf $dta)
   (case (cyclic-horn:check-dta-wf-arities $dta)
     (((OkDTA $_1 $_2) Ok)
      ($bad $bad))))

(= (cyclic-horn:check-dta-signature (DTA $ss $cm $fm $rm) $prog $extra-atoms)
   (case (cyclic-horn:check-dta-wf-arities (DTA $ss $cm $fm $rm))
     (((OkDTA $farities $rarities)
        (case (cyclic-horn:extract-signature $prog $extra-atoms)
          (((OkSig (Sig $cs $fs $rs))
             (case (cyclic-horn:check-sig-consts $cm $cs)
               ((Ok
                  (case (cyclic-horn:check-sig-funs (size-atom $ss) $fm $farities $fs)
                    ((Ok (cyclic-horn:check-sig-rels (size-atom $ss) $rm $rarities $rs))
                     ($bad $bad))))
                ($bad $bad))))
           ($bad $bad))))
      ($bad $bad))))

; Compute exact set of inhabited states (bottom-up least fixed point from const-map & fun-map).
(= (cyclic-horn:const-states $cm $acc)
   (if (== $cm ()) $acc
     (cyclic-horn:const-states (cdr-atom $cm)
       (cyclic-horn:add-uniq (index-atom (car-atom $cm) 1) $acc))))

(= (cyclic-horn:inh-step $fm $inh $acc)
   (if (== $fm ()) $acc
     (let* (($entry (car-atom $fm))
            ($qs (index-atom (index-atom $entry 0) 1))
            ($q (index-atom $entry 1))
            ($acc1 (if (cyclic-horn:all-mem $qs $inh)
                     (cyclic-horn:add-uniq $q $acc)
                     $acc)))
       (cyclic-horn:inh-step (cdr-atom $fm) $inh $acc1))))

(= (cyclic-horn:inh-fix $fm $cur)
   (let $next (cyclic-horn:inh-step $fm $cur $cur)
     (if (== (size-atom $next) (size-atom $cur)) $cur
       (cyclic-horn:inh-fix $fm $next))))

(= (cyclic-horn:inhabited-states (DTA $ss $cm $fm $rm))
   (cyclic-horn:inh-fix $fm (cyclic-horn:const-states $cm ())))

(= (cyclic-horn:verify-closed-for $dta $prog $extra-atoms)
   (if (pattern:closed $dta) (cyclic-horn:verify-closed-at $dta $prog $extra-atoms)
     (Refused EvidenceNotClosed)))

(= (cyclic-horn:verify-closed-at $dta $prog $extra-atoms)
   (case $dta
     (((DTA $ss $cm $fm $rm)
        (case (cyclic-horn:check-dta-signature $dta $prog $extra-atoms)
          ((Ok
             (let* (($inh0 (cyclic-horn:inhabited-states $dta))
                    ($dom  (if (== $inh0 ()) $ss $inh0)))
               (case (cyclic-horn:verify-closed-list $dta $dom $prog)
                 ((Ok (VerifiedSuccess ClosedUnder (size-atom $ss) (size-atom $prog)))
                  ($bad $bad)))))
           ($bad $bad))))
      ($other (MalformedEvidence ExpectedDTA $other)))))

(= (cyclic-horn:verify-closed $dta $prog)
   (cyclic-horn:verify-closed-for $dta $prog ()))

; ------------------------------ Bellman-Ford scaled potential & cyclic certificates

; Graph edge: (WEdge $u $v $delta)
; Scaled potential check: for every (WEdge $u $v $delta), pot(v) + scale * delta < pot(u),
; with scale > 0 and pot(x) >= 0, all of them whole numbers. Added up around a cycle these
; inequalities say that its weight is negative. This is an argument about exact numbers: with
; rounding, each inequality of a cycle can hold although its weights add up to zero.
(= (cyclic-horn:check-pot-edges $scale $pots $edges)
   (if (== $edges ()) Ok
     (case (car-atom $edges)
       (((WEdge $u $v $delta)
          (case (cyclic-horn:assoc $u $pots)
            ((None (Refused MissingPotential $u))
             ((Some $pu)
               (case (cyclic-horn:assoc $v $pots)
                 ((None (Refused MissingPotential $v))
                  ((Some $pv)
                    (if (not (and (and (cyclic-horn:whole $pu) (cyclic-horn:whole $pv))
                                  (and (cyclic-horn:whole $scale) (cyclic-horn:whole $delta))))
                      (Refused NumbersNotWhole $u $v $delta $pu $pv $scale)
                      (if (or (< $pu 0) (< $pv 0))
                        (Refused NegativePotential $u $v)
                        (if (< (+ $pv (* $scale $delta)) $pu)
                          (cyclic-horn:check-pot-edges $scale $pots (cdr-atom $edges))
                          (Refused PotentialNotDecreasing $u $v $delta $pu $pv $scale)))))))))))
        ($other (MalformedEvidence BadWeightedEdge $other))))))

; Executable Bellman-Ford scaled potential synthesis (also used to independently
; check NoNonNegCycle on any finite weighted graph).
(= (cyclic-horn:bf-max-for $u $scale $pots $edges $cur)
   (if (== $edges ()) $cur
     (let $rest (cyclic-horn:bf-max-for $u $scale $pots (cdr-atom $edges) $cur)
       (case (car-atom $edges)
         (((WEdge $src $dst $delta)
            (if (== $src $u)
              (case (cyclic-horn:assoc $dst $pots)
                (((Some $pv)
                   (let $cand (+ (+ $pv (* $scale $delta)) 1)
                     (cyclic-horn:max2 $rest $cand)))
                 (None $rest)))
              $rest))
          ($other $rest))))))

(= (cyclic-horn:bf-relax-verts $verts $scale $pots $edges)
   (if (== $verts ()) ()
     (let* (($u (car-atom $verts))
            ($pu (case (cyclic-horn:assoc $u $pots) (((Some $x) $x) (None 0))))
            ($nu (cyclic-horn:bf-max-for $u $scale $pots $edges $pu)))
       (cons-atom (cyclic-horn:pair $u $nu) (cyclic-horn:bf-relax-verts (cdr-atom $verts) $scale $pots $edges)))))

(= (cyclic-horn:bf-iter $k $verts $scale $pots $edges)
   (if (<= $k 0) $pots
     (cyclic-horn:bf-iter (- $k 1) $verts $scale
       (cyclic-horn:bf-relax-verts $verts $scale $pots $edges) $edges)))

(= (cyclic-horn:init-zero-pots $verts)
   (if (== $verts ()) ()
     (cons-atom (cyclic-horn:pair (car-atom $verts) 0) (cyclic-horn:init-zero-pots (cdr-atom $verts)))))

(= (cyclic-horn:check-no-nonneg-cycle $verts $edges)
   (let* (($n (size-atom $verts))
          ($scale (+ $n 1))
          ($pots (cyclic-horn:bf-iter $n $verts $scale (cyclic-horn:init-zero-pots $verts) $edges)))
     (case (cyclic-horn:check-pot-edges $scale $pots $edges)
       ((Ok (NoNonNegCycleOk $scale $pots))
        ($bad (Refused NonNegativeWeightCycle $bad))))))

; Receiver-side symbolic cyclic justification certificate verifier.
;   Certificate: (CyclicCert $rank-map $scale $pots $obligs $edges)
;   Each obligation: (Oblig $vid $rel $qs $clause $qrho)
;   Each edge:       (CEdge $u $body-idx $v $claimed-delta)
(= (cyclic-horn:rank-of $rmap $rel)
   (case (cyclic-horn:assoc $rel $rmap)
     (((Some $r) (Some $r))
      (None None))))

(= (cyclic-horn:check-premise-local $dta $rmap $head $qrho $b)
   (case $head
     (((Atom $hr $hargs)
        (case $b
          (((Atom $br $bargs)
             (if (not (cyclic-horn:dta-accepts-at $dta $qrho $b))
               (Refused PremiseNotAccepted $b $qrho)
               (case (cyclic-horn:rank-of $rmap $hr)
                 ((None (Refused MissingRank $hr))
                  ((Some $rh)
                    (case (cyclic-horn:rank-of $rmap $br)
                      ((None (Refused MissingRank $br))
                       ((Some $rb)
                         (if (< $rb $rh) Ok
                           (if (== $rb $rh)
                             (if (cyclic-horn:subbag (cyclic-horn:occ-atom $b) (cyclic-horn:occ-atom $head))
                               Ok
                               (Refused NonlinearBodyEqualRank $b $head))
                             (Refused RankIncreased $br $rb $hr $rh)))))))))))))))))

(= (cyclic-horn:check-premises-local $dta $rmap $head $qrho $bs)
   (if (== $bs ()) Ok
     (case (cyclic-horn:check-premise-local $dta $rmap $head $qrho (car-atom $bs))
       ((Ok (cyclic-horn:check-premises-local $dta $rmap $head $qrho (cdr-atom $bs)))
        ($bad $bad)))))

; Check that every variable in $vs is bound in $qrho to an inhabited DTA state.
(= (cyclic-horn:check-vars-inh $inh $qrho $vs)
   (if (== $vs ()) Ok
     (let $v (car-atom $vs)
       (case (cyclic-horn:assoc $v $qrho)
         ((None (Refused UnboundObligVar $v))
          ((Some $q)
            (if (cyclic-horn:mem $q $inh)
              (cyclic-horn:check-vars-inh $inh $qrho (cdr-atom $vs))
              (Refused UninhabitedObligState $v $q))))))))

(= (cyclic-horn:check-obligs-acc $dta $inh $prog $rmap $pots $obligs $seen-vids)
   (if (== $obligs ()) Ok
     (case (car-atom $obligs)
       (((Oblig $vid $rel $qs (Clause $hd $body) $qrho)
          (if (cyclic-horn:mem $vid $seen-vids)
            (Refused DuplicateObligationVertex $vid)
            (case (cyclic-horn:assoc $vid $pots)
              ((None (Refused MissingPotential $vid))
               ((Some $pv)
                 (if (not (cyclic-horn:natural $pv))
                   (Refused (if (cyclic-horn:whole $pv) NegativePotential PotentialNotWhole) $vid $pv)
                   (if (not (cyclic-horn:mem (Clause $hd $body) $prog))
                     (Refused ClauseNotInProgram (Clause $hd $body))
                     (if (not (cyclic-horn:nodup (cyclic-horn:occ-atom $hd)))
                       (Refused NonlinearHead $vid $hd)
                       (case (cyclic-horn:check-vars-inh $inh $qrho (cyclic-horn:clause-vars (Clause $hd $body)))
                         ((Ok
                            (case $hd
                              (((Atom $hr $hargs)
                                 (if (not (== $hr $rel))
                                   (Refused HeadRelMismatch $vid $hr $rel)
                                   (if (not (== (cyclic-horn:dta-eval-list $dta $qrho $hargs) (Some $qs)))
                                     (Refused BadStateMap $vid $qs (cyclic-horn:dta-eval-list $dta $qrho $hargs))
                                     (case (cyclic-horn:check-premises-local $dta $rmap $hd $qrho $body)
                                       ((Ok (cyclic-horn:check-obligs-acc $dta $inh $prog $rmap $pots
                                              (cdr-atom $obligs) (cons-atom $vid $seen-vids)))
                                        ($bad $bad)))))))))
                          ($bad $bad)))))))))))
        ($other (MalformedEvidence ExpectedOblig $other))))))

(= (cyclic-horn:check-obligs $dta $prog $rmap $obligs)
   (cyclic-horn:check-obligs-acc $dta (cyclic-horn:inhabited-states $dta) $prog $rmap () $obligs ()))

(= (cyclic-horn:find-oblig $vid $obligs)
   (if (== $obligs ()) None
     (case (car-atom $obligs)
       (((Oblig $id $rel $qs $cl $qrho)
          (if (== $id $vid) (Some (Oblig $id $rel $qs $cl $qrho))
            (cyclic-horn:find-oblig $vid (cdr-atom $obligs))))
        ($other (cyclic-horn:find-oblig $vid (cdr-atom $obligs)))))))

; Independently recompute each edge's true symbolic delta = nsym(body[i]) - nsym(head),
; verify equal rank, verify target relation & state tuple match premise, and check potential decrease.
(= (cyclic-horn:check-cedges $dta $obligs $rmap $scale $pots $cedges)
   (if (== $cedges ()) Ok
     (case (car-atom $cedges)
       (((CEdge $u $bidx $v $claimed-delta)
          (case (cyclic-horn:find-oblig $u $obligs)
            ((None (Refused UnknownObligationVertex $u))
             ((Some (Oblig $uid $urel $uqs (Clause $uhd $ubody) $uqrho))
               (if (or (< $bidx 0) (>= $bidx (size-atom $ubody)))
                 (Refused BadPremiseIndex $u $bidx)
                 (let* (($b (index-atom $ubody $bidx))
                        ($true-delta (- (cyclic-horn:nsym-atom $b) (cyclic-horn:nsym-atom $uhd))))
                   (if (not (== $true-delta $claimed-delta))
                     (Refused WrongWeightDelta $u $v $claimed-delta $true-delta)
                     (case $b
                       (((Atom $br $bargs)
                          (case (cyclic-horn:rank-of $rmap $urel)
                            ((None (Refused MissingRank $urel))
                             ((Some $rh)
                               (case (cyclic-horn:rank-of $rmap $br)
                                 ((None (Refused MissingRank $br))
                                  ((Some $rb)
                                    (if (not (== $rb $rh))
                                      (Refused BackLinkNotEqualRank $u $bidx $br $rb $urel $rh)
                                      (case (cyclic-horn:find-oblig $v $obligs)
                                        ((None (Refused UnknownObligationVertex $v))
                                         ((Some (Oblig $vid $vrel $vqs $vcl $vqrho))
                                           (if (not (== $vrel $br))
                                             (Refused BackLinkRelMismatch $u $bidx $v $vrel $br)
                                             (if (not (== (cyclic-horn:dta-eval-list $dta $uqrho $bargs) (Some $vqs)))
                                               (Refused BackLinkStateMismatch $u $bidx $v $vqs
                                                 (cyclic-horn:dta-eval-list $dta $uqrho $bargs))
                                               (case (cyclic-horn:check-pot-edges $scale $pots ((WEdge $u $v $true-delta)))
                                                 ((Ok (cyclic-horn:check-cedges $dta $obligs $rmap $scale $pots (cdr-atom $cedges)))
                                                  ($bad $bad)))))))))))))))))))))))))
        ($other (MalformedEvidence ExpectedCEdge $other))))))

; ---------------- Exact Decidable Ground Coverage & Back-Link Coverage Engine

; Pattern terms extended with (Wild $q) representing ANY ground term of DTA state $q.
(= (cyclic-horn:wilds $qs)
   (if (== $qs ()) ()
     (cons-atom (Wild (car-atom $qs)) (cyclic-horn:wilds (cdr-atom $qs)))))

(= (cyclic-horn:pat-eval (DTA $ss $cm $fm $rm) $qrho $p)
   (case $p
     (((Wild $q) (Some $q))
      ((Const $c) (cyclic-horn:assoc $c $cm))
      ((Var $x) (cyclic-horn:assoc $x $qrho))
      ((App $f $args)
        (case (cyclic-horn:pat-eval-list (DTA $ss $cm $fm $rm) $qrho $args)
          (((Some $qs) (cyclic-horn:assoc (cyclic-horn:pair $f $qs) $fm))
           (None None))))
      ($other None))))

(= (cyclic-horn:pat-eval-list $dta $qrho $ps)
   (if (== $ps ()) (Some ())
     (case (cyclic-horn:pat-eval $dta $qrho (car-atom $ps))
       (((Some $q)
          (case (cyclic-horn:pat-eval-list $dta $qrho (cdr-atom $ps))
            (((Some $qs) (Some (cons-atom $q $qs)))
             (None None))))
        (None None)))))

(= (cyclic-horn:is-wild-or-var $p)
   (case $p
     (((Wild $q) True)
      ((Var $x) True)
      ($other False))))

(= (cyclic-horn:any-row-inspects-head $rows)
   (if (== $rows ()) False
     (case (car-atom $rows)
       (((PatRow $ps $qr)
          (if (not (cyclic-horn:is-wild-or-var (car-atom $ps)))
            True
            (cyclic-horn:any-row-inspects-head (cdr-atom $rows))))))))

(= (cyclic-horn:filter-rows-const $dta $c $qc $rows)
   (if (== $rows ()) ()
     (let $rest (cyclic-horn:filter-rows-const $dta $c $qc (cdr-atom $rows))
       (case (car-atom $rows)
         (((PatRow $ps $qr)
            (let $p0 (car-atom $ps)
              (case $p0
                (((Const $c2) (if (== $c $c2) (cons-atom (PatRow (cdr-atom $ps) $qr) $rest) $rest))
                 ((Var $x)
                   (if (== (cyclic-horn:assoc $x $qr) (Some $qc))
                     (cons-atom (PatRow (cdr-atom $ps) $qr) $rest)
                     $rest))
                 ((Wild $q)
                   (if (== $q $qc)
                     (cons-atom (PatRow (cdr-atom $ps) $qr) $rest)
                     $rest))
                 ($other $rest))))))))))

(= (cyclic-horn:filter-rows-app $dta $f $fqs $qf $rows)
   (if (== $rows ()) ()
     (let $rest (cyclic-horn:filter-rows-app $dta $f $fqs $qf (cdr-atom $rows))
       (case (car-atom $rows)
         (((PatRow $ps $qr)
            (let $p0 (car-atom $ps)
              (case $p0
                (((App $f2 $pargs)
                   (if (and (== $f $f2)
                            (and (== (size-atom $pargs) (size-atom $fqs))
                                 (== (cyclic-horn:pat-eval-list $dta $qr $pargs) (Some $fqs))))
                     (cons-atom (PatRow (cyclic-horn:append $pargs (cdr-atom $ps)) $qr) $rest)
                     $rest))
                 ((Var $x)
                   (if (== (cyclic-horn:assoc $x $qr) (Some $qf))
                     (cons-atom (PatRow (cyclic-horn:append (cyclic-horn:wilds $fqs) (cdr-atom $ps)) $qr) $rest)
                     $rest))
                 ((Wild $q)
                   (if (== $q $qf)
                     (cons-atom (PatRow (cyclic-horn:append (cyclic-horn:wilds $fqs) (cdr-atom $ps)) $qr) $rest)
                     $rest))
                 ($other $rest))))))))))

(= (cyclic-horn:filter-rows-any-state $q $rows)
   (if (== $rows ()) ()
     (let $rest (cyclic-horn:filter-rows-any-state $q (cdr-atom $rows))
       (case (car-atom $rows)
         (((PatRow $ps $qr)
            (case (car-atom $ps)
              (((Var $x)
                 (if (== (cyclic-horn:assoc $x $qr) (Some $q))
                   (cons-atom (PatRow (cdr-atom $ps) $qr) $rest)
                   $rest))
               ((Wild $q2)
                 (if (== $q2 $q)
                   (cons-atom (PatRow (cdr-atom $ps) $qr) $rest)
                   $rest))
               ($other $rest)))))))))

(= (cyclic-horn:check-split-consts $dta $inh $tqrho $q $cm $tail-t $rows)
   (if (== $cm ()) Ok
     (let* (($entry (car-atom $cm))
            ($c (index-atom $entry 0))
            ($qc (index-atom $entry 1)))
       (if (== $qc $q)
         (case (cyclic-horn:check-tuple-cover $dta $inh $tqrho (cons-atom (Const $c) $tail-t) $rows)
           ((Ok (cyclic-horn:check-split-consts $dta $inh $tqrho $q (cdr-atom $cm) $tail-t $rows))
            ($bad $bad)))
         (cyclic-horn:check-split-consts $dta $inh $tqrho $q (cdr-atom $cm) $tail-t $rows)))))

(= (cyclic-horn:check-split-funs $dta $inh $tqrho $q $fm $tail-t $rows)
   (if (== $fm ()) Ok
     (let* (($entry (car-atom $fm))
            ($key (index-atom $entry 0))
            ($f (index-atom $key 0))
            ($fqs (index-atom $key 1))
            ($qf (index-atom $entry 1)))
       (if (and (== $qf $q) (cyclic-horn:all-mem $fqs $inh))
         (case (cyclic-horn:check-tuple-cover $dta $inh $tqrho
                 (cons-atom (App $f (cyclic-horn:wilds $fqs)) $tail-t) $rows)
           ((Ok (cyclic-horn:check-split-funs $dta $inh $tqrho $q (cdr-atom $fm) $tail-t $rows))
            ($bad $bad)))
         (cyclic-horn:check-split-funs $dta $inh $tqrho $q (cdr-atom $fm) $tail-t $rows)))))

(= (cyclic-horn:check-tuple-cover $dta $inh $tqrho $targets $rows)
   (if (== $rows ())
     (Uncovered $targets)
     (if (== $targets ())
       Ok
       (let* (($t0 (car-atom $targets))
              ($tail-t (cdr-atom $targets)))
         (case $t0
           (((Const $c)
              (case (cyclic-horn:pat-eval $dta $tqrho $t0)
                (((Some $qc)
                   (cyclic-horn:check-tuple-cover $dta $inh $tqrho $tail-t
                     (cyclic-horn:filter-rows-const $dta $c $qc $rows)))
                 (None (Uncovered $targets)))))
            ((App $f $targs)
              (case (cyclic-horn:pat-eval-list $dta $tqrho $targs)
                (((Some $fqs)
                   (case (cyclic-horn:pat-eval $dta $tqrho $t0)
                     (((Some $qf)
                        (cyclic-horn:check-tuple-cover $dta $inh $tqrho
                          (cyclic-horn:append $targs $tail-t)
                          (cyclic-horn:filter-rows-app $dta $f $fqs $qf $rows)))
                      (None (Uncovered $targets)))))
                 (None (Uncovered $targets)))))
            ((Wild $q)
              (if (not (cyclic-horn:any-row-inspects-head $rows))
                (cyclic-horn:check-tuple-cover $dta $inh $tqrho $tail-t
                  (cyclic-horn:filter-rows-any-state $q $rows))
                (case $dta
                  (((DTA $ss $cm $fm $rm)
                     (case (cyclic-horn:check-split-consts $dta $inh $tqrho $q $cm $tail-t $rows)
                       ((Ok (cyclic-horn:check-split-funs $dta $inh $tqrho $q $fm $tail-t $rows))
                        ($bad $bad))))))))
            ((Var $x)
              (case (cyclic-horn:assoc $x $tqrho)
                (((Some $q)
                   (cyclic-horn:check-tuple-cover $dta $inh $tqrho (cons-atom (Wild $q) $tail-t) $rows))
                 (None (Uncovered $targets)))))))))))

; Collect all PatRows from obligations matching (rel, qs).
(= (cyclic-horn:rows-for-tuple $rel $qs $obligs)
   (if (== $obligs ()) ()
     (let $rest (cyclic-horn:rows-for-tuple $rel $qs (cdr-atom $obligs))
       (case (car-atom $obligs)
         (((Oblig $vid $r $oqs (Clause (Atom $hr $hargs) $body) $qr)
            (if (and (== $r $rel) (== $oqs $qs))
              (cons-atom (PatRow $hargs $qr) $rest)
              $rest))
          ($other $rest))))))

; Check CyclicCert.cover: EVERY accepted inhabited (rel, qs) in DTA rel-map must be covered.
(= (cyclic-horn:check-cover-relmap $dta $inh $obligs $rm)
   (if (== $rm ()) Ok
     (let* (($entry (car-atom $rm))
            ($key (index-atom $entry 0))
            ($val (index-atom $entry 1))
            ($rel (index-atom $key 0))
            ($qs (index-atom $key 1)))
       (if (and (== $val True) (cyclic-horn:all-mem $qs $inh))
         (let $rows (cyclic-horn:rows-for-tuple $rel $qs $obligs)
           (case (cyclic-horn:check-tuple-cover $dta $inh () (cyclic-horn:wilds $qs) $rows)
             ((Ok (cyclic-horn:check-cover-relmap $dta $inh $obligs (cdr-atom $rm)))
              ($unc (Refused UncoveredAcceptedTuple $rel $qs $unc)))))
         (cyclic-horn:check-cover-relmap $dta $inh $obligs (cdr-atom $rm))))))

(= (cyclic-horn:check-cover (DTA $ss $cm $fm $rm) $inh $obligs)
   (cyclic-horn:check-cover-relmap (DTA $ss $cm $fm $rm) $inh $obligs $rm))

; Collect PatRows of all back-link target obligations reachable from (u, bidx).
(= (cyclic-horn:target-rows-for-premise $u $bidx $obligs $cedges)
   (if (== $cedges ()) ()
     (let $rest (cyclic-horn:target-rows-for-premise $u $bidx $obligs (cdr-atom $cedges))
       (case (car-atom $cedges)
         (((CEdge $eu $eb $ev $ed)
            (if (and (== $eu $u) (== $eb $bidx))
              (case (cyclic-horn:find-oblig $ev $obligs)
                (((Some (Oblig $vid $vr $vqs (Clause (Atom $vhr $vhargs) $vbody) $vqr))
                   (cons-atom (PatRow $vhargs $vqr) $rest))
                 (None $rest)))
              $rest))
          ($other $rest))))))

; Check CyclicCert.backLink_cover for every equal-rank premise of obligation $u.
(= (cyclic-horn:check-oblig-backlinks $dta $inh $rmap $obligs $cedges $uid $urel $uqrho $body $bidx)
   (if (== $body ()) Ok
     (case (car-atom $body)
       (((Atom $br $bargs)
          (let* (($rh (case (cyclic-horn:rank-of $rmap $urel) (((Some $x) $x) (None -1))))
                 ($rb (case (cyclic-horn:rank-of $rmap $br) (((Some $x) $x) (None -2)))))
            (if (== $rb $rh)
              (let $trows (cyclic-horn:target-rows-for-premise $uid $bidx $obligs $cedges)
                (if (== $trows ())
                  (Refused MissingBackLinkEdge $uid $bidx (Atom $br $bargs))
                  (case (cyclic-horn:check-tuple-cover $dta $inh $uqrho $bargs $trows)
                    ((Ok (cyclic-horn:check-oblig-backlinks $dta $inh $rmap $obligs $cedges
                           $uid $urel $uqrho (cdr-atom $body) (+ $bidx 1)))
                     ($unc (Refused UncoveredBackLinkPremise $uid $bidx (Atom $br $bargs) $unc))))))
              (cyclic-horn:check-oblig-backlinks $dta $inh $rmap $obligs $cedges
                $uid $urel $uqrho (cdr-atom $body) (+ $bidx 1)))))))))

(= (cyclic-horn:check-all-backlinks $dta $inh $rmap $all-obligs $cedges $rem-obligs)
   (if (== $rem-obligs ()) Ok
     (case (car-atom $rem-obligs)
       (((Oblig $uid $urel $uqs (Clause $uhd $ubody) $uqrho)
          (case (cyclic-horn:check-oblig-backlinks $dta $inh $rmap $all-obligs $cedges
                  $uid $urel $uqrho $ubody 0)
            ((Ok (cyclic-horn:check-all-backlinks $dta $inh $rmap $all-obligs $cedges (cdr-atom $rem-obligs)))
             ($bad $bad))))))))

(= (cyclic-horn:verify-cyclic-cert $dta $prog $cert)
   (if (pattern:closed $cert) (cyclic-horn:verify-cyclic-at $dta $prog $cert)
     (Refused EvidenceNotClosed)))

(= (cyclic-horn:verify-cyclic-at $dta $prog $cert)
   (case $cert
     (((CyclicCert $rmap $scale $pots $obligs $cedges)
        (if (or (== $scale 0) (not (cyclic-horn:natural $scale)))
          (Refused (if (cyclic-horn:whole $scale) NonPositiveScale ScaleNotWhole) $scale)
          (case (cyclic-horn:verify-closed $dta $prog)
            (((VerifiedSuccess ClosedUnder $ns $np)
               (let $inh (cyclic-horn:inhabited-states $dta)
                 (case (cyclic-horn:check-obligs-acc $dta $inh $prog $rmap $pots $obligs ())
                   ((Ok
                      (case (cyclic-horn:check-cedges $dta $obligs $rmap $scale $pots $cedges)
                        ((Ok
                           (case (cyclic-horn:check-cover $dta $inh $obligs)
                             ((Ok
                                (case (cyclic-horn:check-all-backlinks $dta $inh $rmap $obligs $cedges $obligs)
                                  ((Ok (VerifiedSuccess CyclicCertChecked (size-atom $obligs) (size-atom $cedges) $scale))
                                   ($bad $bad))))
                              ($bad $bad))))
                         ($bad $bad))))
                    ($bad $bad)))))
             ($bad $bad)))))
      ($other (MalformedEvidence ExpectedCyclicCert $other)))))

; Constructive ground derivation extraction using a verified CyclicCert.
; Matches ground atom against the obligations, builds the recursive subderivations,
; and returns a finite Deriv tree (verified independently with verify-deriv).
(= (cyclic-horn:extract-subs $prog $obligs $g $bs $fuel)
   (if (== $bs ()) (Some ())
     (case (cyclic-horn:extract-deriv-fuel $prog $obligs (cyclic-horn:subst-atom $g (car-atom $bs)) $fuel)
       (((Some $d)
          (case (cyclic-horn:extract-subs $prog $obligs $g (cdr-atom $bs) $fuel)
            (((Some $ds) (Some (cons-atom $d $ds)))
             (None None))))
        (None None)))))

(= (cyclic-horn:try-obligs $prog $all-obligs $rem-obligs $goal $fuel)
   (if (== $rem-obligs ()) None
     (case (car-atom $rem-obligs)
       (((Oblig $vid $rel $qs (Clause $hd $body) $qrho)
          (let $g (cyclic-horn:match-atom $hd $goal)
            (if (== $g Fail)
              (cyclic-horn:try-obligs $prog $all-obligs (cdr-atom $rem-obligs) $goal $fuel)
              (case (cyclic-horn:extract-subs $prog $all-obligs $g $body (- $fuel 1))
                (((Some $subs) (Some (Deriv (Clause $hd $body) $g $subs)))
                 (None (cyclic-horn:try-obligs $prog $all-obligs (cdr-atom $rem-obligs) $goal $fuel)))))))
        ($other (cyclic-horn:try-obligs $prog $all-obligs (cdr-atom $rem-obligs) $goal $fuel))))))

(= (cyclic-horn:extract-deriv-fuel $prog $obligs $goal $fuel)
   (if (cyclic-horn:spent $fuel) None
     (cyclic-horn:try-obligs $prog $obligs $obligs $goal $fuel)))

(= (cyclic-horn:extract-and-verify $dta $prog $cert $goal $fuel)
   (case (cyclic-horn:verify-cyclic-cert $dta $prog $cert)
     (((VerifiedSuccess CyclicCertChecked $nv $ne $sc)
        (case $cert
          (((CyclicCert $rmap $scale $pots $obligs $cedges)
             (case (cyclic-horn:extract-deriv-fuel $prog $obligs $goal $fuel)
               (((Some $deriv)
                  (case (cyclic-horn:verify-deriv $prog $goal $deriv)
                    (((VerifiedSuccess DerivChecked $g $h $sz)
                       (VerifiedSuccess ExtractedAndChecked $g $h $sz $deriv))
                     ($bad $bad))))
                (None (ExhaustedBudget DerivationExtraction $goal $fuel))))))))
      ($bad $bad))))

; ----------------------------------------- parametric generators (OscFamily k, etc.)

(= (cyclic-horn:iter-s $n $t)
   (if (<= $n 0) $t (App s ((cyclic-horn:iter-s (- $n 1) $t)))))

(= (cyclic-horn:num $n) (cyclic-horn:iter-s $n (Const z)))

; OscFamily(k) for k >= 1:
;   p0(z).
;   p0(s^{k+1}(x)) :- p1(s^{2k+1}(x)).      (delta = +k)
;   p1(s^{2k+1}(x)) :- p0(x).               (delta = -(2k+1))
(= (cyclic-horn:osc-prog $k)
   ((Clause (Atom p0 ((Const z))) ())
    (Clause (Atom p0 ((cyclic-horn:iter-s (+ $k 1) (Var x))))
            ((Atom p1 ((cyclic-horn:iter-s (+ (* 2 $k) 1) (Var x))))))
    (Clause (Atom p1 ((cyclic-horn:iter-s (+ (* 2 $k) 1) (Var x))))
            ((Atom p0 ((Var x)))))))

(= (cyclic-horn:osc-step-state $k $q)
   (if (< (+ $q 1) (+ (* 3 $k) 2)) (+ $q 1) (+ (* 2 $k) 1)))

(= (cyclic-horn:osc-fun-map $k $i $limit)
   (if (>= $i $limit) ()
     (cons-atom ((s ($i)) (cyclic-horn:osc-step-state $k $i))
       (cyclic-horn:osc-fun-map $k (+ $i 1) $limit))))

(= (cyclic-horn:range $i $limit)
   (if (>= $i $limit) ()
     (cons-atom $i (cyclic-horn:range (+ $i 1) $limit))))

(= (cyclic-horn:mod $a $b)
   (if (< $a $b) $a (cyclic-horn:mod (- $a $b) $b)))

(= (cyclic-horn:osc-rel-map $k $i $limit)
   (if (>= $i $limit) ()
     (cons-atom ((p0 ($i)) (== (cyclic-horn:mod $i (+ $k 1)) 0))
       (cons-atom ((p1 ($i)) (== $i (+ (* 2 $k) 1)))
         (cyclic-horn:osc-rel-map $k (+ $i 1) $limit)))))

(= (cyclic-horn:osc-dta $k)
   (let $nstates (+ (* 3 $k) 2)
     (DTA (cyclic-horn:range 0 $nstates)
          ((z 0))
          (cyclic-horn:osc-fun-map $k 0 $nstates)
          (cyclic-horn:osc-rel-map $k 0 $nstates))))

; Uniform 7-vertex CyclicCert for OscFamily(k) (k >= 1), constant rank 0, scale 1.
(= (cyclic-horn:osc-cert $k)
   (let* (($c0 (Clause (Atom p0 ((Const z))) ()))
          ($c1 (Clause (Atom p0 ((cyclic-horn:iter-s (+ $k 1) (Var x))))
                       ((Atom p1 ((cyclic-horn:iter-s (+ (* 2 $k) 1) (Var x)))))))
          ($c2 (Clause (Atom p1 ((cyclic-horn:iter-s (+ (* 2 $k) 1) (Var x))))
                       ((Atom p0 ((Var x))))))
          ($q0 0)
          ($qmid (+ $k 1))
          ($qhi (+ (* 2 $k) 2))
          ($qp1 (+ (* 2 $k) 1))
          ($obligs
            ((Oblig p0Zero p0 ($q0) $c0 ())
             (Oblig p0One  p0 ($qmid) $c1 ((x $q0)))
             (Oblig p0Two  p0 ($qhi) $c1 ((x $qmid)))
             (Oblig p0Hi   p0 ($qhi) $c1 ((x $qhi)))
             (Oblig p1Zero p1 ($qp1) $c2 ((x $q0)))
             (Oblig p1One  p1 ($qp1) $c2 ((x $qmid)))
             (Oblig p1Hi   p1 ($qp1) $c2 ((x $qhi)))))
          ($d1 $k)
          ($d2 (- 0 (+ (* 2 $k) 1)))
          ($cedges
            ((CEdge p0One  0 p1Zero $d1)
             (CEdge p0Two  0 p1One  $d1)
             (CEdge p0Hi   0 p1Hi   $d1)
             (CEdge p1Zero 0 p0Zero $d2)
             (CEdge p1One  0 p0One  $d2)
             (CEdge p1Hi   0 p0Two  $d2)
             (CEdge p1Hi   0 p0Hi   $d2)))
          ($pots
            ((p0Zero (+ $k 1)) (p0One (+ $k 1)) (p0Two (+ $k 1)) (p0Hi (+ $k 1))
             (p1Zero 0) (p1One 0) (p1Hi 0))))
     (CyclicCert ((p0 0) (p1 0)) 1 $pots $obligs $cedges)))

(= (cyclic-horn:osc-query $k $n)
   (Atom p0 ((cyclic-horn:num (* (+ $k 1) $n)))))

; Workload where graph sharing loses: wide unique-leaf Horn DAG/tree of width W
; where every distinct predicate p_i has its own unique fact and zero reuse.
(= (cyclic-horn:wide-prog $i $w)
   (if (>= $i $w) ()
     (cons-atom (Clause (Atom (P $i) ((Const z))) ())
       (cyclic-horn:wide-prog (+ $i 1) $w))))

(= (cyclic-horn:wide-obligs $i $w)
   (if (>= $i $w) ()
     (cons-atom (Oblig (V $i) (P $i) (0) (Clause (Atom (P $i) ((Const z))) ()) ())
       (cyclic-horn:wide-obligs (+ $i 1) $w))))

(= (cyclic-horn:wide-rmap $i $w)
   (if (>= $i $w) ()
     (cons-atom ((P $i) 0) (cyclic-horn:wide-rmap (+ $i 1) $w))))

(= (cyclic-horn:wide-rel-map $i $w)
   (if (>= $i $w) ()
     (cons-atom (((P $i) (0)) True) (cyclic-horn:wide-rel-map (+ $i 1) $w))))

(= (cyclic-horn:wide-pots $i $w)
   (if (>= $i $w) ()
     (cons-atom ((V $i) 0) (cyclic-horn:wide-pots (+ $i 1) $w))))

(= (cyclic-horn:wide-dta $w)
   (DTA (0) ((z 0)) () (cyclic-horn:wide-rel-map 0 $w)))

(= (cyclic-horn:wide-cert $w)
   (CyclicCert (cyclic-horn:wide-rmap 0 $w) 1 (cyclic-horn:wide-pots 0 $w)
     (cyclic-horn:wide-obligs 0 $w) ()))
