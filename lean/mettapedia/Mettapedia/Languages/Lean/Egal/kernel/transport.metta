; Lean's proofs carried into the kernel.
;
; (TransportTheorem C (binder ..) P) and (TransportProof C PROOF) come from
; the transport export (artifacts/lean-declarations/transport/proofs.metta).
; A transported theorem states what the reading's cited lemma states: a type
; is any set, a term lies in its type, a hypothesis is the proof value of its
; proposition, and then 0 :e P.  Its proof is Lean's term, translated: an
; abstraction is a binder of the context, and the kernel's prover makes only
; the side conditions the term leaves to definition.  A theorem whose
; statement or proof applies a quotient primitive at a level this reading does
; not interpret (TransportOutsideProfile C PART WHY) is not translated; where a
; library theorem states the same, it is cited instead (TrFoundation).
;
;   (tr:claim C)      the kernel proposition C states, or None
;   (tr:prove E C)    the kernel theorem of (tr:claim C), or (Untranslated C WHY)
;   (tr:prove-with E C PROOF)
;                     the same, translating PROOF in place of Lean's (a control: a
;                     proof of another statement must be refused)

; The export keeps the proofs inside terms, (by p), for the way back to Lean.  This reading
; is of sets, where a proof is 0 whatever its term: each is read as (proof).
(= (tr:erase-proofs $ep_t)
   (if (== (get-metatype $ep_t) Expression)
       (if (== $ep_t ()) ()
           (if (== (car-atom $ep_t) by) (proof) (tr:erase-proofs-list $ep_t)))
       $ep_t))
(= (tr:erase-proofs-list $el_xs)
   (if (== $el_xs ()) () (cons-atom (tr:erase-proofs (car-atom $el_xs)) (tr:erase-proofs-list (cdr-atom $el_xs)))))
(= (tr:stated $c)
   (let $found (collapse (match &self (TransportTheorem $c $bs $P) (Stated $bs $P)))
     (if (== $found ()) None
         (case (car-atom $found)
           (((Stated $bs0 $P0)
             (let* (($bs1 (tr:erase-proofs $bs0)) ($P1 (tr:erase-proofs $P0))
                    ($bs2 (tr:read-binders $bs1)) ($P2 (norm-term $P1)))
               (Stated $bs2 $P2))))))))
; A statement is read as a value is (tr:value): matchers at their bodies.
(= (tr:read-binders $rb_bs)
   (if (== $rb_bs ()) ()
       (let* (($rb_b (tr:read-binder (car-atom $rb_bs))) ($rb_rest (tr:read-binders (cdr-atom $rb_bs))))
         (cons-atom $rb_b $rb_rest))))
(= (tr:read-binder $rd_b)
   (case $rd_b
     (((hyp $rd_h $rd_Q) (let $rd_Q1 (norm-term $rd_Q) (hyp $rd_h $rd_Q1)))
      ((term $rd_v $rd_T) (let $rd_T1 (norm-term $rd_T) (term $rd_v $rd_T1)))
      ($rd_other $rd_other))))
(= (tr:proof-of $c)
   (let $found (collapse (match &self (TransportProof $c $p) $p))
     (if (== $found ()) None (tr:erase-proofs (car-atom $found)))))
(= (tr:zero) (Tm.named (egal:id "Empty")))

; The claim: binders outermost first; ENV the term variables, innermost first.
(= (tr:claim $c)
   (case (tr:stated $c)
     (((Stated $bs $P) (tr:claim-levels (tr:levels-of $c) $bs $P ()))
      ($other None))))
; The faithful reading: each level parameter of the theorem, in Lean's order, is a
; natural number; then the binders.
(= (tr:levels-of $c)
   (let $found (collapse (match &self (TransportLevels $c $ls) $ls))
     (if (== $found ()) () (car-atom $found))))
(= (tr:nat-p $t) (Tm.app (Tm.named (egal:id "nat_p")) $t))
(= (tr:claim-levels $ls $bs $P $env)
   (if (== $ls ()) (tr:claim-over $bs $P $env)
       (Tm.all (Tp.base 0)
         (Tm.imp (tr:nat-p (Tm.db 0))
                 (tr:claim-levels (cdr-atom $ls) $bs $P (cons-atom (car-atom $ls) $env))))))
; A binder's type: a type of Type l is a member of Sort (l + 1), of Sort l a member of
; Sort l; a term lies in its type.
(= (tr:binder-type $b)
   (case $b
     (((type $v $l) (univ-of $l))
      ((sort $v $l) (sort-of $l))
      ((term $v $T) $T))))
; A binder's type in the kernel: Type l is LeanUniv l, Sort l is LeanSort l.
(= (tr:wire-type $D $env)
   (case $D
     (((univ-of $l) (Tm.app (wire:named "LeanUniv") (wire:level (lvl $l) $env)))
      ((sort-of $l) (Tm.app (wire:named "LeanSort") (wire:level (lvl $l) $env)))
      ($_ (tr:wire $D $env)))))
(= (tr:claim-over $bs $P $env)
   (if (== $bs ()) (typ:member (tr:zero) (tr:wire $P $env))
       (let $rest (cdr-atom $bs)
         (case (car-atom $bs)
           (((hyp $h $Q)
             (Tm.imp (typ:member (tr:zero) (tr:wire $Q $env))
                     (tr:claim-over (tr:proof-for-all $rest $h) (csubst $P (($h (proof)))) $env)))
            ($b
             (let $v (car-atom (cdr-atom $b))
               (Tm.all (Tp.base 0)
                 (Tm.imp (typ:member (Tm.db 0) (mgt:shift (tr:wire-type (tr:binder-type $b) $env) 1 0))
                         (tr:claim-over $rest $P (cons-atom $v $env)))))))))))
; A hypothesis's value is 0: the binders after it see (proof) for it.
(= (tr:proof-for-all $bs $h)
   (if (== $bs ()) ()
       (let $rest (tr:proof-for-all (cdr-atom $bs) $h)
         (case (car-atom $bs)
           (((term $v $T) (cons-atom (term $v (csubst $T (($h (proof))))) $rest))
            ((hyp $g $Q) (cons-atom (hyp $g (csubst $Q (($h (proof))))) $rest))
            ($b (cons-atom $b $rest)))))))

; The proof translated.  Each binder of the statement takes one abstraction of
; the proof; SENV names the statement's variables and PENV the proof's (the
; two may name one variable differently).  Then the body is proved, and the
; theorem is closed over the context.
(= (tr:prove $E $c) (tr:prove-with $E $c (tr:proof-of $c)))
(= (tr:prove-with $E $c $proof)
   (let $outside (collapse (match &self (TransportOutsideProfile $c $part $why) ($part $why)))
     (if (not (== $outside ())) (Untranslated $c (outside-profile (car-atom $outside)))
         (case (tr:stated $c)
           (((Stated $bs $P)
             (if (== $proof None) (Untranslated $c no-proof)
                 (tr:translate-levels $E (mg:empty-context) (tr:levels-of $c) $bs $P $proof () ((hyps)) ())))
            ($other (Untranslated $c no-statement)))))))
; Each level parameter: a variable of the logic and the hypothesis that it is a natural
; number; Lean's proof has no abstraction for it.
(= (tr:translate-levels $E $ctx $ls $bs $P $proof $senv $penv $kinds)
   (if (== $ls ()) (tr:translate-binders $E $ctx $bs $P $proof $senv $penv $kinds)
       (case (mg:try-term-binder (eq:theory $E) $ctx (Tp.base 0))
         (((Error $c $w) (Untranslated level-binder $w))
          ($c1 (case (mg:try-proof-binder (eq:theory $E) $c1 (tr:nat-p (Tm.db 0)))
                 (((Error $c2 $w2) (Untranslated level-binder $w2))
                  ($c2 (tr:translate-levels $E $c2 (cdr-atom $ls) $bs $P $proof
                         (cons-atom (car-atom $ls) $senv) (cons-atom (car-atom $ls) $penv) (cons-atom V $kinds))))))))))
(= (tr:translate-binders $E $ctx $bs $P $proof $senv $penv $kinds)
   (if (== $bs ()) (tr:closed $E $kinds (tr:translate $E $ctx $penv (tr:renamed $P $senv $penv) $proof))
       (case $proof
         (((plam $x $T $body)
           (let $rest (cdr-atom $bs)
             (case (car-atom $bs)
               (((type $v $l) (tr:bind-term $E $ctx (tr:renamed (tr:binder-type (car-atom $bs)) $senv $penv) $rest $P $body (cons-atom $v $senv) (cons-atom $x $penv) $kinds))
                ((sort $v $l) (tr:bind-term $E $ctx (tr:renamed (tr:binder-type (car-atom $bs)) $senv $penv) $rest $P $body (cons-atom $v $senv) (cons-atom $x $penv) $kinds))
                ((term $v $D) (tr:bind-term $E $ctx (tr:renamed $D $senv $penv) $rest $P $body (cons-atom $v $senv) (cons-atom $x $penv) $kinds))
                ((hyp $h $Q)
                 (case (mg:try-proof-binder (eq:theory $E) $ctx (typ:member (tr:zero) (tr:wire (tr:renamed $Q $senv $penv) $penv)))
                   (((Error $call $why) (Untranslated binder $why))
                    ($c1 (tr:translate-binders $E $c1 (tr:proof-for-all $rest $h) (csubst $P (($h (proof)))) $body $senv
                           (tr:with-hyp $penv $x (length-of (mg:hypotheses $ctx))) (cons-atom H $kinds))))))))))
          ($other
           (case (tr:eta $proof (car-atom $bs))
             (((Eta $x $applied) (tr:translate-binders $E $ctx $bs $P (plam $x none $applied) $senv $penv $kinds))
              ($none (Untranslated binders $other)))))))))
; A proof shorter than its statement (Lean's term eta-reduced): the binder is
; taken, and the proof is applied to it, a variable as a term, a hypothesis as
; a proof.
(= (tr:eta $proof $b)
   (let $arg (case $b (((hyp $h $Q) (Arg $h (phyp $h ())))
                       ((type $v $l) (Arg $v (var $v)))
                       ((sort $v $l) (Arg $v (var $v)))
                       ((term $v $D) (Arg $v (var $v)))))
     (case ($arg $proof)
       ((((Arg $x $a) (pcite $c $args)) (Eta $x (pcite $c (tr:snoc $args $a))))
        (((Arg $x $a) (pctor $c $args)) (Eta $x (pctor $c (tr:snoc $args $a))))
        (((Arg $x $a) (prec $c $args)) (Eta $x (prec $c (tr:snoc $args $a))))
        (((Arg $x $a) (pquot $c $args)) (Eta $x (pquot $c (tr:snoc $args $a))))
        (((Arg $x $a) (phyp $h $args)) (Eta $x (phyp $h (tr:snoc $args $a))))
        (((Arg $x $a) (pproj $S $i $of $args)) (Eta $x (pproj $S $i $of (tr:snoc $args $a))))
        ($o None)))))
(= (tr:snoc $xs $a) (if (== $xs ()) (cons-atom $a ()) (cons-atom (car-atom $xs) (tr:snoc (cdr-atom $xs) $a))))
; A term variable: a binder of the logic, and (where D is not None) the
; hypothesis that it lies in D.  D is in the proof's names.
(= (tr:bind-term $E $ctx $D $rest $P $body $senv $penv $kinds)
   (case (mg:try-term-binder (eq:theory $E) $ctx (Tp.base 0))
     (((Error $call $why) (Untranslated binder $why))
      ($c1 (if (== $D None) (tr:translate-binders $E $c1 $rest $P $body $senv $penv (cons-atom T $kinds))
               (case (mg:try-proof-binder (eq:theory $E) $c1 (typ:member (Tm.db 0) (mgt:shift (tr:wire-type $D (cdr-atom $penv)) 1 0)))
                 (((Error $call2 $why2) (Untranslated binder $why2))
                  ($c2 (tr:translate-binders $E $c2 $rest $P $body $senv $penv (cons-atom V $kinds))))))))))
; The statement's variables under the proof's names.
(= (tr:renamed $P $senv $penv)
   (if (== $senv ()) $P
       (let $s (car-atom $senv)
         (let $p (car-atom $penv)
           (tr:renamed (if (== $s $p) $P (csubst $P (($s (var $p))))) (cdr-atom $senv) (cdr-atom $penv))))))
; The proof's names: ENV lists the variables of the logic, innermost first, as the
; kernel numbers them; its last entry, (hyps (X O) ..), keeps for each proof variable X
; how many hypotheses come before the one the translation uses for it, newest first: a
; hypothesis of the statement (no variable of the logic stands for it), or for a
; variable an abstraction binds, its membership, then the fact of 0 its body is given.
(= (tr:with-hyp $env $x $o)
   (if (== $env ()) ()
       (let $first (car-atom $env)
         (if (== (cdr-atom $env) ())
             (if (tr:is-kept-hyps $first) (cons-atom (cons-atom hyps (cons-atom ($x $o) (cdr-atom $first))) ()) $env)
             (cons-atom $first (tr:with-hyp (cdr-atom $env) $x $o))))))
(= (tr:is-kept-hyps $e)
   (if (== (get-metatype $e) Expression) (if (== $e ()) False (== (car-atom $e) hyps)) False))
(= (tr:hyps-kept $env)
   (if (== $env ()) ()
       (if (== (cdr-atom $env) ())
           (let $last (car-atom $env) (if (tr:is-kept-hyps $last) (cdr-atom $last) ()))
           (tr:hyps-kept (cdr-atom $env)))))
; The theorem closed over the context in the order of the statement's
; binders, innermost first: a hypothesis is discharged; a term variable has
; its membership discharged and is generalized; a type is generalized.  So it
; states what the claim states.
(= (tr:closed $E $kinds $theorem)
   (case $theorem
     (((Untranslated $a $b) (Untranslated $a $b))
      ($thm (tr:close-kinds $thm $kinds)))))
(= (tr:close-kinds $thm $kinds)
   (if (== $kinds ()) $thm
       (let $next (case (car-atom $kinds)
                    ((H (mg:try-proof-lam $thm))
                     (T (mg:try-term-lam $thm))
                     (V (case (mg:try-proof-lam $thm)
                          (((Error $c $w) (Error $c $w))
                           ($t1 (mg:try-term-lam $t1)))))))
         (case $next
           (((Error $c $w) (Untranslated closing $w))
            ($t (tr:close-kinds $t (cdr-atom $kinds))))))))
; The body.  A goal is a kernel proposition 0 :e T in CTX; the proof's terms
; are in ENV's names.  A proof goal is translated from Lean's term, node by node:
; the kernel's prover makes only the side conditions the term leaves to
; definition (that a term lies in its type, a constructor's premises, a
; canonical form), never a proof goal by itself, so that a theorem translated is
; Lean's proof translated.  Every result is restated as its goal.
(= (tr:translate $E $ctx $env $P $proof)
   (tr:translate-goal $E $ctx $env (typ:member (tr:zero) (tr:wire $P $env)) $proof))
(= (tr:translate-goal $E $ctx $env $goal $proof)
   (let $by-term (tr:translate-by-term $E $ctx $env $goal $proof)
     (case $by-term
       (((Untranslated restate $at)
         (if (== $at $goal) (tr:translate-eta $E $ctx $env $goal $proof $by-term) $by-term))
        ($other $by-term)))))
; Lean's eta: a proof that takes one more argument (a theorem, a constructor, a
; recursor or a hypothesis given fewer arguments than it takes) is the
; abstraction of its application, fun x => p x.  Where it is not restated as a
; product it stands against, it is translated so; the new argument is a proof
; where the product's domain is a proposition, a term otherwise.
(= (tr:translate-eta $E $ctx $env $goal $proof $failed)
   (case (tr:product-parts $E $ctx (tr:goal-type $goal))
     (((Parts $A $F $B)
       (let $x (eta (tr:length $env))
         (case (tr:eta-applied $proof (if (== (tr:prop-of $E $ctx $A) None) (var $x) (phyp $x ())))
           ((None $failed)
            ($applied (tr:translate-lam $E $ctx $env $goal $x $applied))))))
      ($other $failed))))
; A type's product: as written, by its head's definition (Not p is p -> False), or as
; its value; tr:translate-lam opens the goal the same way.
(= (tr:product-parts $E $ctx $T)
   (let $direct (tr:pi-parts (mgt:beta $T))
     (if (== $direct None)
         (let $open (typ:unfold-head $T)
           (if (== $open None)
               (tr:pi-parts (mgt:beta (conv:result $T (conv:run $E $ctx (Cv.strong (egal:evaluator)) $T))))
               (tr:pi-parts (mgt:beta $open))))
         $direct)))
(= (tr:eta-applied $proof $arg)
   (case $proof
     (((pcite $c $args) (pcite $c (append-lists $args ($arg))))
      ((pctor $c $args) (pctor $c (append-lists $args ($arg))))
      ((prec $r $args) (prec $r (append-lists $args ($arg))))
      ((phyp $h $args) (phyp $h (append-lists $args ($arg))))
      ($other None))))
(= (tr:length $l) (if (== $l ()) 0 (+ 1 (tr:length (cdr-atom $l)))))
(= (tr:translate-by-term $E $ctx $env $goal $proof)
   (case $proof
     (((plam $x $T $body) (tr:translate-lam $E $ctx $env $goal $x $body))
      ((phave $fact $by $body) (tr:translate-have $E $ctx $env $goal $fact $by $body))
      ((phyp $h $args) (tr:translate-hyp $E $ctx $env $goal $h $args))
      ((pcite propext $args) (tr:translate-propext $E $ctx $env $goal $args))
      ((pcite $c $args) (tr:translate-cite $E $ctx $env $goal $c $args))
      ((pctor $c $args) (tr:translate-proof-ok $E $ctx $env $goal $c $args))
      ((prec Eq.rec $args) (tr:translate-eq-rec $E $ctx $env $goal $args))
      ((prec $r $args) (tr:translate-proof-ok $E $ctx $env $goal $r $args))
      ((pproj $S $i $x $args) (tr:translate-proj $E $ctx $env $goal $S $i $x $args))
      ($other (Untranslated (tr:head-of $proof) $goal)))))
; The projection of a structure's proof field (LeanProofProjection F S ctor i
; np): the reader's theorem for Lean's projection F (proved from S's
; elimination and the field's guard), at S's parameters, read from the
; value's type, and at the value; further arguments apply it as a hypothesis
; is applied.
(= (tr:translate-proj $E $ctx $env $goal $S $i $x $args)
   (let $found (collapse (match &self (LeanProofProjection $f $S $c $i $np) (Proj $f $np)))
     (if (== $found ()) (tr:translate-data-proj $E $ctx $env $goal $S $i $x $args)
         (case (car-atom $found)
           (((Proj $f $np)
             (case (mg:try-known-in (eq:theory $E) $ctx (egal:id (format-args "{}_proof" ((egal $f)))))
               (((Error $c1 $w1) (Untranslated (no-proof-projection $f) $w1))
                ($thm
                  (let $v (tr:wire (tr:value $x) $env)
                    (case (typ:infer $E $ctx () $v)
                      ((None (Untranslated (untyped-value $S) $goal))
                       ((Typed $T $typed)
                        (case (tr:apply-steps $thm (tr:param-steps $E $ctx (tr:last-n (tr:type-args $T ()) $np)))
                          (((Error $c2 $w2) (Untranslated proj-params $w2))
                           ($t1 (case (tr:apply-steps $t1 ((T $v) (P $typed)))
                                  (((Error $c3 $w3) (Untranslated proj-value $w3))
                                   ($t2 (case (tr:hyp-apply $E $ctx $env $t2 $args)
                                          (((Untranslated $a $b) (Untranslated $a $b))
                                           ($t3 (tr:as-goal $E $ctx $t3 $goal)))))))))))))))))))))))
; The arguments of a type that is a family applied to them, in order.
(= (tr:type-args $T $acc)
   (case $T (((Tm.app $F $a) (tr:type-args $F (cons-atom $a $acc))) ($other $acc))))
(= (tr:last-n $xs $n)
   (if (== $n 0) () (if (== (length-of $xs) $n) $xs (tr:last-n (cdr-atom $xs) $n))))
(= (tr:term-steps $xs) (if (== $xs ()) () (cons-atom (T (car-atom $xs)) (tr:term-steps (cdr-atom $xs)))))
(= (tr:head-of $p) (case $p ((($h $c $args) ($h $c)) ($other $other))))
; The value of an argument: a proof is 0, a term is itself.
(= (tr:is-proof $a)
   (case $a ((($h $x $y) (if (== $h phyp) True (if (== $h pcite) True (if (== $h pctor) True (if (== $h prec) True (== $h pquot))))))
             (($h $x $y $z) (if (== $h plam) True (if (== $h phave) True (== $h pproj))))
             (($h $x $y $z $w) (== $h pproj))
             ($other False))))
; A term is read as the reader reads it: a matcher's application is its case analysis.
(= (tr:value $a) (if (tr:is-proof $a) (proof) (norm-term $a)))
(= (tr:values $args) (if (== $args ()) () (cons-atom (tr:value (car-atom $args)) (tr:values (cdr-atom $args)))))
(= (tr:goal-type $goal) (case (typ:parts $goal) (((Member $z $T) $T) ($other None))))

; An abstraction against a product Pi A F: x is a variable lying in A; the
; body is translated against F's body; the theorem is discharged and
; generalized, and Pi_0_In gives 0 :e Pi A F.
(= (tr:pi-parts $T)
   (case $T
     (((Tm.app (Tm.app (Tm.named $pi) $A) (Tm.lam $ty $B))
       (if (== $pi (egal:id "Pi")) (Parts $A (Tm.lam $ty $B) $B) None))
      ($other None))))
(= (tr:translate-lam $E $ctx $env $goal $x $body)
   (case (tr:pi-parts (mgt:beta (tr:goal-type $goal)))
     (((Parts $A $F $B)
       (case (mg:try-term-binder (eq:theory $E) $ctx (Tp.base 0))
         (((Error $c $w) (Untranslated lam-binder $w))
          ($c1 (case (mg:try-proof-binder (eq:theory $E) $c1 (typ:member (Tm.db 0) (mgt:shift $A 1 0)))
                 (((Error $c $w) (Untranslated lam-hyp $w))
                  ($c2 (let $inner (tr:translate-under $E $c2 (tr:with-hyp (cons-atom $x $env) $x (length-of (mg:hypotheses $c1)))
                                                        (mgt:shift $A 1 0) (typ:member (tr:zero) $B) $body)
                         (case $inner
                           (((Untranslated $a $b) (Untranslated $a $b))
                            ($thm (tr:pi-intro $E $ctx $A $F $thm $goal))))))))))))
      ($other (tr:translate-lam-opened $E $ctx $env $goal $x $body)))))
(= (tr:pi-intro $E $ctx $A $F $thm $goal)
   (case (mg:try-proof-lam $thm)
     (((Error $c $w) (Untranslated discharge $w))
      ($t1 (case (mg:try-term-lam $t1)
             (((Error $c $w) (Untranslated generalize $w))
              ($t2 (let $pi (mg:known-in (eq:theory $E) $ctx (egal:id "Pi_0_In"))
                     (case (tr:apply-steps $pi ((T $A) (T $F) (P $t2)))
                       (((Error $c $w) (Untranslated pi-0-in $w))
                        ($p3 (tr:as-goal $E $ctx $p3 $goal))))))))))))
; A theorem restated as the goal, where the kernel finds them convertible, or,
; for two memberships of one element, where the two types have one value under
; the rules of the reading (beta of a set function among them): the equation
; of each type with that value is the kernel's, and the theorem is carried
; along it (typ:retype-inside).
(= (tr:as-goal $E $ctx $thm $goal)
   (let $restated (collapse (mg:exact (eq:theory $E) $ctx $goal $thm))
     (if (== $restated ()) (tr:as-goal-by-value $E $ctx $thm $goal) (car-atom $restated))))
(= (tr:as-goal-by-value $E $ctx $thm $goal)
   (case ((typ:parts (mgt:beta (mg:proposition $thm))) (typ:parts (mgt:beta $goal)))
     ((((Member $z1 $T1) (Member $z $T))
       (if (== $z1 $z)
           (let $r (typ:retype-inside $E $ctx $z $T1 $T $thm)
             (if (== $r None) (tr:as-goal-in-guard $E $ctx $thm $goal $T) $r))
           (Untranslated restate $goal)))
      ($other (Untranslated restate $goal)))))
; A goal 0 :e {z :e 1 | z :e P}, the guard of a proof field (Lean_ProofField P,
; unfolded): the theorem restated as 0 :e P, and Lean_ProofField_intro.
(= (tr:as-goal-in-guard $E $ctx $thm $goal $T)
   (case $T
     (((Tm.app (Tm.app (Tm.named $sep) $one) (Tm.lam $ty $body))
       (if (and (== $sep (egal:id "Sep")) (== $one (wire:literal 1)))
           (case (typ:parts $body)
             (((Member (Tm.db 0) $P)
               (let $p (mgt:beta (Tm.app (Tm.lam $ty $P) (tr:zero)))
                 (case (tr:as-goal $E $ctx $thm (typ:member (tr:zero) $p))
                   (((Untranslated $a $b) (Untranslated restate $goal))
                    ($in (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Lean_ProofField_intro"))
                                               ((T $p) (P $in)))
                           (((Error $c $w) (Untranslated restate $goal))
                            ($guarded (let $r (collapse (mg:exact (eq:theory $E) $ctx $goal $guarded))
                                        (if (== $r ()) (Untranslated restate $goal) (car-atom $r)))))))))))
              ($no (Untranslated restate $goal))))
           (Untranslated restate $goal)))
      ($other (Untranslated restate $goal)))))
; A hypothesis of the statement is no variable of the logic: H applied has no reading as a
; term, and only the hypothesis itself is tried.
(= (tr:translate-hyp $E $ctx $env $goal $h $args)
   (if (== (tr:position $h $env 0) None)
       (tr:translate-proof-hyp-named $E $ctx $env $goal $h $args)
       (let* (($t (tr:wire (apv (var $h) (tr:values $args)) $env)) ($T (tr:goal-type $goal))
              ($typed (typ:prove $E $ctx () (typ:member $t $T))))
         (if (== $typed None)
             (tr:translate-proof-hyp-named $E $ctx $env $goal $h $args)
             (tr:zero-in $E $ctx $t $T $typed $goal)))))
; Lean names the hypothesis it uses, and that one is tried first; only if it is refused are
; all the context's hypotheses tried (any hypothesis the kernel accepts proves the goal).
(= (tr:translate-proof-hyp-named $E $ctx $env $goal $h $args)
   (let* (($n (length-of (mg:hypotheses $ctx))) ($p (tr:hyp-index $E $ctx $env $h $n)))
     (if (== $p None) (tr:translate-proof-hyp $E $ctx $env $goal $args 0 $n ())
         (case (tr:hyp-at $E $ctx $env $goal $args $p)
           ((None (tr:translate-proof-hyp $E $ctx $env $goal $args 0 $n ()))
            ($ok $ok))))))
; Where the hypothesis Lean names stands among the context's N, numbered from the innermost:
; ENV's last entry keeps how many hypotheses come before it.
(= (tr:hyp-index $E $ctx $env $h $n) (tr:kept-hyp-index (tr:hyps-kept $env) $h $n))
(= (tr:kept-hyp-index $known $h $n)
   (if (== $known ()) None
       (case (car-atom $known)
         ((($x $o) (if (== $x $h) (- (- $n 1) $o) (tr:kept-hyp-index (cdr-atom $known) $h $n)))
          ($other None)))))
(= (tr:hyp-at $E $ctx $env $goal $args $i)
   (case (tr:hyp-apply $E $ctx $env (mg:hyp (eq:theory $E) $ctx $i) $args)
     (((Untranslated $a $b) None)
      ($done (case (tr:as-goal-opened $E $ctx $done $goal)
               (((Untranslated $a2 $b2) None)
                ($ok $ok)))))))
(= (tr:position $x $l $i)
   (if (== $l ()) None (if (== (car-atom $l) $x) $i (tr:position $x (cdr-atom $l) (+ $i 1)))))
; A hypothesis that is a proof (its value 0) of a product of propositions,
; applied to arguments: each argument instantiates it by Pi_0_ap, a term typed
; by the prover, a proof translated as its goal.  Each hypothesis is tried in turn,
; and the kernel accepts only one whose instance is the goal (any one is as good,
; every proof is 0).
(= (tr:translate-proof-hyp $E $ctx $env $goal $args $i $n $tried)
   (if (>= $i $n) (Untranslated hypothesis (Refused (Goal (egal:text $goal)) (Arguments $args) (Tried $tried)))
       (case (tr:hyp-apply $E $ctx $env (mg:hyp (eq:theory $E) $ctx $i) $args)
         (((Untranslated $a $b)
           (tr:translate-proof-hyp $E $ctx $env $goal $args (+ $i 1) $n (cons-atom (At $i $a $b) $tried)))
          ($done (case (tr:as-goal-opened $E $ctx $done $goal)
                   (((Untranslated $a $b)
                     (tr:translate-proof-hyp $E $ctx $env $goal $args (+ $i 1) $n
                       (cons-atom (At $i applied (egal:text (mgt:beta (mg:proposition $done)))) $tried)))
                    ($ok $ok))))))))
(= (tr:hyp-apply $E $ctx $env $thm $args)
   (let $doomed (tr:doomed-any $args)
     (if (not (== $doomed None)) $doomed (tr:hyp-apply-each $E $ctx $env $thm $args))))
(= (tr:hyp-apply-each $E $ctx $env $thm $args)
   (if (== $args ()) $thm
       (case (tr:pi-parts (mgt:beta (tr:goal-type (mgt:beta (mg:proposition $thm)))))
         (((Parts $A $F $B)
           (let* (($a (car-atom $args))
                  ($v (tr:wire (tr:value $a) $env))
                  ($in (typ:member $v $A))
                  ($by (if (tr:is-proof $a) (tr:translate-goal $E $ctx $env $in $a) (typ:prove $E $ctx () $in))))
             (case $by
               (((Untranslated $x $y) (Untranslated $x $y))
                (None (Untranslated hypothesis-argument $in))
                ($hv (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Pi_0_ap")) ((T $A) (T $F) (P $thm) (T $v) (P $hv)))
                       (((Error $c $w) (Untranslated pi-0-ap $w))
                        ($next (tr:hyp-apply $E $ctx $env $next (cdr-atom $args))))))))))
          ($other (tr:hyp-apply-opened $E $ctx $env $thm $args))))))
; The proof, 0, in T; restated as its goal, a guard opened first where T is one (the proof
; field of a subtype lies in its guard; the goal states the proposition).
(= (tr:zero-in $E $ctx $t $T $typed $goal)
   (let $prop (tr:prop-of $E $ctx $T)
     (if (== $prop None) (Untranslated not-a-proposition $goal)
         (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Lean_prop_0_of")) ((T $T) (P $prop) (T $t) (P $typed)))
           (((Error $c $w) (Untranslated prop-0-of $w))
            ($a4 (tr:as-goal-opened $E $ctx $a4 $goal)))))))

; A theorem applied to arguments: its transported theorem, kept once.
(= (tr:translate-cite $E $ctx $env $goal $c $args)
   (case (tr:theorem-name $E $c)
     (((Untranslated $a $b) (Untranslated (cites $c) $a))
      ($name (tr:known-at $E $ctx $env $goal (mg:known-in (eq:theory $E) $ctx $name) $args)))))
; A constructor or a recursor of a proposition, read as Lean states its type:
; the family's lemma that 0 lies there (Lean_F_C_proof_ok, Lean_F_rec_proof_ok),
; instantiated at the arguments in Lean's order.
(= (tr:translate-proof-ok $E $ctx $env $goal $c $args)
   (case (mg:try-known-in (eq:theory $E) $ctx (egal:id (format-args "{}_proof_ok" ((egal $c)))))
     (((Error $x $w) (Untranslated (no-proof-ok $c) $goal))
      ($thm (tr:known-at $E $ctx $env $goal $thm $args)))))
; A known instantiated at the arguments, then restated as the goal.
(= (tr:known-at $E $ctx $env $goal $thm $args)
   (let $doomed (if (== (tr:doomed-any $args) None) None (tr:doomed $env (mgt:beta (mg:proposition $thm)) $args))
     (if (not (== $doomed None)) $doomed
         (case (tr:instantiate $E $ctx $env $thm $args)
           (((Untranslated $a $b) (Untranslated $a $b))
            ($done (tr:as-goal $E $ctx $done $goal)))))))
; The arguments a known certainly translates as proofs, read from its statement as
; tr:instantiate fills it (only where some argument cites a theorem kept untranslated):
; one citing such a theorem fails wherever it stands, so the known fails at once, for
; that reason, before the arguments ahead of it are translated.
(= (tr:doomed $env $p $args)
   (if (== $args ()) None
       (let* (($a (car-atom $args)) ($rest (cdr-atom $args)))
         (case $p
           (((Tm.all $T $body)
             (let $v (tr:value-at $T $a $env)
               (case $v
                 (((Untranslated $u $w) None)
                  ($val (tr:doomed-after $env (mgt:beta (mgt:inst $body $val)) $body $a $val $rest))))))
            ((Tm.imp $premise $more) (tr:doomed-or (tr:doomed-proof $a) $env (mgt:beta $more) $rest))
            ($other (tr:doomed-any $args)))))))
(= (tr:doomed-after $env $p $body $a $val $rest)
   (case $p
     (((Tm.imp $premise $more)
       (if (and (tr:types-bound $body) (tr:types-value $premise $val))
           (tr:doomed-or (tr:doomed-proof $a) $env (mgt:beta $more) $rest)
           (if (== $premise (tr:nat-p $val)) (tr:doomed $env (mgt:beta $more) $rest) (tr:doomed $env $p $rest))))
      ($other (tr:doomed $env $p $rest)))))
(= (tr:doomed-or $d $env $p $rest) (if (== $d None) (tr:doomed $env $p $rest) $d))
; Arguments applied as a hypothesis is applied: each proof among them is translated.
(= (tr:doomed-any $args)
   (if (== $args ()) None
       (let $d (tr:doomed-proof (car-atom $args)) (if (== $d None) (tr:doomed-any (cdr-atom $args)) $d))))
(= (tr:doomed-proof $a) (if (tr:is-proof $a) (tr:cites-untranslated $a) None))
(= (tr:cites-untranslated $a)
   (case $a
     (((pcite $c $args)
       (if (== $c propext) None
           (if (== (collapse (match &self (TrFoundation $c $lib) $lib)) ())
               (let $left (collapse (match &self (TrUntranslated $c $why $at) $why))
                 (if (== $left ()) None (Untranslated (cites $c) (car-atom $left))))
               None)))
      ($other None))))
; Each argument fills the next quantifier: its value is the term (a proof's
; is 0).  A premise that types the value just given (a membership of it) is
; proved by translating the argument when it is a proof, by the prover when it
; is a term; any other premise is filled by the next argument.
(= (tr:instantiate $E $ctx $env $thm $args)
   (if (== $args ()) $thm
       (let* (($a (car-atom $args)) ($rest (cdr-atom $args)) ($p (mgt:beta (mg:proposition $thm))))
         (case $p
           (((Tm.all $T $body)
             (let $v (tr:value-at $T $a $env)
               (case $v
                 (((Untranslated $u $w) $v)
                  ($val (case (mg:try-term-app $thm $val)
                          (((Error $c $w) (Untranslated instantiate (Refused (With (egal:text $val)) (At (egal:text $p)) (Why $w))))
                           ($t1 (tr:premise-of $E $ctx $env $t1 $a $val $rest (tr:types-bound $body))))))))))
            ((Tm.imp $premise $more) (tr:premise-by $E $ctx $env $thm $premise $a $rest))
            ; more arguments than quantifiers: the conclusion is a product (a motive that is a
            ; function of a proof), applied to the rest
            ($other (tr:hyp-apply $E $ctx $env $thm $args)))))))
; The value given to a quantifier: the argument's value, or, for a quantifier
; over functions of sets, Lean's abstraction read as one function of sets per
; binder (a statement over every function need not state their domains).
(= (tr:value-at $T $a $env)
   (case $a
     (((level $L) (wire:level $L $env))
      ($_ (tr:value-at-term $T $a $env)))))
(= (tr:value-at-term $T $a $env)
   (case $T
     (((Tp.arr $A $B)
       (case $a
         (((lam $x $Tx $body)
           (let $inner (tr:value-at $B $body (cons-atom $x $env))
             (case $inner (((Untranslated $u $w) $inner) ($b (Tm.lam (Tp.base 0) $b))))))
          ($other (Untranslated function-argument $a)))))
      ($other (tr:wire (tr:value $a) $env)))))
;; Whether the quantifier's first premise types its own variable (x :e T), read on the
;; statement before the value is put in: a proof's value 0 must not take a premise about
;; 0 that is the next argument's (an index t given as a proof, the major premise after it).
(= (tr:types-bound $body)
   (case $body
     (((Tm.imp $premise $more) (case (typ:parts $premise) (((Member $z $X) (== $z (Tm.db 0))) ($o False))))
      ($o False))))
(= (tr:premise-of $E $ctx $env $thm $a $val $rest $typed)
   (case (mgt:beta (mg:proposition $thm))
     (((Tm.imp $premise $more)
       (if (and $typed (tr:types-value $premise $val))
           (tr:premise-by $E $ctx $env $thm $premise $a $rest)
           (if (== $premise (tr:nat-p $val))
               (case (tr:prove-nat $E $ctx $val)
                 ((None (Untranslated level-premise (egal:text $premise)))
                  ($pn (case (mg:try-proof-app $thm $pn)
                         (((Error $c $w) (Untranslated level-premise $w))
                          ($t1 (tr:instantiate $E $ctx $env $t1 $rest)))))))
               (tr:instantiate $E $ctx $env $thm $rest))))
      ($other (tr:instantiate $E $ctx $env $thm $rest)))))
(= (tr:types-value $premise $v)
   (case (typ:parts $premise) (((Member $z $T) (== $z $v)) ($other False))))
(= (tr:premise-by $E $ctx $env $thm $premise $a $rest)
   (let $pf (if (tr:is-proof $a) (tr:translate-goal $E $ctx $env (tr:as-membership-of-zero $premise) $a)
                (let $by (typ:prove $E $ctx () $premise) (if (== $by None) (tr:prove-canonical $E $ctx $premise) $by)))
     (case $pf
       (((Untranslated $x $y) (Untranslated $x $y))
        ($q (case (mg:try-proof-app $thm (tr:as-premise $E $ctx $q $premise))
              (((Error $c $w) (Untranslated premise $w))
               ($t1 (tr:instantiate $E $ctx $env $t1 $rest)))))))))
; A proof's premise reads x :e T with x its value 0.
(= (tr:as-membership-of-zero $premise) $premise)
(= (tr:as-premise $E $ctx $q $premise)
   (case (tr:as-goal $E $ctx $q $premise) (((Untranslated $a $b) $q) ($r $r))))

; Eq.rec: from m in motive a (refl) and h in a = b, motive b h.  The equation
; of h is the kernel's equality (LeanEq_sound); the motive is carried along it.
(= (tr:translate-eq-rec $E $ctx $env $goal $args)
   (if (< (length-of $args) 6) (Untranslated eq-rec-arguments $goal)
       (if (> (length-of $args) 6) (tr:translate-eq-rec-further $E $ctx $env $goal $args)
           (let* (($A (mgt:nth $args 0)) ($a (mgt:nth $args 1)) ($motive (mgt:nth $args 2))
                  ($m (mgt:nth $args 3)) ($b (mgt:nth $args 4)) ($h (mgt:nth $args 5)))
             (case $motive
               (((lam $x $T1 (lam $hx $T2 $body))
                 (case (tr:translate $E $ctx $env (app Eq ($A $a $b)) $h)
                   (((Untranslated $u $v) (Untranslated $u $v))
                    ($thm-h
                      (let* (($Mz (csubst $body (($hx (proof)))))
                             ($thm-m (tr:translate $E $ctx $env (csubst $Mz (($x $a))) $m)))
                        (case $thm-m
                          (((Untranslated $u $v) (Untranslated $u $v))
                           ($tm (tr:eq-transport $E $ctx $env $goal $A $a $b $x $Mz $thm-h $tm)))))))))
                ($other (Untranslated eq-rec-motive $goal))))))))
(= (tr:eq-transport $E $ctx $env $goal $A $a $b $x $Mz $thm-h $thm-m)
   (let* (($A1 (tr:wire $A $env)) ($a1 (tr:wire $a $env)) ($b1 (tr:wire $b $env)) ($z (tr:zero))
          ($sound (mg:known-in (eq:theory $E) $ctx (egal:id "LeanEq_sound"))))
     (case (tr:apply-steps $sound ((T $A1) (T $a1) (T $b1) (T $z) (P $thm-h)))
       (((Error $c $w) (Untranslated eq-sound $w))
        ($ab (let $motive (Tm.lam (Tp.base 0) (typ:member (tr:zero) (tr:wire $Mz (cons-atom $x $env))))
               (case (mg:try-convertible (eq:theory $E) $ctx (mg:proposition $thm-m) (mgt:beta (Tm.app $motive $a1)))
                 ((True (tr:as-goal $E $ctx (eq:mp $E $ctx $motive $b1 $a1 (eq:sym $E $ctx $a1 $b1 $ab) $thm-m) $goal))
                  ($other (Untranslated eq-rec-minor-form $goal))))))))))

; propext a b h: equivalent propositions are equal (Lean_propext_value), and
; then 0 :e Eq Prop a b (Lean_Eq_proof_of).
(= (tr:translate-propext $E $ctx $env $goal $args)
   (if (== (length-of $args) 3)
       (let* (($a (mgt:nth $args 0)) ($b (mgt:nth $args 1)) ($h (mgt:nth $args 2))
              ($iff (tr:translate $E $ctx $env (app Iff ($a $b)) $h)))
         (case $iff
           (((Untranslated $u $v) (Untranslated $u $v))
            ($thm-iff
              (let* (($a1 (tr:wire $a $env)) ($b1 (tr:wire $b $env)) ($prop (Tm.named (egal:id "LeanProp")))
                     ($ta (typ:prove $E $ctx () (typ:member $a1 $prop)))
                     ($tb (typ:prove $E $ctx () (typ:member $b1 $prop))))
                (if (or (== $ta None) (== $tb None)) (Untranslated propext-not-propositions $goal)
                    (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Lean_propext_value"))
                                          ((T $a1) (P $ta) (T $b1) (P $tb) (P $thm-iff)))
                      (((Error $c $w) (Untranslated propext $w))
                       ($eq (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Lean_Eq_proof_of")) ((T $prop) (T $a1) (T $b1) (P $eq)))
                              (((Error $c $w) (Untranslated propext-eq $w))
                               ($done (tr:as-goal $E $ctx $done $goal)))))))))))))
       (Untranslated propext-arguments $goal)))
; A known applied to terms (T t) and proofs (P p) in order.
(= (tr:apply-steps $thm $steps)
   (if (== $steps ()) $thm
       (let $next (case (car-atom $steps)
                    (((T $t) (mg:try-term-app $thm $t))
                     ((P $p) (mg:try-proof-app $thm $p))))
         (case $next
           (((Error $c $w) (Error $c $w))
            ($t1 (tr:apply-steps $t1 (cdr-atom $steps))))))))

; The transported theorem of C: translated once in a session, and the outcome kept, whether the
; theorem, published under a name of its own (TrTheorem C NAME), or the reason C is not translated
; (TrUntranslated C WHY AT).  Every later citation, and every run over the corpus, reads the kept outcome; the
; name is what a citation reads.
; A foundation (TrFoundation C LIB): Lean proves C from what the reading does
; not interpret at C's levels (its quotient axiom); the library's theorem LIB
; is cited instead, and only where it states exactly what C's claim states.
(TrFoundation funext Lean_funext)
(= (tr:theorem-name $E $c)
   (let $found (collapse (match &self (TrFoundation $c $lib) $lib))
     (if (== $found ()) (tr:theorem-name-transported $E $c) (tr:foundation $E $c (car-atom $found)))))
(= (tr:foundation $E $c $lib)
   (case (mg:try-known-in (eq:theory $E) (mg:empty-context) (egal:id $lib))
     (((Error $x $w) (Untranslated (no-foundation $c) $w))
      ($thm (if (== (mg:try-convertible (eq:theory $E) (mg:empty-context) (mg:proposition $thm) (tr:claim $c)) True)
                (egal:id $lib)
                (Untranslated (foundation-differs $c $lib) $lib))))))
(= (tr:theorem-name-transported $E $c)
   (let $kept (collapse (match &self (TrTheorem $c $name) $name))
     (if (not (== $kept ())) (car-atom $kept)
         (let $left (collapse (match &self (TrUntranslated $c $why $at) (Untranslated $why $at)))
           (if (not (== $left ())) (car-atom $left)
               (case (tr:prove $E $c)
                 (((Untranslated $a $b) (let $done (add-atom &self (TrUntranslated $c $a $b)) (Untranslated $a $b)))
                  ($t (case (tr:publish-merged (eq:theory $E) $t (format-args "Lean_{}_transported" ((egal $c))))
                        (((Untranslated $x $w) (let $done (add-atom &self (TrUntranslated $c $x $w)) (Untranslated $x $w)))
                         ($name (let $done (add-atom &self (TrTheorem $c $name)) $name))))))))))))
; The theorem published under its name.  Two Lean names have one Egal name only when they state
; one thing (EgalNames: a private copy of a lemma and the lemma), so where the name is published
; already, the theorem there states this claim: the readings merge and that theorem serves.
(= (tr:publish-merged $theory $t $name)
   (case (mg:try-publish $theory $t $name)
     (((Error $x $w)
       (case (mg:try-known-in $theory (mg:empty-context) $name)
         (((Error $x2 $w2) (Untranslated publish $w))
          ($known (if (== (mg:try-convertible $theory (mg:empty-context) (mg:proposition $known) (mg:proposition $t)) True)
                      $name
                      (Untranslated publish (taken-by-another-statement $name)))))))
      ($published $name))))

; Transport mode: the document's hand proofs of Lean's lemmas (LemmaProof),
; and the lemmas for the proofs inside definitions, which cite them (the
; rules' companions), are set aside, so that a transported theorem rests on
; Lean's proof alone.
(= (tr:enter)
   (let* (($hands (tr:hand-ids (collapse (match &self (LemmaProof $x) $x))))
          ($companions (collapse (match &self (ConvCompanion $n $c) (Companion $n $c))))
          ($names (append-lists $hands (tr:companion-names $companions)))
          ($a (tr:mark-all $names))
          ($rows (collapse (match &self (TypRules $key $declared) (Rules $key $declared))))
          ($b (tr:without-marked $rows))
          ($c (tr:drop-companions $companions)))
     (TrMode (hands (length-of $hands)) (companions (length-of $companions)))))
(= (tr:hand-ids $xs)
   (if (== $xs ()) ()
       (let* (($id (egal:id (format-args "{}_proof" ((car-atom $xs))))) ($rest (tr:hand-ids (cdr-atom $xs))))
         ; only the hand proofs this document holds: a name it lacks is not a mark
         (case $id (((Error $at $why) $rest) ($present (cons-atom $present $rest)))))))
(= (tr:companion-names $rows)
   (if (== $rows ()) ()
       (case (car-atom $rows) (((Companion $n $c) (cons-atom $c (tr:companion-names (cdr-atom $rows))))))))
(= (tr:mark-all $ids)
   (if (== $ids ()) done
       (let* (($id (car-atom $ids)) ($kept (add-atom &self (TrSetAside $id)))) (tr:mark-all (cdr-atom $ids)))))
(= (tr:marked $name) (not (== (collapse (match &self (TrSetAside $name) yes)) ())))
; Every declared list of lemmas, without the lemmas set aside.
(= (tr:without-marked $rows)
   (if (== $rows ()) done
       (case (car-atom $rows)
         (((Rules $key $declared)
           (let $kept (tr:unmarked $declared)
             (let $next (if (== $kept $declared) done
                            (let $gone (remove-atom &self (TypRules $key $declared)) (add-atom &self (TypRules $key $kept))))
               (tr:without-marked (cdr-atom $rows)))))))))
(= (tr:unmarked $names)
   (if (== $names ()) ()
       (let $rest (tr:unmarked (cdr-atom $names))
         (if (tr:marked (car-atom $names)) $rest (cons-atom (car-atom $names) $rest)))))
(= (tr:drop-companions $rows)
   (if (== $rows ()) done
       (case (car-atom $rows)
         (((Companion $n $c)
           (let $gone (remove-atom &self (ConvCompanion $n $c)) (tr:drop-companions (cdr-atom $rows))))))))



; A level is a natural number: 0, a successor, or a level variable whose hypothesis is in
; the context.
(= (tr:prove-nat $E $ctx $t)
   (case $t
     (((Tm.app (Tm.app (Tm.named $op) $A) $B)
       (if (== $op (egal:id "LeanLevelMax")) (tr:prove-nat-two $E $ctx "LeanLevelMax_nat" $A $B)
       (if (== $op (egal:id "LeanLevelIMax")) (tr:prove-nat-two $E $ctx "LeanLevelIMax_nat" $A $B)
           None)))
      ((Tm.app (Tm.named $s) $X)
       (if (== $s (egal:id "ordsucc"))
           (let $px (tr:prove-nat $E $ctx $X)
             (if (== $px None) None
                 (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "nat_ordsucc")) ((T $X) (P $px)))
                   (((Error $c $w) None) ($ok $ok)))))
           None))
      ((Tm.named $s)
       (if (== $s (egal:id "Empty")) (mg:known-in (eq:theory $E) $ctx (egal:id "nat_0")) None))
      ($other (tr:hyp-stating $E $ctx (tr:nat-p $t) 0 (length-of (mg:hypotheses $ctx)))))))
(= (tr:hyp-stating $E $ctx $P $i $n)
   (if (>= $i $n) None
       (let $h (mg:hyp (eq:theory $E) $ctx $i)
         (if (== (mgt:beta (mg:proposition $h)) $P) $h (tr:hyp-stating $E $ctx $P (+ $i 1) $n)))))

; A typing premise whose sort is written at a successor level (LeanSort (ordsucc l), from a
; theorem's Sort l binder at a successor level): proved in the canonical form the typing
; lemmas state (LeanUniv l; LeanProp at 0), then restated as written.
(= (tr:prove-canonical $E $ctx $premise)
   (let $canon (tr:canon-sorts $premise)
     (if (== $canon $premise) (Untranslated argument-type $premise)
         (let $by (typ:prove $E $ctx () $canon)
           (if (== $by None) (Untranslated argument-type $canon)
               (case (tr:as-goal $E $ctx $by $premise)
                 (((Untranslated $a $b) (Untranslated argument-type-restate $premise))
                  ($ok $ok))))))))
(= (tr:canon-sorts $t)
   (case $t
     (((Tm.app (Tm.named $s) $L)
       (if (== $s (egal:id "LeanSort"))
           (case $L
             (((Tm.app (Tm.named $o) $k) (if (== $o (egal:id "ordsucc")) (Tm.app (Tm.named (egal:id "LeanUniv")) $k) $t))
              ((Tm.named $z) (if (== $z (egal:id "Empty")) (Tm.named (egal:id "LeanProp")) $t))
              ($other $t)))
           (Tm.app (Tm.named $s) (tr:canon-sorts $L))))
      ((Tm.app $f $x) (Tm.app (tr:canon-sorts $f) (tr:canon-sorts $x)))
      ((Tm.lam $A $b) (Tm.lam $A (tr:canon-sorts $b)))
      ((Tm.all $A $b) (Tm.all $A (tr:canon-sorts $b)))
      ((Tm.imp $P $Q) (Tm.imp (tr:canon-sorts $P) (tr:canon-sorts $Q)))
      ($other $other))))

; A faithful theorem's parameters when the use gives no levels (a projection): for each type
; parameter, its level and that level's nat_p evidence, then the type and its universe
; membership, read from the context's hypothesis A :e LeanUniv L.
(= (tr:param-steps $E $ctx $As)
   (if (== $As ()) ()
       (let $A (car-atom $As)
         (case (tr:univ-hyp $E $ctx $A 0 (length-of (mg:hypotheses $ctx)))
           (((Univ $L $member)
             (let $nat (tr:prove-nat $E $ctx $L)
               (if (== $nat None) (tr:term-steps $As)
                   (cons-atom (T $L) (cons-atom (P $nat) (cons-atom (T $A) (cons-atom (P $member) (tr:param-steps $E $ctx (cdr-atom $As)))))))))
            ($none (cons-atom (T $A) (tr:param-steps $E $ctx (cdr-atom $As)))))))))
(= (tr:univ-hyp $E $ctx $A $i $n)
   (if (>= $i $n) None
       (let $h (mg:hyp (eq:theory $E) $ctx $i)
         (case (typ:parts (mgt:beta (mg:proposition $h)))
           (((Member $x (Tm.app (Tm.named $u) $L))
             (if (and (== $x $A) (== $u (egal:id "LeanUniv"))) (Univ $L $h) (tr:univ-hyp $E $ctx $A (+ $i 1) $n)))
            ($other (tr:univ-hyp $E $ctx $A (+ $i 1) $n)))))))

; A proof read out of a data structure (b.1, the hypothesis brecOn hands at a recursive field
; of below): x's type, evaluated by the rules (below at a constructor is a PProd), is the
; structure S at its parameters; the field's typing (S_field{i}_typed) puts the field in its
; type, a proposition, so 0 lies there.
(= (tr:translate-data-proj $E $ctx $env $goal $S $i $x $args)
   (let $v (tr:wire (tr:value $x) $env)
     (case (typ:infer $E $ctx () $v)
       ((None (Untranslated (untyped-value $S) $goal))
        ((Typed $T $typed)
         (let* (($T2 (conv:result $T (conv:run $E $ctx (Cv.strong (egal:evaluator)) $T)))
                ($typed2 (if (== $T2 $T) $typed (typ:retype-inside $E $ctx $v $T $T2 $typed))))
           (if (== $typed2 None) (Untranslated (data-proj-retype $S) $goal)
               (case (mg:try-known-in (eq:theory $E) $ctx (egal:id (format-args "{}_field{}_typed" ((egal $S) $i))))
                 (((Error $c $w) (Untranslated (no-field-typing $S $i) $goal))
                  ($lemma
                    (case (tr:apply-steps $lemma (append-lists (tr:term-steps (tr:type-args $T2 ())) ((T $v) (P $typed2))))
                      (((Error $c2 $w2) (Untranslated (data-proj $S $i) $w2))
                       ($ft (case (typ:parts (mg:proposition $ft))
                              (((Member $t $A) (tr:field-applied $E $ctx $env $goal $t $A $ft $args))
                               ($other (Untranslated (data-proj-field $S $i) $goal)))))))))))))))))

; Eq.rec whose motive is a product (a proof of a function type), applied to more: the first six
; at the motive's statement at b, then that proof applied to the rest.
(= (tr:translate-eq-rec-further $E $ctx $env $goal $args)
   (let* (($first (take-n $args 6)) ($more (drop-n $args 6)) ($motive (mgt:nth $args 2)) ($b (mgt:nth $args 4)))
     (case $motive
       (((lam $x $T1 (lam $hx $T2 $body))
         (let* (($Mb (csubst (csubst $body (($hx (proof)))) (($x $b))))
                ($g1 (typ:member (tr:zero) (tr:wire $Mb $env)))
                ($t1 (tr:translate-eq-rec $E $ctx $env $g1 $first)))
           (case $t1
             (((Untranslated $u $v) $t1)
              ($thm (case (tr:hyp-apply $E $ctx $env $thm $more)
                      (((Untranslated $u2 $v2) (Untranslated $u2 $v2))
                       ($t2 (tr:as-goal $E $ctx $t2 $goal)))))))))
        ($other (Untranslated eq-rec-motive $goal))))))

; A maximum of two levels is a level (max and imax).
(= (tr:prove-nat-two $E $ctx $lemma $A $B)
   (let* (($pa (tr:prove-nat $E $ctx $A)) ($pb (tr:prove-nat $E $ctx $B)))
     (if (or (== $pa None) (== $pb None)) None
         (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id $lemma)) ((T $A) (P $pa) (T $B) (P $pb)))
           (((Error $c $w) None) ($ok $ok))))))

; A hypothesis read one step further, as Lean's conversion reads it: a guard
; (x in {z :e 1 | z :e P}, a proof stored as a field) gives 0 :e P, and a type
; named by a definition (Not c) is the definition's body, only for a proof
; (its value 0) and only onto a product: below that are the sets themselves,
; which no argument applies.  None: no step left.
(= (tr:opened $op_E $op_ctx $op_thm)
   (case (typ:parts (mgt:beta (mg:proposition $op_thm)))
     (((Member $op_x $op_T)
       (let $op_by (tr:open-guard $op_E $op_ctx $op_thm $op_x $op_T)
         (if (== $op_by None)
             (let $op_def (if (== $op_x (tr:zero)) (tr:open-definition $op_E $op_ctx $op_thm $op_x $op_T) None)
               (if (== $op_def None) (tr:open-evaluated $op_E $op_ctx $op_thm $op_x $op_T) $op_def))
             $op_by)))
      ($op_other None))))
(= (tr:open-guard $og_E $og_ctx $og_thm $og_x $og_T)
   (case $og_T
     (((Tm.app (Tm.app (Tm.named $og_sep) $og_one) (Tm.lam $og_ty $og_body))
       (if (== $og_sep (egal:id "Sep"))
           (case (typ:parts $og_body)
             (((Member (Tm.db 0) $og_P)
               (let $og_p (mgt:beta (Tm.app (Tm.lam $og_ty $og_P) (tr:zero)))
                 (case (tr:apply-steps (mg:known-in (eq:theory $og_E) $og_ctx (egal:id "Lean_of_guard"))
                                       ((T $og_p) (T $og_x) (P $og_thm)))
                   (((Error $og_c $og_w) None) ($og_ok $og_ok)))))
              ($og_no None)))
           None))
      ($og_other None))))
(= (tr:open-definition $od_E $od_ctx $od_thm $od_x $od_T)
   (let $od_body (typ:unfold-head $od_T)
     (if (or (== $od_body None) (== (tr:pi-parts $od_body) None)) None
         (tr:stated-as $od_E $od_ctx (typ:member $od_x $od_body) $od_thm))))
(= (tr:as-goal-opened $ao_E $ao_ctx $ao_thm $ao_goal)
   (case (tr:as-goal $ao_E $ao_ctx $ao_thm $ao_goal)
     (((Untranslated $ao_a $ao_b)
       (let $ao_open (tr:guard-of $ao_E $ao_ctx $ao_thm)
         (if (== $ao_open None) (Untranslated $ao_a $ao_b)
             (tr:as-goal-opened $ao_E $ao_ctx $ao_open $ao_goal))))
      ($ao_ok $ao_ok))))
(= (tr:hyp-apply-opened $ha_E $ha_ctx $ha_env $ha_thm $ha_args)
   (let $ha_open (tr:opened $ha_E $ha_ctx $ha_thm)
     (if (== $ha_open None)
         (let $ha_head (tr:hyp-evaluated $ha_E $ha_ctx $ha_thm head)
           (if (== $ha_head None) (tr:hyp-apply-valued $ha_E $ha_ctx $ha_env $ha_thm $ha_args)
               (case (tr:hyp-apply $ha_E $ha_ctx $ha_env $ha_head $ha_args)
                 (((Untranslated $ha_a $ha_b) (tr:hyp-apply-valued $ha_E $ha_ctx $ha_env $ha_thm $ha_args))
                  ($ha_ok $ha_ok)))))
         (tr:hyp-apply $ha_E $ha_ctx $ha_env $ha_open $ha_args))))
; The hypothesis applied with its type's value inside its binders too.
(= (tr:hyp-apply-valued $hs_E $hs_ctx $hs_env $hs_thm $hs_args)
   (let $hs_valued (tr:hyp-evaluated $hs_E $hs_ctx $hs_thm strong)
     (if (== $hs_valued None)
         (Untranslated hypothesis-not-a-product (Refused (Proposition (egal:text (mg:proposition $hs_thm))) (Arguments $hs_args)))
         (tr:hyp-apply $hs_E $hs_ctx $hs_env $hs_valued $hs_args))))
; A hypothesis whose type is an application that computes to a product (a motive at its
; arguments, an induction hypothesis; noConfusionType, a recursor at a constructor):
; Lean's weak head normal form is the product; the hypothesis is retyped along the
; kernel's computation of it.  HOW is head (the type as far as its head, tr:head-product)
; or strong (its value inside its binders too).
(= (tr:hyp-evaluated $he_E $he_ctx $he_thm $he_how)
   (case (typ:parts (mgt:beta (mg:proposition $he_thm)))
     (((Member $he_z (Tm.app $he_f $he_x))
       (let* (($he_T (Tm.app $he_f $he_x))
              ($he_T2 (if (== $he_how head) (tr:head-product $he_E $he_ctx $he_T) (tr:strong-value $he_E $he_ctx $he_T))))
         (if (== $he_T2 None) None
             (if (== (tr:pi-parts $he_T2) None) None
                 (typ:retype-inside $he_E $he_ctx $he_z $he_T $he_T2 $he_thm)))))
      ($he_other None))))
; A type as far as its head, as Lean's weak head normal form exposes a product: beta, then
; steps at the root by need (typ:whnf); None where no product shows.
(= (tr:head-product $hp_E $hp_ctx $hp_T)
   (let* (($hp_T0 (mgt:beta $hp_T))
          ($hp_W (mgt:beta (conv:result $hp_T0 (typ:whnf $hp_E $hp_ctx $hp_T0 (typ:whnf-fuel))))))
     (if (== (tr:pi-parts $hp_W) None) None $hp_W)))
; A type's value inside its binders too.
(= (tr:strong-value $sv_E $sv_ctx $sv_T)
   (mgt:beta (conv:result $sv_T (conv:run $sv_E $sv_ctx (Cv.strong (egal:evaluator)) $sv_T))))
(= (tr:guard-of $gd_E $gd_ctx $gd_thm)
   (case (typ:parts (mgt:beta (mg:proposition $gd_thm)))
     (((Member $gd_x $gd_T) (tr:open-guard $gd_E $gd_ctx $gd_thm $gd_x $gd_T))
      ($gd_other None))))

; A theorem stating P itself, from one whose proposition converts to P: the identity
; at P applied to it (mg:exact checks the conversion and keeps the old proposition).
(= (tr:stated-as $sa_E $sa_ctx $sa_P $sa_thm)
   (case (mg:try-proof-binder (eq:theory $sa_E) $sa_ctx $sa_P)
     (((Error $sa_c $sa_w) None)
      ($sa_in (case (mg:try-proof-lam-of (mg:hyp (eq:theory $sa_E) $sa_in 0) $sa_P)
                (((Error $sa_c2 $sa_w2) None)
                 ($sa_id (case (mg:try-proof-app $sa_id $sa_thm)
                           (((Error $sa_c3 $sa_w3) None)
                            ($sa_ok $sa_ok))))))))))
; An abstraction against a product named by a definition (Not p): translated against the
; definition's body, and stated as the goal.
(= (tr:translate-lam-opened $lo_E $lo_ctx $lo_env $lo_goal $lo_x $lo_body)
   (case (typ:parts (mgt:beta $lo_goal))
     (((Member $lo_z $lo_T)
       (let $lo_open (typ:unfold-head $lo_T)
         (if (or (== $lo_open None) (== (tr:pi-parts $lo_open) None))
             (tr:translate-lam-evaluated $lo_E $lo_ctx $lo_env $lo_goal $lo_z $lo_T $lo_x $lo_body)
             (case (tr:translate-lam $lo_E $lo_ctx $lo_env (typ:member $lo_z $lo_open) $lo_x $lo_body)
               (((Untranslated $lo_a $lo_b) (Untranslated $lo_a $lo_b))
                ($lo_thm (let $lo_r (tr:stated-as $lo_E $lo_ctx $lo_goal $lo_thm)
                           (if (== $lo_r None) (Untranslated lam-restate $lo_goal) $lo_r))))))))
      ($lo_other (Untranslated lam-not-against-a-product $lo_goal)))))
; A field that is a proof (an induction hypothesis in a below tower), applied: it is 0 in
; its type, which is then a product for the arguments.
(= (tr:field-applied $fa_E $fa_ctx $fa_env $fa_goal $fa_t $fa_A $fa_thm $fa_args)
   (if (== $fa_args ()) (tr:zero-in $fa_E $fa_ctx $fa_t $fa_A $fa_thm $fa_goal)
       (case (tr:zero-in $fa_E $fa_ctx $fa_t $fa_A $fa_thm (typ:member (tr:zero) $fa_A))
         (((Untranslated $fa_u $fa_w) (Untranslated $fa_u $fa_w))
          ($fa_zero (case (tr:hyp-apply $fa_E $fa_ctx $fa_env $fa_zero $fa_args)
                      (((Untranslated $fa_u2 $fa_w2) (Untranslated $fa_u2 $fa_w2))
                       ($fa_done (tr:as-goal $fa_E $fa_ctx $fa_done $fa_goal)))))))))
; T is a proposition: a guard opened, or proved, or T is a function into propositions at
; any argument (a motive at a proof, whose value 0 nothing types again), or its head's
; definition is one.  A type of a family Lean types in Type is none of these: no lemma
; states such a type a proposition, so the prover is not asked.
(= (tr:prop-of $po_E $po_ctx $po_T)
   (if (tr:data-family-type $po_T) None
       (let $po_guard (tr:prop-guard $po_E $po_ctx $po_T)
         (if (not (== $po_guard None)) $po_guard
             (let $po_by (typ:prove $po_E $po_ctx () (typ:member $po_T (Tm.named (egal:id "LeanProp"))))
               (if (not (== $po_by None)) $po_by
                   (let $po_app (tr:prop-applied $po_E $po_ctx $po_T)
                     (if (== $po_app None) (tr:prop-unfolded $po_E $po_ctx $po_T) $po_app))))))))
(= (tr:data-family-type $dt_T)
   (case (mgt:head $dt_T)
     (((Tm.named $dt_id) (not (== (mgt:position (Tm.named $dt_id) (tr:data-family-heads) 0) None)))
      ($dt_other False))))
; The heads of the families Lean types in Type, read once.
(= (tr:data-family-heads)
   (let $dh_kept (collapse (match &self (TrDataFamilyHeads $dh_heads) $dh_heads))
     (if (== $dh_kept ())
         (let* (($dh_names (collapse (match &self (LeanFamily (Family $dh_n $dh_ps $dh_is Type $dh_cs) $dh_u $dh_e $dh_k) $dh_n)))
                ($dh_heads (tr:heads-of-names $dh_names))
                ($dh_done (add-atom &self (TrDataFamilyHeads $dh_heads))))
           $dh_heads)
         (car-atom $dh_kept))))
(= (tr:heads-of-names $hn_ns)
   (if (== $hn_ns ()) ()
       (let* (($hn_id (egal:id (egal (car-atom $hn_ns)))) ($hn_rest (tr:heads-of-names (cdr-atom $hn_ns))))
         (cons-atom (Tm.named $hn_id) $hn_rest))))
; A proposition named by a definition (Not p): its body a proposition, and the kernel
; states the same of the name.
(= (tr:prop-unfolded $pu_E $pu_ctx $pu_T)
   (let $pu_open (typ:unfold-head $pu_T)
     (if (== $pu_open None) None
         (let $pu_by (tr:prop-of $pu_E $pu_ctx $pu_open)
           (if (== $pu_by None) None
               (let $pu_r (collapse (mg:exact (eq:theory $pu_E) $pu_ctx
                                              (typ:member $pu_T (Tm.named (egal:id "LeanProp"))) $pu_by))
                 (if (== $pu_r ()) None (car-atom $pu_r))))))))
; A guard {z :e 1 | z :e P} is a proposition (Lean_ProofField P, unfolded).
(= (tr:prop-guard $pg_E $pg_ctx $pg_T)
   (case $pg_T
     (((Tm.app (Tm.app (Tm.named $pg_sep) $pg_one) (Tm.lam $pg_ty $pg_body))
       (if (and (== $pg_sep (egal:id "Sep")) (== $pg_one (wire:literal 1)))
           (case (typ:parts $pg_body)
             (((Member (Tm.db 0) $pg_P)
               (let $pg_p (mgt:beta (Tm.app (Tm.lam $pg_ty $pg_P) (tr:zero)))
                 (case (tr:apply-steps (mg:known-in (eq:theory $pg_E) $pg_ctx (egal:id "Lean_ProofField_prop")) ((T $pg_p)))
                   (((Error $pg_c $pg_w) None) ($pg_ok $pg_ok)))))
              ($pg_no None)))
           None))
      ($pg_other None))))
(= (tr:prop-applied $pa_E $pa_ctx $pa_T)
   (case $pa_T
     (((Tm.app (Tm.app (Tm.named $pa_ap) $pa_f) $pa_x)
       (if (== $pa_ap (egal:id "ap"))
           (case (typ:infer $pa_E $pa_ctx () $pa_f)
             (((Typed $pa_Tf $pa_typed) (tr:prop-family $pa_E $pa_ctx $pa_f $pa_x (typ:pi-parts $pa_Tf) $pa_typed))
              ($pa_o None)))
           None))
      ($pa_other None))))
(= (tr:prop-family $pf_E $pf_ctx $pf_f $pf_x $pf_parts $pf_typed)
   (case $pf_parts
     (((PiOf $pf_X $pf_Y)
       (if (== (mgt:beta (Tm.app $pf_Y $pf_x)) (Tm.named (egal:id "LeanProp")))
           (case (mg:try-known-in (eq:theory $pf_E) $pf_ctx (egal:id "LeanPropFamily_ap_In"))
             (((Error $pf_c $pf_w) None)
              ($pf_rule (case (tr:apply-steps $pf_rule ((T $pf_X) (T $pf_f) (P $pf_typed) (T $pf_x)))
                          (((Error $pf_c2 $pf_w2) None) ($pf_ok $pf_ok))))))
           None))
      ($pf_other None))))
; An abstraction against a motive at its arguments: the product is its weak head normal
; form, and the proof is retyped along the steps to it.  Where the abstraction is not
; translated against that product, it is tried against the type's value inside its binders.
(= (tr:translate-lam-evaluated $le_E $le_ctx $le_env $le_goal $le_z $le_T $le_x $le_body)
   (let $le_head (tr:head-product $le_E $le_ctx $le_T)
     (if (== $le_head None)
         (tr:translate-lam-valued $le_E $le_ctx $le_env $le_goal $le_z $le_T (tr:strong-value $le_E $le_ctx $le_T) $le_x $le_body)
         (case (tr:translate-lam-valued $le_E $le_ctx $le_env $le_goal $le_z $le_T $le_head $le_x $le_body)
           (((Untranslated $le_a $le_b)
             (let $le_S (tr:strong-value $le_E $le_ctx $le_T)
               (if (== $le_S $le_head) (Untranslated $le_a $le_b)
                   (tr:translate-lam-valued $le_E $le_ctx $le_env $le_goal $le_z $le_T $le_S $le_x $le_body))))
            ($le_ok $le_ok))))))
(= (tr:translate-lam-valued $lv_E $lv_ctx $lv_env $lv_goal $lv_z $lv_T $lv_T2 $lv_x $lv_body)
   (if (== (tr:pi-parts $lv_T2) None) (Untranslated lam-not-against-a-product $lv_goal)
       (case (tr:translate-lam $lv_E $lv_ctx $lv_env (typ:member $lv_z $lv_T2) $lv_x $lv_body)
         (((Untranslated $lv_a $lv_b) (Untranslated $lv_a $lv_b))
          ($lv_thm (let $lv_r (typ:retype-inside $lv_E $lv_ctx $lv_z $lv_T2 $lv_T $lv_thm)
                     (if (== $lv_r None) (Untranslated lam-retype $lv_goal) $lv_r)))))))
; Under a variable of a proposition, that proposition holds of 0 (proof irrelevance): a
; hypothesis for the body, discharged by Lean_prop_0_of before the binder closes.  Where
; the proposition is a proof field's guard {z :e 1 | z :e p}, the hypothesis is p itself
; (Lean_of_guard), the fact the body's premises ask for.
(= (tr:translate-under $fu_E $fu_ctx $fu_env $fu_A $fu_goal $fu_body)
   (let $fu_fact (tr:fact-opened $fu_E $fu_ctx (tr:proof-variable $fu_E $fu_ctx $fu_A))
     (if (== $fu_fact None) (tr:translate-goal $fu_E $fu_ctx $fu_env $fu_goal $fu_body)
         (let $fu_P (mg:proposition $fu_fact)
           (case (mg:try-proof-binder (eq:theory $fu_E) $fu_ctx $fu_P)
             (((Error $fu_c $fu_w) (tr:translate-goal $fu_E $fu_ctx $fu_env $fu_goal $fu_body))
              ($fu_in (let $fu_named (tr:with-hyp $fu_env (car-atom $fu_env) (length-of (mg:hypotheses $fu_ctx)))
                      (case (tr:translate-goal $fu_E $fu_in $fu_named $fu_goal $fu_body)
                        (((Untranslated $fu_a $fu_b)
                          (case (tr:translate-at-zero $fu_E $fu_in $fu_named $fu_A $fu_goal $fu_body)
                            ((None (Untranslated $fu_a $fu_b))
                             ($fu_thm0 (tr:cut $fu_thm0 $fu_P $fu_fact)))))
                         ($fu_thm (tr:cut $fu_thm $fu_P $fu_fact))))))))))))
; Every proof is 0, and Lean's term reads each proof so; a goal can still name the proof
; variable inside a term (a constructor's proof field: Decidable.isFalse h).  The body is
; translated with 0 in the variable's place, and the result carried back along the variable's
; equation with 0 (LeanProp_proof_irrelevant).  Tried only where the goal as stated fails.
(= (tr:translate-at-zero $E $ctx $env $A $goal $body)
   (let* (($Q (Tm.lam (Tp.base 0) (mgt:shift $goal 1 1)))
          ($goal0 (mgt:beta (Tm.app $Q (tr:zero)))))
     (if (== $goal0 $goal) None
         (case (tr:translate-goal $E $ctx $env $goal0 $body)
           (((Untranslated $a $b) None)
            ($thm0 (case (tr:variable-is-zero $E $ctx $A)
                     ((None None)
                      ($eq (eq:mp $E $ctx $Q (Tm.db 0) (tr:zero) $eq $thm0))))))))))
; x = 0 for the proof variable x of a proposition A (the innermost term variable).
(= (tr:variable-is-zero $E $ctx $A)
   (let $prop (tr:prop-of $E $ctx $A)
     (if (== $prop None) None
         (case (typ:infer-variable $E $ctx (Tm.db 0) (mg:hypotheses $ctx) 0)
           (((Typed $T $in)
             (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "Lean_prop_0_of"))
                                   ((T $A) (P $prop) (T (Tm.db 0)) (P $in)))
               (((Error $c $w) None)
                ($zero (case (tr:apply-steps (mg:known-in (eq:theory $E) $ctx (egal:id "LeanProp_proof_irrelevant"))
                                             ((T $A) (P $prop) (T (Tm.db 0)) (P $in) (T (tr:zero)) (P $zero)))
                         (((Error $c2 $w2) None) ($eq $eq)))))))
            ($none None))))))
(= (tr:fact-opened $fo_E $fo_ctx $fo_fact)
   (if (== $fo_fact None) None
       (let $fo_open (tr:guard-of $fo_E $fo_ctx $fo_fact) (if (== $fo_open None) $fo_fact $fo_open))))
(= (tr:cut $cut_thm $cut_P $cut_fact)
   (case (mg:try-proof-lam-of $cut_thm $cut_P)
     (((Error $cut_c $cut_w) (Untranslated cut $cut_w))
      ($cut_imp (case (mg:try-proof-app $cut_imp $cut_fact)
                  (((Error $cut_c2 $cut_w2) (Untranslated cut $cut_w2))
                   ($cut_ok $cut_ok)))))))
(= (tr:proof-variable $pv_E $pv_ctx $pv_A)
   (let $pv_prop (tr:prop-of $pv_E $pv_ctx $pv_A)
     (if (== $pv_prop None) None
         (case (typ:infer-variable $pv_E $pv_ctx (Tm.db 0) (mg:hypotheses $pv_ctx) 0)
           (((Typed $pv_T $pv_in)
             (case (tr:apply-steps (mg:known-in (eq:theory $pv_E) $pv_ctx (egal:id "Lean_prop_0_of"))
                                   ((T $pv_A) (P $pv_prop) (T (Tm.db 0)) (P $pv_in)))
               (((Error $pv_c $pv_w) None) ($pv_ok $pv_ok))))
            ($pv_none None))))))
; A proof in hand whose type is a motive at its arguments (an induction hypothesis): it is
; 0 in the product that the motive's value is.  Only onto a product, from what was none.
(= (tr:open-evaluated $oe_E $oe_ctx $oe_thm $oe_x $oe_T)
   (case $oe_T
     (((Tm.app (Tm.app (Tm.named $oe_ap) $oe_f) $oe_a)
       (if (== $oe_ap (egal:id "ap")) (tr:open-motive $oe_E $oe_ctx $oe_thm $oe_x $oe_T) None))
      ($oe_other None))))
(= (tr:open-motive $om_E $om_ctx $om_thm $om_x $om_T)
   (let $om_T2 (mgt:beta (conv:result $om_T (conv:run $om_E $om_ctx (Cv.strong (egal:evaluator)) $om_T)))
     (if (== (tr:pi-parts $om_T2) None) None
         (let $om_at (typ:retype-inside $om_E $om_ctx $om_x $om_T $om_T2 $om_thm)
           (if (== $om_at None) None
               (if (== $om_x (tr:zero)) $om_at
                   (case (tr:zero-in $om_E $om_ctx $om_x $om_T2 $om_at (typ:member (tr:zero) $om_T2))
                     (((Untranslated $om_u $om_w) None) ($om_ok $om_ok)))))))))
; A cut Lean's proof has silently (a motive at a proof): the fact proved, then a hypothesis
; for the proof that uses it, then discharged.
(= (tr:translate-have $hv_E $hv_ctx $hv_env $hv_goal $hv_fact $hv_by $hv_body)
   (let* (($hv_T (norm-term $hv_fact)) ($hv_P (typ:member (tr:zero) (tr:wire $hv_T $hv_env))))
     (case (tr:translate-goal $hv_E $hv_ctx $hv_env $hv_P $hv_by)
       (((Untranslated $hv_a $hv_b) (Untranslated $hv_a $hv_b))
        ($hv_proof
          (case (mg:try-proof-binder (eq:theory $hv_E) $hv_ctx $hv_P)
            (((Error $hv_c $hv_w) (Untranslated cut-binder $hv_w))
             ($hv_in (case (tr:translate-goal $hv_E $hv_in $hv_env $hv_goal $hv_body)
                       (((Untranslated $hv_a2 $hv_b2) (Untranslated $hv_a2 $hv_b2))
                        ($hv_thm (tr:cut $hv_thm $hv_P $hv_proof))))))))))))
; A term enters the kernel with its matchers at their bodies, whether it is from a statement,
; an argument, a motive or a binder.  Only that: the reading must commute with substitution
; (a motive read and then instantiated is the instance read), as beta-normalizing would not.
; The kernel term depends on the term and on the variables it is read under and on nothing
; else, and one context reads the same terms again and again (its types, its motives, its
; arguments): each is read once and kept, in a space of its own.
!(bind! &tr-wired (new-space))
(= (tr:wire $tw_t $tw_env)
   (let* (($tw_key (tr:term-env $tw_env))
          ($tw_kept (collapse (match &tr-wired (TrWired $tw_t $tw_key $tw_w) $tw_w))))
     (if (== $tw_kept ())
         (let* (($tw_w (wire (expand $tw_t) $tw_env)) ($tw_done (add-atom &tr-wired (TrWired $tw_t $tw_key $tw_w)))) $tw_w)
         (car-atom $tw_kept))))
; ENV's variables of the logic: ENV without its last entry where that keeps the proof
; variables' hypotheses (tr:with-hyp), which no term reads.
(= (tr:term-env $te_env)
   (if (== $te_env ()) ()
       (if (== (cdr-atom $te_env) ())
           (if (tr:is-kept-hyps (car-atom $te_env)) () $te_env)
           (cons-atom (car-atom $te_env) (tr:term-env (cdr-atom $te_env))))))
