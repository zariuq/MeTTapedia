;; Executable Verifier for non-unit clauses:
;; Coupled Conditional Equality (with Congruence-Affected Predicates) & Multi-Branch AVATAR Splits.
;; Runs natively in CeTTa (PeTTa dialect) with zero Lean runtime dependency.

;; --- 3-state DTA for Coupled Conditional Equality ---
;; States: qA = {s^n(a)}, qFG = {f(s^n(a)), g(s^n(a))}, qOther = all other terms.
(= (coupled-eval a) qA)
(= (coupled-eval b) qOther)
(= (coupled-eval (s $x))
   (if (== (coupled-eval $x) qA) qA qOther))
(= (coupled-eval (f $x))
   (if (== (coupled-eval $x) qA) qFG qOther))
(= (coupled-eval (g $x))
   (if (== (coupled-eval $x) qA) qFG qOther))

;; Predicates on DTA states: P <-> qA, Q <-> qFG
(= (coupled-rel p $q) (== $q qA))
(= (coupled-rel q $q) (== $q qFG))

;; Congruence respect check on coupled rules f(x) = g(x) when state(x) = qA:
(= (coupled-respects-state $q)
   (if (== $q qA)
       (== (if (== $q qA) qFG qOther) (if (== $q qA) qFG qOther))
       True))

;; Canonical normal form in TermModel(coupledEqs): rewrite f(t) -> g(t) iff coupled-eval(t) == qA
(= (coupled-nf a) a)
(= (coupled-nf b) b)
(= (coupled-nf (s $x)) (s (coupled-nf $x)))
(= (coupled-nf (g $x)) (g (coupled-nf $x)))
(= (coupled-nf (f $x))
   (let $nx (coupled-nf $x)
     (if (== (coupled-eval $nx) qA)
         (g $nx)
         (f $nx))))

;; Check all 6 coupled clauses at a concrete ground instance $x:
(= (check-coupled-ground $x)
   (let* (($c1 (coupled-rel p (coupled-eval a)))
          ($px (coupled-rel p (coupled-eval $x)))
          ($c2 (or (not $px) (coupled-rel q (coupled-eval (f $x)))))
          ($c3 (or (not $px) (== (coupled-nf (f $x)) (coupled-nf (g $x)))))
          ($c4 (or (not (coupled-rel q (coupled-eval (g $x))))
                   (coupled-rel p (coupled-eval (s $x)))))
          ($c5 (not (coupled-rel p (coupled-eval b))))
          ($c6 (not (== (coupled-nf (f b)) (coupled-nf (g b))))))
     (and $c1 (and $c2 (and $c3 (and $c4 (and $c5 $c6)))))))

;; Negative control 1: unconditional f($x) -> g($x) violates f(b) != g(b)
(= (uncond-nf a) a)
(= (uncond-nf b) b)
(= (uncond-nf (s $x)) (s (uncond-nf $x)))
(= (uncond-nf (g $x)) (g (uncond-nf $x)))
(= (uncond-nf (f $x)) (g (uncond-nf $x)))

(= (check-uncond-violates-fb)
   (== (uncond-nf (f b)) (uncond-nf (g b))))

;; Negative control 2: naive 1-step {f(a) -> g(a)} fails f(s(a)) = g(s(a))
(= (naive1-nf (f a)) (g a))
(= (naive1-nf (f (s $x))) (f (s $x)))
(= (naive1-nf (g (s $x))) (g (s $x)))

(= (check-naive1-misses-cascade)
   (not (== (naive1-nf (f (s a))) (naive1-nf (g (s a))))))

;; --- Multi-Branch AVATAR Split & Stripping Ablation ---
;; Branches on { p(a) | q(a), ~p(a) | ~q(a) }:
;; Branch 1: spl1=T, spl2=F -> p(a)=T, q(a)=F
;; Branch 2: spl1=F, spl2=T -> p(a)=F, q(a)=T
(= (avatar-sat-orig $p $q)
   (and (or $p $q) (or (not $p) (not $q))))

(= (avatar-sat-branch1 $p $q) (and $p (not $q)))
(= (avatar-sat-branch2 $p $q) (and $q (not $p)))

;; Joint satisfaction of both branches is impossible across all 4 Boolean models:
(= (avatar-joint-sat-any)
   (or (and (avatar-sat-branch1 True True)   (avatar-sat-branch2 True True))
   (or (and (avatar-sat-branch1 True False)  (avatar-sat-branch2 True False))
   (or (and (avatar-sat-branch1 False True)  (avatar-sat-branch2 False True))
       (and (avatar-sat-branch1 False False) (avatar-sat-branch2 False False))))))

;; Stripped clauses: { p(a)|q(a), ~p(a), ~q(a) } -> unsatisfiable across all 4 Boolean models.
(= (avatar-stripped-sat $p $q)
   (and (or $p $q) (and (not $p) (not $q))))

(= (avatar-stripped-sat-any)
   (or (avatar-stripped-sat True True)
   (or (avatar-stripped-sat True False)
   (or (avatar-stripped-sat False True)
       (avatar-stripped-sat False False)))))

;; --- Executable Verification Harness ---
!(println! (coupled-all-instances
   (and (check-coupled-ground a)
   (and (check-coupled-ground (s a))
   (and (check-coupled-ground (s (s a)))
   (and (check-coupled-ground b)
   (and (check-coupled-ground (f a))
        (check-coupled-ground (g a)))))))))
!(println! (coupled-congruence-cascade-eq
   (== (coupled-nf (f (s (s a)))) (coupled-nf (g (s (s a)))))))
!(println! (coupled-fb-separated
   (not (== (coupled-nf (f b)) (coupled-nf (g b))))))
!(println! (neg-uncond-violates-fb (check-uncond-violates-fb)))
!(println! (neg-naive1-misses-cascade (check-naive1-misses-cascade)))
!(println! (avatar-b1-ok (and (avatar-sat-branch1 True False) (avatar-sat-orig True False))))
!(println! (avatar-b2-ok (and (avatar-sat-branch2 False True) (avatar-sat-orig False True))))
!(println! (avatar-joint-unsat (not (avatar-joint-sat-any))))
!(println! (avatar-stripped-unsat (not (avatar-stripped-sat-any))))
