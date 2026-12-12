; The earlier clause needs a subcall. The later one can answer directly.
(= (first-seed $x) (earliest $x))
(= (first-seed $x) (later $x))
(= (first-root $x) (first-seed $x))
(= (first-root $x) (immediate $x))
!(collapse (once (first-root a)))

; A failed continuation is not exhaustion of the callee.
(= (resume-source) rejected)
(= (resume-source) selected)
(= (resume-source) unused)
(= (resume-root) (let selected (resume-source) early-after-resume))
(= (resume-root) too-late)
!(collapse (once (resume-root)))

; Two independent calls to the same head are not recursion.
(= (two-steps $x)
  (let $first (first-seed $x)
  (let $second (first-seed $x) (paired $first $second))))
!(collapse (once (two-steps a)))

; An empty clause is not the end of its equation's alternatives.
(= (empty-then) (superpose ()))
(= (empty-then) recovered)
(= (empty-then) unused)
!(collapse (once (empty-then)))

; Exact index hits still use the owner order. Equal copies stay distinct.
(rel a right)
(rel a right)
(rel z unrelated)
(rel a left)
(= (from-data $key) (match &self (rel $key $thing) $thing))
(= (from-data $key) none-reached)
!(collapse (once (from-data a)))
!(collapse (from-data a))

; The smaller second leg reverses the order of the first leg's successes.
(join-one aa one)
(join-one bb two)
(join-one cc three)
(join-two bb ready-b)
(join-two aa ready-a)
(= (from-join) (match &self (, (join-one $key $v) (join-two $key $w)) (joined $v $w)))
(= (from-join) join-fallback)
!(collapse (from-join))
!(collapse (once (from-join)))

; Refusal must go back to the ordered producer, not lose or double effects.
(= (effects-first) (let $u (println! (ran reached-effect)) effect-winner))
(= (effects-first) (let $u (println! (ran skipped-effect)) effect-later))
!(collapse (once (effects-first)))

(= (error-first) (Error first-error payload))
(= (error-first) recovered-after-error)
!(collapse (once (error-first)))

; A defined but nonmatching call can be returned as data.
(= (some-shape a) value)
(= (unmatched-inner) (some-shape b))
(= (unmatched-inner) fallback-later)
!(collapse (once (unmatched-inner)))

; Numeric comparison needs the owner's candidate-order law.
(= (mixed-prefix 1) integer-proposal)
(= (mixed-prefix 1.0) float-proposal)
!(collapse (once (mixed-prefix 1)))

; Recursion in the unreachable *root* suffix is not needed.
(= (known-before-cycle) early)
(= (known-before-cycle) (known-before-cycle))
!(collapse (once (known-before-cycle)))
