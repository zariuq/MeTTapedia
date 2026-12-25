; readout: answers read from finished runs and checked models, as values.
;
; Every name defined here begins with readout:. The library imports nothing.
; Data are quoted terms. A rule variable is written (Var name) and is bound by
; readout:match; MeTTa variables never occur in data, so renaming a rule
; variable cannot change an answer.
;
; Reasons are kept apart. Reached and the two kinds of silence (Stuck: no rule
; applies; Cycle: a state recurs) are certified by the path that the receiver
; replays. Budget is not silence: it carries the state to resume from.

; ---------------------------------------------------------------- terms

; One equation per operation: overlapping equations would all apply.
(= (readout:lookup $x $bs)
   (if (== $bs ()) None
     (let* (($b (car-atom $bs)) ($k (car-atom $b)))
       (if (== $k $x) (Some (car-atom (cdr-atom $b))) (readout:lookup $x (cdr-atom $bs))))))

(= (readout:bind $x $t $s)
   (case (readout:lookup $x $s)
     ((None (cons-atom ($x $t) $s))
      ((Some $v) (if (== $v $t) $s Fail)))))

(= (readout:is-var $p)
   (if (== (get-metatype $p) Expression)
     (if (== (size-atom $p) 2) (== (car-atom $p) Var) False)
     False))

(= (readout:match $p $t $s)
   (if (== $s Fail) Fail
     (if (readout:is-var $p) (readout:bind (car-atom (cdr-atom $p)) $t $s)
       (if (== (get-metatype $p) Expression)
         (if (== (get-metatype $t) Expression)
           (if (== (size-atom $p) (size-atom $t)) (readout:match-all $p $t $s) Fail)
           Fail)
         (if (== $p $t) $s Fail)))))

(= (readout:match-all $ps $ts $s)
   (if (== $ps ()) $s
     (readout:match-all (cdr-atom $ps) (cdr-atom $ts)
       (readout:match (car-atom $ps) (car-atom $ts) $s))))

(= (readout:subst $p $s)
   (if (readout:is-var $p)
     (case (readout:lookup (car-atom (cdr-atom $p)) $s) (((Some $v) $v) (None $p)))
     (if (== (get-metatype $p) Expression) (readout:subst-all $p $s) $p)))

(= (readout:subst-all $ps $s)
   (if (== $ps ()) ()
     (cons-atom (readout:subst (car-atom $ps) $s) (readout:subst-all (cdr-atom $ps) $s))))

(= (readout:member $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True (readout:member $x (cdr-atom $xs)))))

; ---------------------------------------------------------------- one step

; All successors of a state, with the index of the rule used.
(= (readout:successors $rules $u $i)
   (if (== $rules ()) ()
     (let* (($rule (car-atom $rules))
            ($rest (readout:successors (cdr-atom $rules) $u (+ $i 1))))
       (case $rule
         (((Rule $l $r)
            (let $s (readout:match $l $u ())
              (if (== $s Fail) $rest (cons-atom (Step $i (readout:subst $r $s)) $rest)))))))))

; Next state, or Stuck; two applicable rules make the system unusable for a
; deterministic reading and are reported as such.
(= (readout:step $rules $u)
   (let $next (readout:successors $rules $u 0)
     (if (== $next ()) Stuck
       (if (== (size-atom $next) 1) (car-atom $next) (Ambiguous $u $next)))))

; ---------------------------------------------------------------- runs

(= (readout:label $outs $u)
   (if (== $outs ()) None
     (let ($o $l) (car-atom $outs)
       (if (== $o $u) (Label $l) (readout:label (cdr-atom $outs) $u)))))

(= (readout:seen-at $u $seen)
   (if (== $seen ()) None
     (let ($v $k) (car-atom $seen)
       (if (== $v $u) (At $k) (readout:seen-at $u (cdr-atom $seen))))))

; The path is kept (newest first) as evidence: (Path (state rule-index) ...).
(= (readout:run $rules $outs $u $budget) (readout:run-from $rules $outs $u $budget 0 () ()))
(= (readout:run-from $rules $outs $u $budget $n $seen $path)
   (case (readout:label $outs $u)
     (((Label $l) (Reached $l $n (cons-atom $u $path)))
      (None
        (case (readout:seen-at $u $seen)
          (((At $k) (Cycle $n (- $n $k) (cons-atom $u $path)))
           (None
             (if (== $n $budget) (Budget $n $u (cons-atom $u $path))
               (case (readout:step $rules $u)
                 ((Stuck (Stuck $n (cons-atom $u $path)))
                  ((Step $i $v)
                     (readout:run-from $rules $outs $v $budget (+ $n 1)
                       (cons-atom ($u $n) $seen) (cons-atom (Via $i) (cons-atom $u $path))))
                  ($bad $bad)))))))))))

; Continue an unfinished run with a new budget, from its last state.
(= (readout:resume $rules $outs (Budget $n $u $path) $more)
   (readout:run-from $rules $outs $u (+ $n $more) $n (readout:seen-of (cdr-atom $path)) (cdr-atom $path)))
(= (readout:seen-of $path) (readout:seen-of-from (readout:reverse $path) 0 ()))
(= (readout:seen-of-from $xs $k $acc)
   (if (== $xs ()) $acc
     (let $x (car-atom $xs)
       (if (== (get-metatype $x) Expression)
         (if (== (car-atom $x) Via) (readout:seen-of-from (cdr-atom $xs) $k $acc)
           (readout:seen-of-from (cdr-atom $xs) (+ $k 1) (cons-atom ($x $k) $acc)))
         (readout:seen-of-from (cdr-atom $xs) (+ $k 1) (cons-atom ($x $k) $acc))))))

(= (readout:reverse $xs) (readout:reverse-onto $xs ()))
(= (readout:reverse-onto $xs $acc)
   (if (== $xs ()) $acc (readout:reverse-onto (cdr-atom $xs) (cons-atom (car-atom $xs) $acc))))

; ---------------------------------------------------------------- replay

; The receiver checks a path against its own rules and outputs; nothing from
; the sender is trusted but the sequence of states and rule indices.
(= (readout:replay $rules $outs $root $result)
   (case $result
     (((Reached $l $n $path) (readout:replay-path $rules $outs $root (readout:reverse $path) $n (End Reached $l)))
      ((Stuck $n $path) (readout:replay-path $rules $outs $root (readout:reverse $path) $n (End Stuck)))
      ((Cycle $n $p $path) (readout:replay-path $rules $outs $root (readout:reverse $path) $n (End Cycle $p)))
      ((Budget $n $u $path) (readout:replay-path $rules $outs $root (readout:reverse $path) $n (End Budget)))
      ($other (Rejected (Unknown $other))))))

(= (readout:replay-path $rules $outs $root $xs $n $end)
   (if (== (car-atom $xs) $root) (readout:replay-steps $rules $outs $xs 0 $n $end ())
     (Rejected (Root (car-atom $xs)))))

(= (readout:replay-steps $rules $outs $xs $k $n $end $seen)
   (let $u (car-atom $xs)
     (if (== (cdr-atom $xs) ())
       (readout:replay-end $rules $outs $u $k $n $end $seen)
       (let* (((Via $i) (car-atom (cdr-atom $xs)))
              ($v (car-atom (cdr-atom (cdr-atom $xs))))
              ($rule (index-atom $rules $i)))
         (case (readout:label $outs $u)
           (((Label $l) (Rejected (OutputBefore $k)))
            (None
              (case $rule
                (((Rule $lhs $rhs)
                   (let $s (readout:match $lhs $u ())
                     (if (== $s Fail) (Rejected (RuleDoesNotApply $k $i))
                       (if (== (readout:subst $rhs $s) $v)
                         (if (== (size-atom (readout:successors $rules $u 0)) 1)
                           (readout:replay-steps $rules $outs (cdr-atom (cdr-atom $xs)) (+ $k 1) $n $end
                             (cons-atom ($u $k) $seen))
                           (Rejected (NotDeterministic $k)))
                         (Rejected (WrongSuccessor $k)))))))))))))))

(= (readout:replay-end $rules $outs $u $k $n $end $seen)
   (if (== $k $n)
     (case $end
       (((End Reached $l) (if (== (readout:label $outs $u) (Label $l)) (Checked (Reached $l $n)) (Rejected (NotOutput $l))))
        ((End Stuck) (if (== (readout:step $rules $u) Stuck) (Checked (Silent Stuck $n)) (Rejected NotStuck)))
        ((End Cycle $p) (case (readout:seen-at $u $seen)
                          (((At $j) (if (== (- $k $j) $p) (Checked (Silent Cycle $n $p)) (Rejected (Period $p))))
                           (None (Rejected NoRecurrence)))))
        ((End Budget) (Checked (Undetermined $n $u)))))
     (Rejected (Length $k $n))))

; ---------------------------------------------------------------- the clocked reading
;
; In the clocked theory an input that reaches the output labelled zero forces
; sep, one that reaches the output labelled one forces its negation. A
; certified silence leaves sep free: the reachability model gives it no
; value, and two models with the same functions give it both values. A run
; stopped by its budget says nothing.

(= (readout:sep-reading $checked)
   (case $checked
     (((Checked (Reached zero $n)) (Entailed sep))
      ((Checked (Reached one $n)) (Entailed (Not sep)))
      ((Checked (Silent $why $n)) (Independent sep (AbsentIn Reachability) (Models (Sep False) (Sep True))))
      ((Checked (Silent $why $n $p)) (Independent sep (AbsentIn Reachability) (Models (Sep False) (Sep True))))
      ((Checked (Undetermined $n $u)) (NoClaim (Undetermined (ResumeFrom $u))))
      ((Rejected $why) (NoClaim (Invalid $why)))
      ($other (NoClaim (Invalid $other))))))

; The two models of a silent root: the same transitions, sep false or true at
; the root. Both satisfy both clauses at this root because the replayed path
; shows that it reaches neither output.
(= (readout:sep-model-ok $checked $value)
   (case $checked
     (((Checked (Silent $why $n)) True)
      ((Checked (Silent $why $n $p)) True)
      ((Checked (Reached zero $n)) (== $value True))
      ((Checked (Reached one $n)) (== $value False))
      ($other False))))

; Observe a root: run, then replay the run as an independent receiver would.
(= (readout:observe $rules $outs $root $budget)
   (let $result (readout:run $rules $outs $root $budget)
     (let $checked (readout:replay $rules $outs $root $result)
       (Observation $result $checked (readout:sep-reading $checked)))))

; Reuse after an edit is a new replay of the old evidence under the new rules.
(= (readout:reuse $rules $outs $root $result)
   (let $checked (readout:replay $rules $outs $root $result)
     (case $checked
       (((Rejected $why) (Recompute $why))
        ($ok (Reused $ok))))))

; A compact label for tables.
(= (readout:label-of $checked)
   (case $checked
     (((Checked (Reached $l $n)) $l)
      ((Checked (Silent Stuck $n)) silent-stuck)
      ((Checked (Silent Cycle $n $p)) silent-cycle)
      ((Checked (Undetermined $n $u)) budget)
      ($other rejected))))

; ---------------------------------------------------------------- programs
;
; A program is a list of (Clause NAME HEAD (BODY ...)); a goal has HEAD None.
; Atoms are (p t ...) with closed terms or (Var x). Evidence is untrusted data:
;
;   (Derive NAME BINDINGS (KIDS ...))    a derivation of a closed atom
;   (Automaton DELTA ACCEPT REPS)        DELTA: ((f q ...) q'), ACCEPT: (p (q ...)),
;                                        REPS: (q term), for the represented states

(= (readout:apply-all $xs $s)
   (if (== $xs ()) () (cons-atom (readout:subst (car-atom $xs) $s) (readout:apply-all (cdr-atom $xs) $s))))

; A clause is found by its name, which must be unique in the program: a
; derivation then survives the addition of other clauses.
(= (readout:clause $prog $name) (readout:clause-from $prog $name None))
(= (readout:clause-from $prog $name $found)
   (if (== $prog ()) $found
     (let (Clause $n $head $body) (car-atom $prog)
       (if (== $n $name)
         (if (== $found None) (readout:clause-from (cdr-atom $prog) $name (Some (Clause $n $head $body))) Ambiguous)
         (readout:clause-from (cdr-atom $prog) $name $found)))))

(= (readout:derives $prog $d $atom)
   (case $d
     (((Derive $name $bs $kids)
        (case (readout:clause $prog $name)
          (((Some (Clause $n $head $body))
             (if (== (readout:subst $head $bs) $atom)
               (readout:derives-all $prog $kids (readout:apply-all $body $bs))
               (No (Head $name))))
           (None (No (NoClause $name)))
           (Ambiguous (No (TwoClauses $name))))))
      ($other (No (Shape $other))))))

(= (readout:derives-all $prog $kids $atoms)
   (if (== $kids ())
     (if (== $atoms ()) Yes (No Missing))
     (if (== $atoms ()) (No Extra)
       (case (readout:derives $prog (car-atom $kids) (car-atom $atoms))
         ((Yes (readout:derives-all $prog (cdr-atom $kids) (cdr-atom $atoms)))
          ($no $no))))))

; ---------------------------------------------------------------- automata

(= (readout:assoc $k $xs)
   (if (== $xs ()) None
     (let ($key $value) (car-atom $xs) (if (== $key $k) (Some $value) (readout:assoc $k (cdr-atom $xs))))))

(= (readout:state $delta $t $rho)
   (if (readout:is-var $t) (readout:assoc (car-atom (cdr-atom $t)) $rho)
     (let $key (if (== (get-metatype $t) Expression)
                 (cons-atom (car-atom $t) (readout:states $delta (cdr-atom $t) $rho))
                 ($t))
       (if (readout:member None $key) None (readout:assoc $key $delta)))))

(= (readout:states $delta $ts $rho)
   (if (== $ts ()) ()
     (cons-atom (case (readout:state $delta (car-atom $ts) $rho) (((Some $q) $q) (None None)))
       (readout:states $delta (cdr-atom $ts) $rho))))

(= (readout:parts $aut)
   (if (== (size-atom $aut) 4) (let (Automaton $d $a $r) $aut (Parts $d $a $r ()))
     (let (Automaton $d $a $r $u) $aut (Parts $d $a $r $u))))

(= (readout:accepted $aut $atom $rho)
   (let (Parts $delta $accept $reps $upper) (readout:parts $aut)
     (let $qs (if (== (get-metatype $atom) Expression) (readout:states $delta (cdr-atom $atom) $rho) ())
       (readout:member ((readout:pred $atom) $qs) $accept))))

(= (readout:pred $atom) (if (== (get-metatype $atom) Expression) (car-atom $atom) $atom))

; variables of a term or a list of terms, without repetition
(= (readout:vars $t $acc)
   (if (readout:is-var $t)
     (let $x (car-atom (cdr-atom $t)) (if (readout:member $x $acc) $acc (cons-atom $x $acc)))
     (if (== (get-metatype $t) Expression) (readout:vars-all $t $acc) $acc)))
(= (readout:vars-all $ts $acc)
   (if (== $ts ()) $acc (readout:vars-all (cdr-atom $ts) (readout:vars (car-atom $ts) $acc))))

; all assignments of the represented states to the variables
(= (readout:assignments $xs $qs)
   (if (== $xs ()) (())
     (let $rest (readout:assignments (cdr-atom $xs) $qs)
       (readout:extend (car-atom $xs) $qs $rest))))
(= (readout:extend $x $qs $rest)
   (if (== $qs ()) ()
     (readout:append (readout:prefix-all $x (car-atom $qs) $rest) (readout:extend $x (cdr-atom $qs) $rest))))
(= (readout:prefix-all $x $q $rs)
   (if (== $rs ()) () (cons-atom (cons-atom ($x $q) (car-atom $rs)) (readout:prefix-all $x $q (cdr-atom $rs)))))
(= (readout:append $xs $ys)
   (if (== $xs ()) $ys (cons-atom (car-atom $xs) (readout:append (cdr-atom $xs) $ys))))

(= (readout:rep-states $reps) (if (== $reps ()) () (cons-atom (car-atom (car-atom $reps)) (readout:rep-states (cdr-atom $reps)))))

; the representatives run to their states
(= (readout:reps-ok $aut)
   (let (Parts $delta $accept $reps $upper) (readout:parts $aut) (readout:reps-ok-from $delta $reps)))
(= (readout:reps-ok-from $delta $reps)
   (if (== $reps ()) True
     (let ($q $t) (car-atom $reps)
       (if (== (readout:state $delta $t ()) (Some $q)) (readout:reps-ok-from $delta (cdr-atom $reps)) False))))

; closure: for every clause with a lower conclusion and every represented
; assignment, accepted conditions give an accepted conclusion; a goal has no
; accepted instance. Clauses of upper predicates (read by descent elsewhere) are
; skipped, and no lower clause may depend on an upper predicate.
(= (readout:closed $prog $aut)
   (if (readout:reps-ok $aut)
     (let (Parts $delta $accept $reps $upper) (readout:parts $aut)
       (readout:closed-from $prog 0 $aut (readout:rep-states $reps) $upper))
     (NotClosed Representatives)))
(= (readout:closed-from $prog $i $aut $qs $upper)
   (if (== $prog ()) Closed
     (let (Clause $n $head $body) (car-atom $prog)
       (if (if (== $head None) False (readout:member (readout:pred $head) $upper))
         (readout:closed-from (cdr-atom $prog) (+ $i 1) $aut $qs $upper)
         (if (readout:mentions $body $upper) (NotClosed $n DependsOnUpper)
           (let $bad (readout:first-bad $head $body $aut
                       (readout:assignments (readout:vars-all (cons-atom $head $body) ()) $qs))
             (if (== $bad None) (readout:closed-from (cdr-atom $prog) (+ $i 1) $aut $qs $upper) (NotClosed $n $bad))))))))
(= (readout:mentions $atoms $preds)
   (if (== $atoms ()) False
     (if (readout:member (readout:pred (car-atom $atoms)) $preds) True (readout:mentions (cdr-atom $atoms) $preds))))
(= (readout:first-bad $head $body $aut $rhos)
   (if (== $rhos ()) None
     (let $rho (car-atom $rhos)
       (if (readout:all-accepted $body $aut $rho)
         (if (== $head None) $rho
           (if (readout:accepted $aut $head $rho) (readout:first-bad $head $body $aut (cdr-atom $rhos)) $rho))
         (readout:first-bad $head $body $aut (cdr-atom $rhos))))))
(= (readout:all-accepted $atoms $aut $rho)
   (if (== $atoms ()) True
     (if (readout:accepted $aut (car-atom $atoms) $rho) (readout:all-accepted (cdr-atom $atoms) $aut $rho) False)))

; ---------------------------------------------------------------- questions and reports
;
; (Question PROGRAM SCOPE ATOM) with SCOPE Least or AllModels. Reports carry an
; identity: (Report ID QUESTION EVIDENCE). Two reports with the same words are
; two reports.

(= (readout:verdict $q $ev)
   (let (Question $prog $scope $atom) $q
     (case $ev
       (((Derive $name $bs $kids)
          (case (readout:derives $prog $ev $atom)
            ((Yes (if (== $scope Least) Holds Entailed))
             ((No $why) (Invalid (Derivation $why))))))
        ((Automaton $d $a $r $u)
          (readout:automaton-verdict $prog $scope $atom $ev))
        ((Automaton $d $a $r)
          (readout:automaton-verdict $prog $scope $atom $ev))
        ($other (Invalid (Unknown $other)))))))

(= (readout:automaton-verdict $prog $scope $atom $ev)
   (let (Parts $d $a $r $upper) (readout:parts $ev)
     (if (readout:member (readout:pred $atom) $upper) (Insufficient (UpperPredicate (readout:pred $atom)))
          (case (readout:closed $prog $ev)
            ((Closed (if (readout:accepted $ev $atom ()) (Insufficient (Accepted $atom))
                       (if (== $scope Least) Fails Independent)))
             ((NotClosed $i $rho) (Invalid (NotClosed $i $rho)))
             ((NotClosed $why) (Invalid (NotClosed $why))))))))

(= (readout:about $q $reports)
   (if (== $reports ()) ()
     (let (Report $id $rq $ev) (car-atom $reports)
       (if (== $rq $q) (cons-atom (Report $id $rq $ev) (readout:about $q (cdr-atom $reports)))
         (readout:about $q (cdr-atom $reports))))))

; The answer from the surviving reports: the first one that checks, with its
; identity; if none checks, what is missing. Losing every proof is not a proof
; of the opposite.
(= (readout:answer $q $reports) (readout:answer-from $q (readout:about $q $reports) ()))
(= (readout:answer-from $q $rs $seen)
   (if (== $rs ())
     (if (== $seen ()) (NoClaim (Insufficient NoReport)) (NoClaim (Insufficient (Checked $seen))))
     (let (Report $id $rq $ev) (car-atom $rs)
       (let $v (readout:verdict $q $ev)
         (case $v
           ((Holds (Answer Holds (By $id)))
            (Entailed (Answer Entailed (By $id)))
            (Fails (Answer Fails (By $id)))
            (Independent (Answer NotEntailed (By $id)))
            ($other (readout:answer-from $q (cdr-atom $rs) (cons-atom ($id $other) $seen)))))))))

(= (readout:withdraw $id $reports)
   (if (== $reports ()) ()
     (let (Report $rid $q $ev) (car-atom $reports)
       (if (== $rid $id) (cdr-atom $reports) (cons-atom (car-atom $reports) (readout:withdraw $id (cdr-atom $reports)))))))

; A caller's policy keeps the kinds apart: release an answer, ask for evidence,
; reopen a proof on invalid evidence.
(= (readout:policy $q $reports)
   (case (readout:answer $q $reports)
     (((Answer $what $by) (Release $what $by))
      ((NoClaim (Insufficient NoReport)) (AskForEvidence $q))
      ((NoClaim (Insufficient (Checked $seen)))
         (if (readout:any-invalid $seen) (Reopen $seen) (AskForEvidence $q $seen))))))
(= (readout:any-invalid $seen)
   (if (== $seen ()) False
     (let ($id $v) (car-atom $seen)
       (case $v (((Invalid $why) True) ($other (readout:any-invalid (cdr-atom $seen))))))))

; ---------------------------------------------------------------- rewriting
;
; Normal forms under rules (Rule LEFT RIGHT), innermost, with fuel: the rules
; come with a termination certificate checked elsewhere; the fuel only keeps a
; wrong certificate from running forever here, and running out is reported.

(= (readout:normal $rules $t $fuel)
   (if (< $fuel 1) (OutOfFuel $t)
     (if (== (get-metatype $t) Expression)
       (case (readout:normal-args $rules (cdr-atom $t) $fuel)
         (((OutOfFuel $x) (OutOfFuel $t))
          ((Args $as) (readout:normal-root $rules (cons-atom (car-atom $t) $as) $fuel))))
       (readout:normal-root $rules $t $fuel))))

(= (readout:normal-args $rules $ts $fuel)
   (if (== $ts ()) (Args ())
     (case (readout:normal $rules (car-atom $ts) $fuel)
       (((OutOfFuel $x) (OutOfFuel $x))
        ((Normal $u) (case (readout:normal-args $rules (cdr-atom $ts) $fuel)
                       (((OutOfFuel $y) (OutOfFuel $y))
                        ((Args $us) (Args (cons-atom $u $us))))))))))

(= (readout:normal-root $rules $u $fuel)
   (case (readout:root-step $rules $u)
     ((None (Normal $u))
      ((Some $v) (readout:normal $rules $v (- $fuel 1))))))

(= (readout:root-step $rules $u)
   (if (== $rules ()) None
     (let (Rule $l $r) (car-atom $rules)
       (let $s (readout:match $l $u ())
         (if (== $s Fail) (readout:root-step (cdr-atom $rules) $u) (Some (readout:subst $r $s)))))))

; Equality of closed terms in the model presented by the rules.
(= (readout:equal $rules $s $t $fuel)
   (case ((readout:normal $rules $s $fuel) (readout:normal $rules $t $fuel))
     ((((Normal $a) (Normal $b)) (if (== $a $b) (Equal $a) (Different $a $b)))
      ($other (NoClaim (Undetermined OutOfFuel))))))

; A reading that rests on a premise report: the model-hood of the rules for the
; problem was checked by another reader and is cited by identity. Without the
; premise only the reading in the named model is left.
(= (readout:model-reading $rules $s $t $fuel $premises $problem)
   (case (readout:equal $rules $s $t $fuel)
     (((Different $a $b)
        (if (readout:member (ModelOf $problem) $premises)
          (NotEntailed (Countermodel Designated) (Because (ModelOf $problem)))
          (FailsIn Designated)))
      ((Equal $a) (HoldsIn Designated))
      ($other $other))))

; ---------------------------------------------------------------- self-test
;
; Smoke-test the multiplicity of core operations. The module loader separately
; rejects client equations on these owned heads.
(= (readout:self-test)
   (if (== (count (collapse (readout:lookup x ((x 1))))) 1)
     (if (== (count (collapse (readout:member 2 (1 2)))) 1)
       (if (== (count (collapse (readout:match (Var x) leaf ()))) 1)
         (if (== (count (collapse (readout:subst (Var x) ((x leaf))))) 1) Ok (Collision readout:subst))
         (Collision readout:match))
       (Collision readout:member))
     (Collision readout:lookup)))
