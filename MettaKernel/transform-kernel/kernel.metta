; The kernel: rules as data, one firing per rule application, and the
; five-space protocol of admissions and claims over it.
;
; Classification: generic substrate.  Nothing here names a logic.
;
; Definition it is meant to equal: Mettapedia.Logic.TierZero.LogicalFramework
; (Rules: a rule and its premises; Walk: the step at a node; Claims: a
; claim and its verdict; Declared: when an accepted claim becomes a rule;
; Spaces: the five spaces, admissions, the kernel step).  Nothing here is
; proved; tools/run_worlds.sh compares its boards with the ones Lean computes.
;
; Run after operations.metta.
;
; ---------------------------------------------------------------------------
; Layer 1.  Applying one rule instance (usable on its own)
;
;   A theorem is an atom (known KEY JUDGMENT) in a space.  A rule on the
;   rules board is an atom (rule NAME BODY K), BODY a space that holds the
;   one atom
;
;       (body $space KIDS SOURCE SIDES CONCLUSION)
;
;   where SOURCE is a source of the transform step, compiled when the rule is
;   admitted: one read of (known $k PATTERN) per judgment premise, in order,
;   and one let per side condition; KIDS is the pattern of the children the
;   reads name; SIDES are the side conditions as the rule wrote them.
;   (t0:apply SPACE NAME KIDS KEY) reads the rule and fires it once: the
;   premises are read in SPACE and checked again when the firing commits, the
;   side conditions are evaluated before the commit, and the firing makes
;   (known KEY CONCLUSION) in SPACE.  No firing, no theorem.
;
; Layer 2.  The protocol (Spaces)
;
;   L  rules board      (judgment H N) (name-sort S) (rule NAME BODY K)
;   T  accepted board   (accepted ID K)
;   A  admissions       (admit-judgment H N) (admit-sort S)
;                       (admit-rule NAME FORMALS PREMISES CONCLUSION)
;   W  claims           (claim ID ROOT FORMALS DUMMIES HYPS LOCALS DVL
;                              CONCLUSION TERMS PROOF)
;   K  private          claims waiting for a rule; the queue of claims to
;                       check again
;   D  derivations      kept only when asked: (theorem ID KEY JUDGMENT) and
;                       (derivation ID KEY RULE KIDS)
;   O  outcomes         (outcome NAME OUTCOME): why a claim or an admission
;                       was refused.  A report: nothing reads it to decide.
;
;   Only the kernel writes L and T: the heads judgment, name-sort, rule and
;   accepted are sealed, and the kernel's facets add atoms with them.  A write
;   through a facet evaluates the atom it writes, so only atoms of symbols,
;   numbers and spaces go through one; a rule's body is written to a space of
;   its own, whose head body is then sealed with a facet nobody keeps.
;
;   K in a rule or an accepted claim is its place in the order of the board.
;   A message in a mailbox is (arrived K MESSAGE): the send operation numbers
;   it and the kernel reads the mailboxes by number.  A space does not give
;   its atoms back in the order they came once it holds a few thousand, so no
;   order here is read off a space.
;
;   (t0:step) is one kernel step: the next admission, else the next claim.  A
;   claim is checked in a space of its own, made for it and held by nobody
;   else: its hypotheses, locals and cited terms are the theorems there, its
;   nodes fire in order by layer 1, and its verdict alone reaches the boards.
;
; A message is data.  The words it may not contain: t0:fv t0:var Error, the
; heads the binder engine binds by default (Pi Sigma Lam ABTChainV1
; ABTLetScopeV1), and the truth values.  A number is a natural number.
; (bv N) is the bound variable N, kept as (idx N), which a message may also
; write; (bind A B) is the binder.  The symbol idx occurs nowhere else.
;
; Three habits of the dialect shape the equations below.  An expression
; whose first element is a variable is evaluated as a call of what the
; variable holds, so none is written: lists of values, and the conjuncts of
; a compiled source, are built with cons-atom.  A variable has one value in
; an equation: a second let of a name does not shadow the first.  The atom
; given to add-atom is stored as written, calls and all, so a value is bound
; before it is stored.
; ---------------------------------------------------------------------------

!(import! &self (library lib_transform))
!(import! &self seal)

!(bind! &t0:L (new-space))
!(bind! &t0:T (new-space))
!(bind! &t0:A (new-space))
!(bind! &t0:W (new-space))
!(bind! &t0:K (new-space))
!(bind! &t0:D (new-space))
!(bind! &t0:O (new-space))

!(bind! &t0:authority (new-state none))
!(bind! &t0:keep (new-state false))
!(bind! &t0:waiting (new-state 0))
!(bind! &t0:front (new-state 0))
!(bind! &t0:back (new-state 0))
!(bind! &t0:admissions-sent (new-state 0))
!(bind! &t0:admissions-read (new-state 0))
!(bind! &t0:claims-sent (new-state 0))
!(bind! &t0:claims-read (new-state 0))
!(bind! &t0:rule-count (new-state 0))
!(bind! &t0:accepted-count (new-state 0))

; ---- the sealed boards

; A head is sealed once an atom with it is in the space; the seed leaves by
; the facet.
(= (t0:seal $space $head)
   (let $seed (op:list2 $head t0:seed)
     (let $_ (add-atom $space $seed)
       (let $facet (seal:seal-head $space $head t0:kernel)
         (let $_ (seal:head-remove $facet $space $seed)
           $facet)))))

(= (t0:boot)
   (let $j (t0:seal &t0:L judgment)
     (let $s (t0:seal &t0:L name-sort)
       (let $r (t0:seal &t0:L rule)
         (let $a (t0:seal &t0:T accepted)
           (let $_ (change-state! &t0:authority (facets $j $s $r $a)) booted))))))

(= (t0:write-judgment $atom)
   (let (facets $j $s $r $a) (get-state &t0:authority) (seal:head-add $j &t0:L $atom)))
(= (t0:write-sort $atom)
   (let (facets $j $s $r $a) (get-state &t0:authority) (seal:head-add $s &t0:L $atom)))
; The body goes to a space of its own; after it no atom headed body can be
; added there or removed.
(= (t0:write-rule $name $body)
   (let $home (new-space)
     (let $_ (add-atom $home $body)
       (let $unused (seal:seal-head $home body t0:kernel)
         (let (facets $j $s $r $a) (get-state &t0:authority)
           (let $k (t0:count &t0:rule-count)
             (seal:head-add $r &t0:L (rule $name $home $k))))))))
(= (t0:write-accepted $id)
   (let (facets $j $s $r $a) (get-state &t0:authority)
     (let $k (t0:count &t0:accepted-count)
       (seal:head-add $a &t0:T (accepted $id $k)))))

(= (t0:count $state) (let $n (get-state $state) (let $_ (change-state! $state (+ $n 1)) $n)))

; A ground atom is in the space.
(= (t0:present $space $atom) (not (== () (collapse (match $space $atom yes)))))

; ---- what clients do: send, and read the boards

(: t0:send-admission (-> Atom %Undefined%))
(= (t0:send-admission $message)
   (let $k (t0:count &t0:admissions-sent) (add-atom &t0:A (arrived $k $message))))
(: t0:send-claim (-> Atom %Undefined%))
(= (t0:send-claim $message)
   (let $k (t0:count &t0:claims-sent) (add-atom &t0:W (arrived $k $message))))

(= (t0:seconds $pairs)
   (case $pairs
     ((() ())
      ($_ (let (($k $x) $rest) (decons-atom $pairs)
            (let $more (t0:seconds $rest) (cons-atom $x $more)))))))

; The accepted claims, and the rules, in the order of their boards.
(= (t0:accepted)
   (t0:seconds (sort-atom (collapse (match &t0:T (accepted $id $k) (op:list2 $k $id))))))
(= (t0:rules)
   (t0:seconds (sort-atom (collapse (match &t0:L (rule $name $home $k) (op:list2 $k $name))))))
(= (t0:is-accepted $id) (not (== () (collapse (match &t0:T (accepted $id $k) yes)))))
(= (t0:keep-derivations $flag) (change-state! &t0:keep $flag))
(= (t0:outcome $name) (collapse (match &t0:O (outcome $name $outcome) $outcome)))

(= (t0:report $name $outcome)
   (let $_ (add-atom &t0:O (outcome $name $outcome)) $outcome))

; ===========================================================================
; Layer 1: one rule application is one firing
; ===========================================================================

(= (t0:apply $space $name $kids $key)
   (collapse
     (match &t0:L (rule $name $home $k)
       (match $home (body $space $kids $source $sides $concl)
         (transform $space $source (known $key $concl) $space)))))

; The same firing also makes the record (fired KEY NAME KIDS SIDES): the rule,
; the children, and the side conditions as decided.
(= (t0:apply-recording $space $name $kids $key)
   (collapse
     (match &t0:L (rule $name $home $k)
       (match $home (body $space $kids $source $sides $concl)
         (transform $space $source
           (, (known $key $concl) (fired $key $name $kids $sides)) $space)))))

(= (t0:rule-present $name)
   (not (== () (collapse (match &t0:L (rule $name $home $k) yes)))))

; ---- a rule's premises compiled to a source

; Answers (compiled KIDS CONJUNCTS SIDES).  KIDS is the pattern of the
; children: (kid K KIDS) per judgment premise, ending in no-kid.
(= (t0:compile $space $premises)
   (case $premises
     ((no-prem (compiled no-kid () ()))
      ((prem $p $rest)
       (let (compiled $kids $conjuncts $sides) (t0:compile $space $rest)
         (t0:compile-premise $space $p $kids $conjuncts $sides))))))

(= (t0:consume $conjunct $kids $conjuncts $sides $k)
   (let $all (cons-atom $conjunct $conjuncts) (compiled (kid $k $kids) $all $sides)))

(= (t0:decide $premise $conjunct $kids $conjuncts $sides)
   (let $all (cons-atom $conjunct $conjuncts)
     (let $decided (cons-atom $premise $sides) (compiled $kids $all $decided))))

; The conjunct (let true (OPERATION ARGUMENT ...)).
(= (t0:test $operation $arguments)
   (let $call (cons-atom $operation $arguments)
     (op:list3 let true $call)))

; The conjunct (let (some RESULT) (OPERATION ARGUMENT ...)).
(= (t0:value $result $operation $arguments)
   (let $call (cons-atom $operation $arguments)
     (let $answer (op:list2 some $result)
       (op:list3 let $answer $call))))

; The conjunct (read (known K PATTERN)).
(= (t0:read-known $k $pattern)
   (let $theorem (op:list3 known $k $pattern) (op:list2 read $theorem)))

(= (t0:compile-premise $space $p $kids $conjuncts $sides)
   (case $p
     (((differ $a $b)
       (let $c (t0:test side:differ (op:list2 $a $b)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((absent-from $x $b)
       (let $c (t0:test side:absent-from (op:list2 $x $b)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((dv $x $y)
       (let $c (t0:test t0:dv (op:list3 $space $x $y)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((is $r (open $b $v))
       (let $c (t0:value $r side:open (op:list2 $b $v)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((is $r (abstract $x $b))
       (let $c (t0:value $r side:abstract (op:list2 $x $b)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((is $r (subst $s $b))
       (let $c (t0:value $r side:subst (op:list2 $s $b)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((union-of $u $g $d)
       (let $c (t0:test side:union-of (op:list3 $u $g $d)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((remove-of $r $x $g)
       (let $c (t0:test side:remove-of (op:list3 $r $x $g)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((singleton-of $s $x)
       (let $c (t0:test side:singleton-of (op:list2 $s $x)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((image-of $h $s $g)
       (let $c (t0:test side:image-of (op:list3 $h $s $g)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((atom-kind $x $k)
       (let $c (t0:test side:atom-kind (op:list2 $x $k)) (t0:decide $p $c $kids $conjuncts $sides)))
      ((each $x $l $q)
       (let $c (t0:value $kids t0:each (op:list5 $space $x $l $q $before))
         (let $all (cons-atom $c $conjuncts) (compiled $before $all $sides))))
      ($_ (let $c (t0:read-known $k $p) (t0:consume $c $kids $conjuncts $sides $k))))))

; No premise: one empty match.  Otherwise the first match of the conjunction.
(= (t0:source $conjuncts)
   (if (== $conjuncts ()) ()
       (let $conjunction (cons-atom , $conjuncts) (op:list2 once $conjunction))))

; ---- the side conditions that read the space

; A rule's source calls these two with terms as written, never evaluated
; (see the side: entries of the shared operations).
(: t0:dv (-> Atom Atom Atom %Undefined%))
(: t0:each (-> Atom Atom Atom Atom Atom %Undefined%))

; (dv X Y): the frame is the atom (frame-dv PAIRS), absent outside a claim.
(= (t0:dv $space $x $y)
   (case (collapse (match $space (frame-dv $pairs) $pairs))
     ((($pairs) (op:dv $pairs $x $y))
      ($_ (op:dv () $x $y)))))

; (each X L Q): one child per element E of L, in order, proving Q with E for
; X.  Answers (some KIDS-LEFT) or none.
(= (t0:each $space $x $list $pattern $kids)
   (case (op:elements $list)
     (((some $elements) (t0:each-element $space $x $elements $pattern $kids))
      (none none))))

(= (t0:each-element $space $x $elements $pattern $kids)
   (if (== $elements ()) (some $kids)
       (case $kids
         (((kid $k $rest)
           (let ($e $more) (decons-atom $elements)
             (if (t0:proves-instance $space $k $x $e $pattern)
                 (t0:each-element $space $x $more $pattern $rest)
                 none)))
          ($_ none)))))

; The binding of X to E stays inside the collapse.
(= (t0:proves-instance $space $k $x $e $pattern)
   (not (== () (collapse (let $x $e (match $space (known $k $pattern) yes))))))

; ===========================================================================
; Reading a message's terms
; ===========================================================================

(= (t0:reserved $symbol)
   (op:member $symbol (t0:fv t0:var idx Error Pi Sigma Lam ABTChainV1 ABTLetScopeV1)))

; (idx N) as a message writes it: N a natural number.
(= (t0:read-index $tail)
   (if (== (size-atom $tail) 1)
       (let $n (car-atom $tail)
         (if (== (op:sort $n) number)
             (if (t0:natural $n) (ok (idx $n)) bad)
             bad))
       bad))

(= (t0:natural $n)
   (case (catch (% $n 1))
     (((Error $where $why) false)
      ($_ (>= $n 0)))))

; Answers (ok TERM) with (bv N) written (idx N), or bad.  An expression may
; not begin with a variable or with the symbol over: the value of a name
; over other names stays whole for every rule.
(= (t0:read $t)
   (case (op:sort $t)
     ((variable (ok $t))
      (symbol (if (t0:reserved $t) bad (ok $t)))
      (number (if (t0:natural $t) (ok $t) bad))
      (string (ok $t))
      (expression
       (if (== $t ()) (ok ())
           (let ($head $tail) (decons-atom $t)
             (case (op:sort $head)
               ((variable bad)
                (symbol
                 (if (== $head over) bad
                     (if (== $head idx) (t0:read-index $tail)
                     (if (== $head bv) (t0:read-bound $tail $t)
                         (if (== $head bind) (t0:read-binder $tail)
                             (t0:read-fields $t))))))
                ($_ (t0:read-fields $t)))))))
      ($_ bad))))

(= (t0:read-bound $tail $t)
   (if (== (size-atom $tail) 1)
       (let $n (car-atom $tail)
         (if (== (op:sort $n) number)
             (if (t0:natural $n) (ok (idx $n)) bad)
             (t0:read-fields $t)))
       (t0:read-fields $t)))

(= (t0:read-binder $tail)
   (if (== (size-atom $tail) 2)
       (case (t0:read-fields $tail)
         (((ok ($a $b)) (ok (bind $a $b)))
          ($_ bad)))
       bad))

(= (t0:read-fields $fields)
   (if (== $fields ()) (ok ())
       (let ($head $tail) (decons-atom $fields)
         (case (t0:read $head)
           (((ok $head2)
             (case (t0:read-fields $tail)
               (((ok $tail2) (let $all (cons-atom $head2 $tail2) (ok $all)))
                ($_ bad))))
            ($_ bad))))))

; Each element of a list read on its own (the list itself is no term).
(= (t0:read-each $items)
   (if (== (get-metatype $items) Expression) (t0:read-each-of $items) bad))

(= (t0:read-each-of $items)
   (if (== $items ()) (ok ())
       (let ($head $tail) (decons-atom $items)
         (case (t0:read-each-item $head)
           (((ok $head2)
             (case (t0:read-each-of $tail)
               (((ok $tail2) (let $all (cons-atom $head2 $tail2) (ok $all)))
                ($_ bad))))
            ($_ bad))))))

; A pair (P Q) of patterns.
(= (t0:read-each-item $pair)
   (if (== (get-metatype $pair) Expression)
       (if (== (size-atom $pair) 2)
           (let ($p $rest) (decons-atom $pair)
             (let ($q $none) (decons-atom $rest)
               (case ((t0:read $p) (t0:read $q))
                 ((((ok $p2) (ok $q2)) (let $both (op:list2 $p2 $q2) (ok $both)))
                  ($_ bad)))))
           bad)
       bad))

; ---- variables of a message, marked for the admission checks

; Each element is an unbound variable; the i-th becomes (t0:var i).  A
; variable listed twice is refused: its second occurrence is no variable.
(= (t0:mark $variables $i)
   (if (== $variables ()) true
       (let ($head $tail) (decons-atom $variables)
         (if (== (get-metatype $head) Variable)
             (let $head (t0:var $i) (t0:mark $tail (+ $i 1)))
             false))))

(= (t0:ground $t)
   (case (get-metatype $t)
     ((Variable false)
      (Expression (t0:ground-fields $t))
      ($_ true))))

(= (t0:ground-fields $fields)
   (if (== $fields ()) true
       (let ($head $tail) (decons-atom $fields)
         (if (t0:ground $head) (t0:ground-fields $tail) false))))

; The marks occurring in a marked term.
(= (t0:marks $t)
   (case $t
     (((t0:var $i) (op:list1 $i))
      ($_ (if (op:is-expression $t) (t0:marks-in $t) ())))))

(= (t0:marks-in $fields)
   (case $fields
     ((() ())
      ($_ (let ($head $tail) (decons-atom $fields)
            (op:append (t0:marks $head) (t0:marks-in $tail)))))))

(= (t0:range $from $to)
   (if (>= $from $to) ()
       (let $rest (t0:range (+ $from 1) $to) (cons-atom $from $rest))))

(= (t0:remove-all $x $list)
   (case $list
     ((() ())
      ($_ (let ($head $tail) (decons-atom $list)
            (let $rest (t0:remove-all $x $tail)
              (if (== $x $head) $rest (cons-atom $head $rest))))))))

(= (t0:remove-each $xs $list)
   (case $xs
     ((() $list)
      ($_ (let ($head $tail) (decons-atom $xs)
            (t0:remove-each $tail (t0:remove-all $head $list)))))))

; ---- the admission checks of a rule's premises (on marked terms)

; A judgment pattern (H P ...) of a declared judgment.
(= (t0:declared $p)
   (if (op:is-node $p)
       (if (== $p ()) false
           (let ($head $tail) (decons-atom $p)
             (if (op:is-symbol $head)
                 (t0:present &t0:L (judgment $head (size-atom $tail)))
                 false)))
       false))

(= (t0:side-head $head)
   (op:member $head
     (given differ absent-from is dv union-of remove-of singleton-of image-of atom-kind each)))

; What a premise does: (consume PATTERN DECLARED?), (check INPUTS),
; (compute RESULT INPUTS), (each X L Q), or bad.
(= (t0:describe $p)
   (case $p
     (((given $x) (consume $x given))
      ((differ $a $b) (let $in (op:list2 $a $b) (check $in)))
      ((absent-from $x $b) (let $in (op:list2 $x $b) (check $in)))
      ((dv $x $y) (let $in (op:list2 $x $y) (check $in)))
      ((is $r (open $b $v)) (let $in (op:list2 $b $v) (compute $r $in)))
      ((is $r (abstract $x $b)) (let $in (op:list2 $x $b) (compute $r $in)))
      ((is $r (subst $s $b)) (let $in (op:list2 $s $b) (compute $r $in)))
      ((union-of $u $g $d) (let $in (op:list3 $u $g $d) (check $in)))
      ((remove-of $r $x $g) (let $in (op:list3 $r $x $g) (check $in)))
      ((singleton-of $s $x) (let $in (op:list2 $s $x) (check $in)))
      ((image-of $h $s $g) (let $in (op:list3 $h $s $g) (check $in)))
      ((atom-kind $x $k) (let $in (op:list2 $x $k) (check $in)))
      ((each $x $l $q) (each $x $l $q))
      ($_ (if (t0:declared $p) (consume $p judgment) bad)))))

; The variables of the list premises, each a mark; bad if one is not.
(= (t0:locals $premises)
   (case $premises
     ((no-prem ())
      ((prem $p $rest)
       (case (t0:locals $rest)
         ((bad bad)
          ($locals
           (case $p
             (((each (t0:var $x) $l $q) (cons-atom $x $locals))
              ((each $x $l $q) bad)
              ($_ $locals)))))))
      ($_ bad))))

; Walk the premises in order with the marks bound so far.  A side
; condition's inputs are bound already; a judgment premise and a computed
; result bind their marks; no premise but a list premise mentions a list
; premise's variable.  Answers (bound MARKS) or no.
(= (t0:determined $premises $bound $formals $list-premises)
   (case $premises
     ((no-prem (bound $bound))
      ((prem $p $rest)
       (case (t0:describe $p)
         (((consume $q $kind)
           (let $marks (t0:marks $q)
             (if (op:subset $marks $formals)
                 (t0:determined $rest (op:append $marks $bound) $formals $list-premises)
                 no)))
          ((check $inputs)
           (if (op:subset (t0:marks $inputs) $bound)
               (t0:determined $rest $bound $formals $list-premises)
               no))
          ((compute $r $inputs)
           (if (op:subset (t0:marks $inputs) $bound)
               (let $marks (t0:marks $r)
                 (if (op:subset $marks $formals)
                     (t0:determined $rest (op:append $marks $bound) $formals $list-premises)
                     no))
               no))
          ((each (t0:var $x) $l $q)
           (if $list-premises
               (if (op:subset (t0:marks $l) $bound)
                   (if (op:subset (t0:remove-all $x (t0:marks $q)) $bound)
                       (if (t0:declared $q)
                           (t0:determined $rest $bound $formals $list-premises)
                           no)
                       no)
                   no)
               no))
          ($_ no))))
      ($_ no))))

; The admission checks of a rule: its variables are its formals and the list
; premises' variables, each listed once; it is determined; its judgments are
; declared.  Run inside a collapse: the marks do not leave it.
(= (t0:rule-ok $listed $premises $concl)
   (if (== (get-metatype $listed) Expression)
       (if (t0:mark $listed 0)
           (if (t0:ground (op:list2 $premises $concl))
               (case (t0:locals $premises)
                 ((bad false)
                  ($locals
                   (let $formals (t0:remove-each $locals (t0:range 0 (size-atom $listed)))
                     (case (t0:determined $premises () $formals true)
                       (((bound $bound)
                         (if (op:subset $formals $bound)
                             (if (op:subset (t0:marks $concl) $formals) (t0:declared $concl) false)
                             false))
                        ($_ false)))))))
               false)
           false)
       false))

; ===========================================================================
; Layer 2: admissions
; ===========================================================================

; A name no rule and no accepted claim has.
(= (t0:name-free $name)
   (if (op:is-symbol $name)
       (if (t0:reserved $name) false
           (if (t0:rule-present $name) false
               (not (t0:is-accepted $name))))
       false))

(= (t0:admit-judgment $h $n)
   (if (op:is-symbol $h)
       (if (t0:reserved $h) refused
           (if (t0:side-head $h) refused
               (if (== (op:sort $n) number)
                   (if (t0:natural $n)
                       (if (== () (collapse (match &t0:L (judgment $h $any) yes)))
                           (let $_ (t0:write-judgment (judgment $h $n)) admitted)
                           refused)
                       refused)
                   refused)))
       refused))

(= (t0:admit-sort $s)
   (if (op:is-symbol $s)
       (if (t0:present &t0:L (judgment $s 1))
           (if (t0:present &t0:L (name-sort $s)) refused
               (let $_ (t0:write-sort (name-sort $s)) admitted))
           refused)
       refused))

; Compile and write a rule, and put the waiting claims back in front.
(= (t0:install $name $premises $concl)
   (let (compiled $kids $conjuncts $sides) (t0:compile $space $premises)
     (let $source (t0:source $conjuncts)
       (let $_ (t0:write-rule $name (body $space $kids $source $sides $concl))
         (let $_ (t0:requeue) admitted)))))

(= (t0:admit-rule $name $listed $premises $concl)
   (if (t0:name-free $name)
       (case (t0:read (op:list2 $premises $concl))
         (((ok ($premises2 $concl2))
           (if (== (collapse (t0:rule-ok $listed $premises2 $concl2)) (true))
               (t0:install $name $premises2 $concl2)
               (t0:report $name (refused (rule-not-admitted)))))
          ($_ (t0:report $name (refused (message-not-read))))))
       (if (op:is-symbol $name) (t0:report $name (refused (name-in-use))) refused)))

(= (t0:admit $message)
   (if (== (get-metatype $message) Expression)
       (if (== $message ()) refused
           (if (op:is-symbol (car-atom $message))
               (case $message
                 (((admit-judgment $h $n) (t0:admit-judgment $h $n))
                  ((admit-sort $s) (t0:admit-sort $s))
                  ((admit-rule $name $listed $premises $concl)
                   (t0:admit-rule $name $listed $premises $concl))
                  ($_ refused)))
               refused))
       refused))

; ---- the claims that wait, and the queue of claims to check again

(= (t0:wait $claim)
   (let $n (get-state &t0:waiting)
     (let $_ (add-atom &t0:K (waiting $n $claim))
       (let $_ (change-state! &t0:waiting (+ $n 1)) waiting))))

; The waiting claims, in the order they came, go in front of the queue.
(= (t0:requeue)
   (let $count (get-state &t0:waiting)
     (if (== $count 0) nothing
         (let $front (- (get-state &t0:front) $count)
           (let $moved (collapse (transform &t0:K
                                   (, (take (waiting $n $claim)) (let $position (+ $front $n)))
                                   (queued $position $claim) &t0:K))
             (let $_ (change-state! &t0:front $front)
               (let $_ (change-state! &t0:waiting 0) requeued)))))))

; The next claim: the front of the queue, else the first of the mailbox.
(= (t0:next-claim)
   (let $front (get-state &t0:front)
     (if (< $front (get-state &t0:back))
         (let $_ (change-state! &t0:front (+ $front 1))
           (collapse (transform &t0:K (once (take (queued $front $claim))) $claim)))
         (let $next (get-state &t0:claims-read)
           (if (< $next (get-state &t0:claims-sent))
               (let $_ (change-state! &t0:claims-read (+ $next 1))
                 (collapse (transform &t0:W (once (take (arrived $next $claim))) $claim)))
               ())))))

; ===========================================================================
; Layer 2: claims
; ===========================================================================

; A claim's variables with their kinds: X is a name, (scope X) a scope
; variable, (dep X (D ...)) a name over the scope variables at positions D.
; Answers (kinds VARIABLES KINDS) or bad.
(= (t0:kinds $entries)
   (if (== (get-metatype $entries) Expression)
       (if (== $entries ()) (kinds () ())
           (let ($entry $rest) (decons-atom $entries)
             (case (t0:kinds $rest)
               (((kinds $variables $ks)
                 (case (t0:kind $entry)
                   (((kind $v $k)
                     (let $variables2 (cons-atom $v $variables)
                       (let $ks2 (cons-atom $k $ks) (kinds $variables2 $ks2))))
                    ($_ bad))))
                ($_ bad)))))
       bad))

(= (t0:kind $entry)
   (case (get-metatype $entry)
     ((Variable (kind $entry name))
      (Expression
       (if (== $entry ()) bad
           (let ($head $tail) (decons-atom $entry)
             (if (op:is-symbol $head)
                 (if (== $head scope)
                     (if (== (size-atom $tail) 1) (kind (car-atom $tail) scope) bad)
                     (if (== $head dep)
                         (if (== (size-atom $tail) 2)
                             (let ($v $rest) (decons-atom $tail)
                               (kind $v (dep (car-atom $rest))))
                             bad)
                         bad))
                 bad))))
      ($_ bad))))

; Every dependency of a kind is the position of a scope variable.
(= (t0:kinds-ok $kinds $all)
   (case $kinds
     ((() true)
      ($_ (let ($k $rest) (decons-atom $kinds)
            (case $k
              (((dep $positions)
                (if (t0:scopes $positions $all) (t0:kinds-ok $rest $all) false))
               ($_ (t0:kinds-ok $rest $all)))))))))

(= (t0:scopes $positions $all)
   (if (== (get-metatype $positions) Expression)
       (case $positions
         ((() true)
          ($_ (let ($d $rest) (decons-atom $positions)
                (if (t0:scope-at $d $all) (t0:scopes $rest $all) false)))))
       false))

(= (t0:scope-at $d $all)
   (if (== (op:sort $d) number)
       (if (t0:natural $d)
           (if (< $d (size-atom $all)) (== (index-atom $all $d) scope) false)
           false)
       false))

; ---- the admission checks of a claim's statement (on marked terms)

; No hypothesis is a list premise.
(= (t0:no-list-premise $premises)
   (case $premises
     ((no-prem true)
      ((prem (each $x $l $q) $rest) false)
      ((prem $p $rest) (t0:no-list-premise $rest))
      ($_ false))))

; Each local (SORT X): a declared sort and a dummy.
(= (t0:locals-ok $locals $n $m)
   (if (== (get-metatype $locals) Expression)
       (case $locals
         ((() true)
          ($_ (let ($local $rest) (decons-atom $locals)
                (case $local
                  ((($sort (t0:var $k))
                    (if (>= $k $n)
                        (if (< $k $m)
                            (if (op:is-symbol $sort)
                                (if (t0:present &t0:L (name-sort $sort)) (t0:locals-ok $rest $n $m) false)
                                false)
                            false)
                        false))
                   ($_ false)))))))
       false))

(= (t0:dummy-mark $side $n $m)
   (if (== (get-metatype $side) Expression)
       (case $side
         (((t0:var $k) (if (>= $k $n) (< $k $m) false))
          ($_ false)))
       false))

; Each local distinct pair involves a dummy.
(= (t0:pairs-ok $pairs $n $m)
   (case $pairs
     ((() true)
      ($_ (let (($p $q) $rest) (decons-atom $pairs)
            (if (t0:dummy-mark $p $n $m) (t0:pairs-ok $rest $n $m)
                (if (t0:dummy-mark $q $n $m) (t0:pairs-ok $rest $n $m) false)))))))

; The stored terms: ((ID TERM) ...).
(= (t0:terms-ok $terms)
   (if (== (get-metatype $terms) Expression)
       (case $terms
         ((() true)
          ($_ (let ($term $rest) (decons-atom $terms)
                (case $term
                  ((($id $t) (t0:terms-ok $rest))
                   ($_ false)))))))
       false))

; Run inside a collapse: the marks do not leave it.
(= (t0:claim-ok $formals $dummies $hyps $locals $pairs $concl $terms)
   (case ((t0:kinds $formals) (t0:kinds $dummies))
     ((((kinds $fv $fk) (kinds $dv $dk))
       (let $n (size-atom $fv)
         (let $m (+ $n (size-atom $dv))
           (let $kinds (op:append $fk $dk)
             (if (t0:mark (op:append $fv $dv) 0)
                 (if (t0:kinds-ok $kinds $kinds)
                     (if (t0:ground (op:list4 $hyps $concl $terms $locals))
                         (if (t0:no-list-premise $hyps)
                             (let $range (t0:range 0 $n)
                               (case (t0:determined $hyps () $range false)
                                 (((bound $bound)
                                   (if (op:subset $range $bound)
                                       (if (op:subset (t0:marks $concl) $range)
                                           (if (t0:declared $concl)
                                               (if (t0:locals-ok $locals $n $m)
                                                   (if (t0:pairs-ok $pairs $n $m) (t0:terms-ok $terms) false)
                                                   false)
                                               false)
                                           false)
                                       false))
                                  ($_ false))))
                             false)
                         false)
                     false)
                 false)))))
      ($_ false))))

; ---- the claim's names

(= (t0:code $position) (- -1 $position))

(= (t0:name-over $positions)
   (case $positions
     ((() ())
      ($_ (let ($d $rest) (decons-atom $positions)
            (let $code (t0:code $d)
              (let $more (t0:name-over $rest) (cons-atom (t0:fv $code) $more))))))))

; Each variable takes its value by its kind: a fresh name, or a fresh name
; over the names of the scope variables it depends on.
(= (t0:freshen $variables $kinds $position)
   (if (== $variables ()) true
       (let ($v $vs) (decons-atom $variables)
         (let ($k $ks) (decons-atom $kinds)
           (let $code (t0:code $position)
             (let $value (case $k
                           (((dep $positions)
                             (let $over (t0:name-over $positions)
                               (let $tail (cons-atom $code $over) (cons-atom t0:fv $tail))))
                            ($_ (t0:fv $code))))
               (let $v $value (t0:freshen $vs $ks (+ $position 1)))))))))

; ---- the claim's space: its hypotheses, locals and stored terms as theorems

; Judgment hypotheses become (known (hyp POSITION) J); the declared distinct
; pairs are collected.  Answers the pairs.
(= (t0:put-hyps $space $premises $position)
   (case $premises
     ((no-prem ())
      ((prem $p $rest)
       (let $pairs (t0:put-hyps $space $rest (+ $position 1))
         (case $p
           (((dv $x $y) (let $pair (op:list2 $x $y) (cons-atom $pair $pairs)))
            ($_ (if (t0:side-premise $p) $pairs
                    (let $_ (add-atom $space (known (hyp $position) $p)) $pairs))))))))))

(= (t0:side-premise $p)
   (if (op:is-expression $p)
       (if (== $p ()) false (t0:side-head (car-atom $p)))
       false))

(= (t0:put-locals $space $locals $position)
   (case $locals
     ((() done)
      ($_ (let ($local $rest) (decons-atom $locals)
            (let $_ (add-atom $space (known (local $position) $local))
              (t0:put-locals $space $rest (+ $position 1))))))))

; A term id names one term: a second (ID TERM) with the same id refuses.
(= (t0:put-terms $space $terms)
   (case $terms
     ((() true)
      ($_ (let (($id $t) $rest) (decons-atom $terms)
            (if (== () (collapse (match $space (known (term $id) $any) yes)))
                (let $_ (add-atom $space (known (term $id) (given $t)))
                  (t0:put-terms $space $rest))
                false))))))

; The local distinct pairs that are ground once the names are in.
(= (t0:ground-pairs $pairs)
   (case $pairs
     ((() ())
      ($_ (let ($pair $rest) (decons-atom $pairs)
            (let $more (t0:ground-pairs $rest)
              (if (t0:ground $pair) (cons-atom $pair $more) $more)))))))

; ---- the walk: the nodes fire in order

(= (t0:chain $kids)
   (case $kids
     ((() no-kid)
      ($_ (let ($k $rest) (decons-atom $kids)
            (let $more (t0:chain $rest) (kid $k $more)))))))

; Answers done, or (stuck NAME RULE WHY).  A node fires once its children
; are known and its name is new.
(= (t0:fire-nodes $space $proof $recording)
   (case $proof
     ((no-node done)
      ((node $name $rule $kids $rest)
       (if (t0:fire-node $space $name $rule $kids $recording)
           (t0:fire-nodes $space $rest $recording)
           (stuck $name $rule (t0:failing-premise $space $rule $kids))))
      ($_ (stuck malformed none none)))))

; For the report of a refusal only: the first premise of the rule, counted
; from 1, that these children do not satisfy, as its conjunct.
(= (t0:failing-premise $space $rule $kids)
   (if (== (get-metatype $kids) Expression)
       (let $chain (t0:chain $kids)
         (case (collapse (match &t0:L (rule $rule $home $k)
                           (match $home (body $space $chain $source $sides $concl) $source)))
           ((() (no-such-rule-for-this-number-of-children))
            ((()) (no-premise-fails))
            (((once $conjunction)) (t0:failing-conjunct $space (cdr-atom $conjunction) () 1))
            ($_ (not-determined)))))
       (children-are-no-list)))

(= (t0:failing-conjunct $space $remaining $tried $i)
   (if (== $remaining ()) (no-premise-fails)
       (let ($conjunct $rest) (decons-atom $remaining)
         (let $longer (op:append $tried (op:list1 $conjunct))
           (let $conjunction (cons-atom , $longer)
             (let $source (op:list2 once $conjunction)
               (if (== () (collapse (transform $space $source reached)))
                   (premise $i $conjunct)
                   (t0:failing-conjunct $space $rest $longer (+ $i 1)))))))))

(= (t0:fire-node $space $name $rule $kids $recording)
   (if (t0:ground (op:list3 $name $rule $kids))
       (if (== (get-metatype $kids) Expression)
           (if (== () (collapse (match $space (known $name $any) yes)))
               (let $chain (t0:chain $kids)
                 (not (== () (if $recording
                                 (t0:apply-recording $space $rule $chain $name)
                                 (t0:apply $space $rule $chain $name)))))
               false)
           false)
       false))

(= (t0:rules-present $proof)
   (case $proof
     ((no-node true)
      ((node $name $rule $kids $rest)
       (if (t0:rule-present $rule) (t0:rules-present $rest) false))
      ($_ true))))

; ---- the declared discipline: when an accepted claim may become a rule

(= (t0:premise-list $premises)
   (case $premises
     ((no-prem ())
      ((prem $p $rest) (let $more (t0:premise-list $rest) (cons-atom $p $more))))))

; No name of a formal (codes -1 down to -n) occurs.
(= (t0:no-formals $t $n) (t0:codes-below (op:names $t) (- 0 $n)))

(= (t0:codes-below $codes $bound)
   (case $codes
     ((() true)
      ($_ (let ($c $rest) (decons-atom $codes)
            (if (< $c $bound) (t0:codes-below $rest $bound) false))))))

(= (t0:dummy-name $x $n $m)
   (case $x
     (((t0:fv $c) (if (< $c (- 0 $n)) (>= $c (- 0 $m)) false))
      ($_ false))))

(= (t0:formal-name $x $n)
   (case $x
     (((t0:fv $c) (>= $c (- 0 $n)))
      ($_ false))))

; (absent-from X T) follows from the claim's hypotheses by the structure of T.
(= (t0:absent-by-structure $x $t $n $hyps)
   (if (op:is-index $t) true
       (if (t0:no-formals $t $n) true
           (if (op:member (absent-from $x $t) $hyps) true
               (if (op:is-name $t) false
                   (if (op:is-expression $t)
                       (t0:absent-in-fields $x $t $n $hyps)
                       false))))))

(= (t0:absent-in-fields $x $fields $n $hyps)
   (case $fields
     ((() true)
      ($_ (let ($head $tail) (decons-atom $fields)
            (if (t0:absent-by-structure $x $head $n $hyps)
                (t0:absent-in-fields $x $tail $n $hyps)
                false))))))

; A side condition a node decided is stable at every instance of the claim,
; or is one of the claim's hypotheses.
(= (t0:side-ok $side $n $m $hyps)
   (case $side
     (((dv $x $y) true)
      ((absent-from $x $b)
       (if (t0:no-formals (op:list2 $x $b) $n) true
           (if (t0:dummy-name $x $n $m) true
               (if (if (t0:formal-name $x $n)
                       (if (op:member (atom-kind $x name) $hyps)
                           (t0:absent-by-structure $x $b $n $hyps)
                           false)
                       false)
                   true
                   (op:member $side $hyps)))))
      ($_ (if (t0:no-formals $side $n) true (op:member $side $hyps))))))

(= (t0:sides-ok $sides $n $m $hyps)
   (case $sides
     ((() true)
      ($_ (let ($side $rest) (decons-atom $sides)
            (if (t0:side-ok $side $n $m $hyps) (t0:sides-ok $rest $n $m $hyps) false))))))

(= (t0:all-true $answers)
   (case $answers
     ((() true)
      ($_ (let ($a $rest) (decons-atom $answers)
            (if $a (t0:all-true $rest) false))))))

(= (t0:declared-discipline $space $n $m $hyps)
   (if (== $n 0) true
       (let $hyp-list (t0:premise-list $hyps)
         (t0:all-true
           (collapse (match $space (fired $key $rule $kids $sides)
                       (t0:sides-ok $sides $n $m $hyp-list)))))))

; ---- the verdict

; Keep the claim's theorems and firings beside the boards.
(= (t0:keep $space $id)
   (let $theorems (collapse (transform $space (read (known $key $j)) (theorem $id $key $j) &t0:D))
     (collapse (transform $space (read (fired $key $rule $kids $sides))
                 (derivation $id $key $rule $kids) &t0:D))))

; Run inside a collapse: the names do not leave it.  Answers accepted-rule,
; accepted, wait or refused.
(= (t0:walk-claim $id $root $formals $dummies $hyps $locals $pairs $concl $terms $proof)
   (let (kinds $fv $fk) (t0:kinds $formals)
     (let (kinds $dv $dk) (t0:kinds $dummies)
       (let $n (size-atom $fv)
         (let $m (+ $n (size-atom $dv))
           (let $_ (t0:freshen (op:append $fv $dv) (op:append $fk $dk) 0)
             (let $space (new-space)
               (let $declared (t0:put-hyps $space $hyps 0)
                 (let $frame (op:append $declared (t0:ground-pairs $pairs))
                 (let $_ (add-atom $space (frame-dv $frame))
                   (let $_ (t0:put-locals $space $locals 0)
                     (if (t0:put-terms $space $terms)
                         (let $recording (if (> $n 0) true (get-state &t0:keep))
                           (case (t0:fire-nodes $space $proof $recording)
                             ((done
                               (if (t0:ground $root)
                                   (if (t0:present $space (known $root $concl))
                                       (let $_ (if (get-state &t0:keep) (t0:keep $space $id) none)
                                         (if (t0:declared-discipline $space $n $m $hyps)
                                             accepted-rule
                                             accepted))
                                       (refused (root-does-not-prove-the-goal $root)))
                                   (refused (root-is-no-child))))
                              ((stuck $node $rule $why)
                               (if (t0:rules-present $proof)
                                   (refused (node-did-not-fire $node $rule $why))
                                   wait)))))
                         (refused (term-id-used-twice))))))))))))))

(= (t0:check-claim $claim $id $root $formals $dummies $hyps $locals $pairs $concl $terms $proof)
   (if (t0:name-free $id)
       (case ((t0:read (op:list3 $hyps $concl $terms)) (t0:read-each $pairs))
         ((((ok ($hyps2 $concl2 $terms2)) (ok $pairs2))
           (if (== (collapse (t0:claim-ok $formals $dummies $hyps2 $locals $pairs2 $concl2 $terms2)) (true))
               (case (collapse (t0:walk-claim $id $root $formals $dummies $hyps2 $locals $pairs2 $concl2 $terms2 $proof))
                 (((accepted-rule)
                   (let $_ (t0:write-accepted $id)
                     (let $_ (t0:install $id $hyps2 $concl2) accepted-rule)))
                  ((accepted)
                   (let $_ (t0:write-accepted $id) accepted))
                  ((wait) (t0:wait $claim))
                  (((refused $why)) (t0:report $id (refused $why)))
                  ($_ (t0:report $id (refused (walk-has-no-answer))))))
               (t0:report $id (refused (statement-not-admitted)))))
          ($_ (t0:report $id (refused (message-not-read))))))
       (if (op:is-symbol $id) (t0:report $id (refused (name-in-use))) refused)))

(= (t0:check $claim)
   (if (== (get-metatype $claim) Expression)
       (if (== (size-atom $claim) 11)
           (if (op:is-symbol (car-atom $claim))
               (case $claim
                 (((claim $id $root $formals $dummies $hyps $locals $pairs $concl $terms $proof)
                   (t0:check-claim $claim $id $root $formals $dummies $hyps $locals $pairs $concl $terms $proof))
                  ($_ refused)))
               refused)
           refused)
       refused))

; ===========================================================================
; The kernel step and the run
; ===========================================================================

; One step: the next admission, else the next claim.  Answers (admission
; OUTCOME), (claim OUTCOME), or idle.
(= (t0:next-admission)
   (let $next (get-state &t0:admissions-read)
     (if (< $next (get-state &t0:admissions-sent))
         (let $_ (change-state! &t0:admissions-read (+ $next 1))
           (collapse (transform &t0:A (once (take (arrived $next $message))) $message)))
         ())))

(= (t0:step)
   (case (t0:next-admission)
     ((($message) (admission (t0:admit $message)))
      ($_ (case (t0:next-claim)
            ((($claim) (claim (t0:check $claim)))
             ($_ idle)))))))

; Steps until both mailboxes and the queue are empty.
(= (t0:run)
   (case (t0:step)
     ((idle done)
      ($_ (t0:run)))))

!(t0:boot)
