; An OpenTheory article reader: an untrusted client of the kernel.
;
; Classification: untrusted source adapter.  Nothing it computes is believed:
; it sends claims and reads the accepted board for their verdicts.
;
; Run after operations.metta, kernel.metta, the rules of the logic and
; logic/opentheory_extensions.metta.  One article command is one call:
;
;   (ot:begin NAME)       a new article; NAME (a string) prefixes its claims
;   (ot:num N)            a number line
;   (ot:name "S")         a name line
;   (ot:cmd COMMAND)      a command line
;   (ot:end)              prints the article's report
;
; and four calls stand for a number line with the command after it:
; (ot:def K), (ot:ref K), (ot:take K) for "K remove", and (ot:forget K) for
; "K remove pop".  tools/article_commands.sh writes an article as these
; calls, one a line.
;
; The reader does two things.
;
; 1. It mirrors the article's stack machine, computing every type, term and
;    theorem statement itself with the shared operations, and remembers for
;    each theorem the command that made it: (by ID REASON).
; 2. At each thm command it writes the cone of the exported theorem as one
;    claim: the formation of every type and term the cone needs, one node an
;    inference (several for sym, proveHyp, subst and a betaConv at a term
;    that is no variable), the hypothesis sets and names as cited terms, and
;    the stated sequent as the goal.  The kernel checks it; "the thm check
;    passes" means the claim is on the accepted board.  With lemmas on
;    ((change-state! &ot:lemmas true)), a theorem the article keeps in its
;    dictionary is sent as a claim of its own when it is stored, and the
;    cones after it cite that claim.
;
; An axiom command whose sequent an earlier article of this run exported
; cites that claim; any other becomes a hypothesis of the claims that use
; it.  An accepted claim is a rule whose premises are its hypotheses, so a
; theorem is always relative to the assumptions it rests on.
;
; defineConst sends a claim typing the defining term, then asks the owner's
; hol:define-const for the rule.  defineConstList is one defineConst a
; constant, then subst and proveHyp, as OpenTheory derives it.  defineTypeOp
; sends a claim typing the predicate and asks the owner's hol:define-type-op
; for the two rules, which are HOL Light's theorems; an article of version 6
; gets OpenTheory's by absThm and sym.
;
; A constant and a type operator are their names, and each has one status
; in a session: primitive (=, bool, the arrow), undefined (declared by the
; owner the first time an article uses the name), or defined.  A definition
; of a name that has a status is not replayable here.  The reader refuses
; what OpenTheory refuses: a variable whose name has a namespace, a version
; other than 5 and 6, a sequent that states a hypothesis twice, an axiom
; that is no proposition, a defineConstList whose hypotheses are not the
; definitions.  It accepts what OpenTheory accepts: a thm that states more
; hypotheses than the theorem has, trans from any application, a pair of a
; substitution that is never used.
;
; Terms are kernel terms: (hol:tyvar "A"), (hol:tyapp "op" T ...), with
; OpenTheory's "->" spelled "fun" as in HOL Light and an article's own "fun"
; spelled "->"; (hol:var "x" T),
; (hol:const "c" T), (hol:comb F X), (bind T B).  A hypothesis set is
; (set H ...) with its members sorted and without repetition, so equal
; sequents are equal atoms.  A name is OpenTheory's name by its key: its
; components joined by dots, a dot or a backslash inside a component after a
; backslash (ArticleNames.key); tools/article_commands.sh decodes the
; article's escapes and writes the key.  A substitution's list is read as OpenTheory reads it:
; the last pair for a key is the one that counts.  The article's stack holds
; numbers for terms and theorems, which are kept once, in the reader's space.

!(import! &self str)

!(bind! &ot:reader (new-state (new-space)))
!(bind! &ot:X (new-space))
!(bind! &ot:depth (new-state 0))
!(bind! &ot:top (new-state none))
!(bind! &ot:cells (new-state 0))
!(bind! &ot:next (new-state 0))
!(bind! &ot:claim (new-state none))
!(bind! &ot:nodes (new-state 0))
!(bind! &ot:cites (new-state 0))
!(bind! &ot:hyps (new-state 0))
!(bind! &ot:fresh (new-state 0))
!(bind! &ot:article (new-state "article"))
!(bind! &ot:claims (new-state 0))
!(bind! &ot:errors (new-state 0))
!(bind! &ot:exports (new-state 0))
!(bind! &ot:passed (new-state 0))
!(bind! &ot:kernel-nodes (new-state 0))
!(bind! &ot:lemmas (new-state false))
!(bind! &ot:version (new-state 5))

(= (ot:R) (get-state &ot:reader))

(= (ot:count $state) (let $n (get-state $state) (let $_ (change-state! $state (+ $n 1)) $n)))

(= (ot:fail $why)
   (let $_ (ot:count &ot:errors)
     (let $_ (println! (ot:error (get-state &ot:article) $why)) failed)))

; ---- the stack and the dictionary

; The stack is a chain of cells (cell ID OBJECT BELOW); the top's id is held
; apart.
(= (ot:push $object)
   (let $id (ot:count &ot:cells)
     (let $r (ot:R)
       (let $below (get-state &ot:top)
       (let $_ (add-atom $r (cell $id $object $below))
         (let $_ (change-state! &ot:top $id)
           (change-state! &ot:depth (+ (get-state &ot:depth) 1))))))))

(= (ot:pop)
   (let $top (get-state &ot:top)
     (let $r (ot:R)
       (case (collapse (match $r (cell $top $object $below) (cell $top $object $below)))
         ((((cell $id $object $below))
           (let $_ (remove-atom $r (cell $id $object $below))
             (let $_ (change-state! &ot:top $below)
               (let $_ (change-state! &ot:depth (- (get-state &ot:depth) 1)) $object))))
          ($_ (ot:fail (empty-stack))))))))

(= (ot:top)
   (let $top (get-state &ot:top)
     (let $r (ot:R)
       (case (collapse (match $r (cell $top $object $below) $object))
         ((($object) $object)
          ($_ (ot:fail (empty-stack))))))))

(= (ot:dict-put $k $object)
   (let $r (ot:R)
     (case (collapse (match $r (dict $k $old) $old))
       ((($old) (let $_ (remove-atom $r (dict $k $old)) (add-atom $r (dict $k $object))))
        ($_ (add-atom $r (dict $k $object)))))))

(= (ot:dict-get $k)
   (let $r (ot:R)
     (case (collapse (match $r (dict $k $object) $object))
       ((($object) $object)
        ($_ (ot:fail (no-dictionary-entry $k)))))))

(= (ot:dict-take $k)
   (let $r (ot:R)
     (case (collapse (match $r (dict $k $object) $object))
       ((($object) (let $_ (remove-atom $r (dict $k $object)) $object))
        ($_ (ot:fail (no-dictionary-entry $k)))))))

; ---- terms and theorems, kept once and named by a number

(= (ot:new-term $t $ty)
   (let $id (ot:count &ot:next)
     (let $r (ot:R)
       (let $_ (add-atom $r (tm $id $t $ty)) (term $id)))))

(= (ot:term $id)
   (let $r (ot:R)
     (case (collapse (match $r (tm $id $t $ty) (typed-term $t $ty)))
       ((($found) $found)
        ($_ (ot:fail (no-term $id)))))))

(= (ot:new-thm $set $concl $reason)
   (let $id (ot:count &ot:next)
     (let $r (ot:R)
       (let $_ (add-atom $r (th $id $set $concl))
         (let $_ (add-atom $r (by $id $reason)) (thm $id))))))

(= (ot:theorem $id)
   (let $r (ot:R)
     (case (collapse (match $r (th $id $set $concl) (sequent $set $concl)))
       ((($found) $found)
        ($_ (ot:fail (no-theorem $id)))))))

; ---- sets, types and equations

(= (ot:set $members)
   (let $distinct (unique-atom $members)
     (let $sorted (sort-atom $distinct) (cons-atom set $sorted))))

(= (ot:members $set) (cdr-atom $set))

(= (ot:union $s1 $s2) (ot:set (op:append (ot:members $s1) (ot:members $s2))))

(= (ot:remove $x $list)
   (case $list
     ((() ())
      ($_ (let ($head $tail) (decons-atom $list)
            (let $rest (ot:remove $x $tail)
              (if (== $x $head) $rest (cons-atom $head $rest))))))))

(= (ot:without $x $set) (ot:set (ot:remove $x (ot:members $set))))

(= (ot:bool) (hol:tyapp "bool"))

(= (ot:eq $ty $l $r)
   (hol:comb
     (hol:comb (hol:const "=" (hol:tyapp "fun" $ty (hol:tyapp "fun" $ty (hol:tyapp "bool")))) $l)
     $r))

(= (ot:dest-eq $t)
   (case $t
     (((hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $ty $rest)) $l) $r) (equation $ty $l $r))
      ($_ (ot:fail (not-an-equation))))))

; The substitution S applied to a term and to every member of a set.
(= (ot:apply $pairs $t)
   (case (op:subst $pairs $t)
     (((some $result) $result)
      ($_ (ot:fail (substitution-failed))))))

(= (ot:apply-each $pairs $terms)
   (case $terms
     ((() ())
      ($_ (let ($head $tail) (decons-atom $terms)
            (let $head2 (ot:apply $pairs $head)
              (let $tail2 (ot:apply-each $pairs $tail) (cons-atom $head2 $tail2))))))))

(= (ot:apply-set $pairs $set) (ot:set (ot:apply-each $pairs (ot:members $set))))

; ---- lists as the article writes them: ot-nil and (ot-cons HEAD TAIL)

(= (ot:types $list)
   (case $list
     ((ot-nil ())
      ((ot-cons (type $ty) $tail) (let $rest (ot:types $tail) (cons-atom $ty $rest)))
      ($_ (ot:fail (not-a-list-of-types))))))

(= (ot:terms $list)
   (case $list
     ((ot-nil ())
      ((ot-cons (term $id) $tail)
       (let (typed-term $t $ty) (ot:term $id)
         (let $rest (ot:terms $tail) (cons-atom $t $rest))))
      ($_ (ot:fail (not-a-list-of-terms))))))

; ((NAME TYPE) ...) as pairs ((hol:tyvar NAME) TYPE).
(= (ot:type-pairs $list)
   (case $list
     ((ot-nil ())
      ((ot-cons (ot-cons (name $n $q-n) (ot-cons (type $ty) ot-nil)) $tail)
       (let $pair (op:list2 (hol:tyvar $n) $ty)
         (let $rest (ot:type-pairs $tail) (cons-atom $pair $rest))))
      ($_ (ot:fail (not-a-type-substitution))))))

; ((VAR TERM) ...) as pairs ((hol:var NAME TYPE) TERM).
(= (ot:term-pairs $list)
   (case $list
     ((ot-nil ())
      ((ot-cons (ot-cons (var $n $ty) (ot-cons (term $id) ot-nil)) $tail)
       (let (typed-term $t $tty) (ot:term $id)
         (let $pair (op:list2 (hol:var $n $ty) $t)
           (let $rest (ot:term-pairs $tail) (cons-atom $pair $rest)))))
      ($_ (ot:fail (not-a-term-substitution))))))

; ===========================================================================
; 1. The stack machine
; ===========================================================================

(= (ot:num $n) (ot:push (num $n)))
(= (ot:name $s) (ot:push (name $s global)))
(= (ot:qualified-name $s) (ot:push (name $s qualified)))

(= (ot:cmd nil) (ot:push ot-nil))
(= (ot:cmd cons) (let $tail (ot:pop) (let $head (ot:pop) (ot:push (ot-cons $head $tail)))))
(= (ot:cmd hdTl)
   (case (ot:pop)
     (((ot-cons $head $tail) (let $_ (ot:push $head) (ot:push $tail)))
      ($_ (ot:fail (hdTl-of-no-list))))))
(= (ot:cmd pop) (let $_ (ot:pop) popped))
(= (ot:cmd pragma) (let $_ (ot:pop) popped))
; An article is of version 5 or 6.
(= (ot:cmd version)
   (case (ot:pop)
     (((num $v)
       (if (if (== $v 5) true (== $v 6)) (change-state! &ot:version $v)
           (ot:fail (version-not-supported $v))))
      ($_ (ot:fail (version-without-number))))))

(= (ot:def $k) (let $object (ot:top) (let $_ (ot:dict-put $k $object) (ot:lemma $object))))
(= (ot:ref $k) (ot:push (ot:dict-get $k)))
(= (ot:take $k) (ot:push (ot:dict-take $k)))
(= (ot:forget $k) (let $_ (ot:dict-take $k) forgotten))

(= (ot:cmd def)
   (case (ot:pop)
     (((num $k) (ot:def $k))
      ($_ (ot:fail (def-without-number))))))
(= (ot:cmd ref)
   (case (ot:pop)
     (((num $k) (ot:ref $k))
      ($_ (ot:fail (ref-without-number))))))
(= (ot:cmd remove)
   (case (ot:pop)
     (((num $k) (ot:take $k))
      ($_ (ot:fail (remove-without-number))))))

; ---- types

; OpenTheory's arrow is HOL Light's fun.  The two names change places, so
; an article's own type operator named fun stays apart from the arrow.
(= (ot:type-name $name)
   (if (== $name "->") "fun" (if (== $name "fun") "->" $name)))

(= (ot:cmd typeOp)
   (case (ot:pop)
     (((name $n $q-n) (ot:push (typeop $n)))
      ($_ (ot:fail (typeOp-without-name))))))

(= (ot:cmd varType)
   (case (ot:pop)
     (((name $n $q-n) (ot:push (type (hol:tyvar $n))))
      ($_ (ot:fail (varType-without-name))))))

; A type operator or a constant has a status before it is used: the first use
; of a name that has none asks the owner to declare it undefined.
(= (ot:has-status $kind $name $arity)
   (if (== () (collapse (match &ot:X (status $kind $name) yes)))
       (case (if (== $kind constant) (hol:declare-constant $name) (hol:declare-type-op $name $arity))
         (((declared $rule) (let $_ (add-atom &ot:X (status $kind $name)) true))
          ($_ false)))
       true))

(= (ot:cmd opType)
   (let $arguments (ot:types (ot:pop))
     (case (ot:pop)
       (((typeop $n)
         (let $name (ot:type-name $n)
           (if (ot:has-status operator $name (size-atom $arguments))
               (let $tail (cons-atom $name $arguments)
                 (let $ty (cons-atom hol:tyapp $tail) (ot:push (type $ty))))
               (ot:fail (type-operator-not-declared $n)))))
        ($_ (ot:fail (opType-without-operator)))))))

; ---- terms

(= (ot:cmd var)
   (case (ot:pop)
     (((type $ty)
       (case (ot:pop)
         (((name $n $q-n)
           (if (== $q-n global) (ot:push (var $n $ty))
               (ot:fail (variable-name-has-a-namespace $n))))
          ($_ (ot:fail (var-without-name))))))
      ($_ (ot:fail (var-without-type))))))

(= (ot:cmd varTerm)
   (case (ot:pop)
     (((var $n $ty) (ot:push (ot:new-term (hol:var $n $ty) $ty)))
      ($_ (ot:fail (varTerm-without-variable))))))

(= (ot:cmd const)
   (case (ot:pop)
     (((name $n $q-n) (ot:push (const $n)))
      ($_ (ot:fail (const-without-name))))))

(= (ot:cmd constTerm)
   (case (ot:pop)
     (((type $ty)
       (case (ot:pop)
         (((const $n)
           (if (ot:has-status constant $n 0)
               (ot:push (ot:new-term (hol:const $n $ty) $ty))
               (ot:fail (constant-not-declared $n))))
          ($_ (ot:fail (constTerm-without-constant))))))
      ($_ (ot:fail (constTerm-without-type))))))

(= (ot:cmd appTerm)
   (case (ot:pop)
     (((term $xid)
       (case (ot:pop)
         (((term $fid)
           (let (typed-term $x $tx) (ot:term $xid)
             (let (typed-term $f $tf) (ot:term $fid)
               (case $tf
                 (((hol:tyapp "fun" $a $b) (ot:push (ot:new-term (hol:comb $f $x) $b)))
                  ($_ (ot:fail (appTerm-of-no-function))))))))
          ($_ (ot:fail (appTerm-without-function))))))
      ($_ (ot:fail (appTerm-without-argument))))))

(= (ot:cmd absTerm)
   (case (ot:pop)
     (((term $bid)
       (case (ot:pop)
         (((var $n $ty)
           (let (typed-term $b $tb) (ot:term $bid)
             (case (op:abstract (hol:var $n $ty) $b)
               (((some $body) (ot:push (ot:new-term (bind $ty $body) (hol:tyapp "fun" $ty $tb))))
                ($_ (ot:fail (absTerm-failed)))))))
          ($_ (ot:fail (absTerm-without-variable))))))
      ($_ (ot:fail (absTerm-without-body))))))

; ---- theorems

(= (ot:pop-thm)
   (case (ot:pop)
     (((thm $id) $id)
      ($_ (ot:fail (not-a-theorem))))))

(= (ot:pop-term)
   (case (ot:pop)
     (((term $id) $id)
      ($_ (ot:fail (not-a-term))))))

(= (ot:make-refl $id)
   (let (typed-term $t $ty) (ot:term $id)
     (ot:new-thm (set) (ot:eq $ty $t $t) (refl $id))))

(= (ot:cmd refl) (let $id (ot:pop-term) (ot:push (ot:make-refl $id))))

(= (ot:make-assume $id)
   (let (typed-term $t $ty) (ot:term $id)
     (ot:new-thm (ot:set (op:list1 $t)) $t (assume $id))))

(= (ot:cmd assume) (let $id (ot:pop-term) (ot:push (ot:make-assume $id))))

(= (ot:make-eq-mp $a $b)
   (let (sequent $g $p) (ot:theorem $a)
     (let (sequent $d $q) (ot:theorem $b)
       (case (ot:dest-eq $p)
         (((equation $ty $l $r) (ot:new-thm (ot:union $g $d) $r (eqMp $a $b)))
          ($_ failed))))))

(= (ot:cmd eqMp)
   (let $b (ot:pop-thm) (let $a (ot:pop-thm) (ot:push (ot:make-eq-mp $a $b)))))

; OpenTheory's trans takes the rator of the first conclusion: from G |- f y
; and D |- y = z it gives G, D |- f z.  When the first is an equation that is
; transitivity (hol:TRANS); otherwise it is what OpenTheory derives it by:
; eqMp (appThm (refl f) second) first.
(= (ot:cmd trans)
   (let $b (ot:pop-thm)
     (let $a (ot:pop-thm)
       (let (sequent $g $p) (ot:theorem $a)
         (let (sequent $d $q) (ot:theorem $b)
           (case (ot:dest-eq $q)
             (((equation $ty2 $m2 $r)
               (case $p
                 (((hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $ty $rest)) $l) $m)
                   (ot:push (ot:new-thm (ot:union $g $d) (ot:eq $ty $l $r) (trans $a $b))))
                  ((hol:comb $f $y)
                   (let (term $fid) (ot:new-term $f (hol:tyapp "fun" $ty2 (hol:tyapp "bool")))
                     (let (thm $refl) (ot:make-refl $fid)
                       (let (thm $app) (ot:make-app-thm $refl $b)
                         (ot:push (ot:make-eq-mp $app $a))))))
                  ($_ (ot:fail (trans-of-no-application))))))
              ($_ (ot:fail (trans-second-theorem-is-no-equation))))))))))

(= (ot:make-app-thm $a $b)
   (let (sequent $g $p) (ot:theorem $a)
     (let (sequent $d $q) (ot:theorem $b)
       (let (equation $tf $f $f2) (ot:dest-eq $p)
         (let (equation $tx $x $y) (ot:dest-eq $q)
           (case $tf
             (((hol:tyapp "fun" $from $to)
               (ot:new-thm (ot:union $g $d)
                 (ot:eq $to (hol:comb $f $x) (hol:comb $f2 $y)) (appThm $a $b)))
              ($_ (ot:fail (appThm-of-no-function))))))))))

(= (ot:cmd appThm)
   (let $b (ot:pop-thm) (let $a (ot:pop-thm) (ot:push (ot:make-app-thm $a $b)))))

; G |- (\\v. l) = (\\v. r) from the theorem A: G |- l = r.
(= (ot:make-abs-thm $n $ty $a)
   (let (sequent $g $p) (ot:theorem $a)
     (let (equation $t $l $r) (ot:dest-eq $p)
       (case ((op:abstract (hol:var $n $ty) $l) (op:abstract (hol:var $n $ty) $r))
         ((((some $l2) (some $r2))
           (ot:new-thm $g
             (ot:eq (hol:tyapp "fun" $ty $t) (bind $ty $l2) (bind $ty $r2))
             (absThm (hol:var $n $ty) $a)))
          ($_ (ot:fail (absThm-failed))))))))

(= (ot:cmd absThm)
   (let $a (ot:pop-thm)
     (case (ot:pop)
       (((var $n $ty) (ot:push (ot:make-abs-thm $n $ty $a)))
        ($_ (ot:fail (absThm-without-variable)))))))

(= (ot:cmd betaConv)
   (let $id (ot:pop-term)
     (let (typed-term $t $ty) (ot:term $id)
       (case $t
         (((hol:comb (bind $a $body) $u)
           (case (op:open $body $u)
             (((some $opened) (ot:push (ot:new-thm (set) (ot:eq $ty $t $opened) (betaConv $id))))
              ($_ (ot:fail (betaConv-failed))))))
          ($_ (ot:fail (betaConv-of-no-redex))))))))

(= (ot:make-deduct $a $b)
   (let (sequent $g $p) (ot:theorem $a)
     (let (sequent $d $q) (ot:theorem $b)
       (ot:new-thm (ot:union (ot:without $q $g) (ot:without $p $d))
         (ot:eq (ot:bool) $p $q) (deductAntisym $a $b)))))

(= (ot:cmd deductAntisym)
   (let $b (ot:pop-thm) (let $a (ot:pop-thm) (ot:push (ot:make-deduct $a $b)))))

(= (ot:make-prove-hyp $a $b)
   (let (sequent $g $p) (ot:theorem $a)
     (let (sequent $d $q) (ot:theorem $b)
       (ot:new-thm (ot:union (ot:union (ot:without $q $g) (ot:without $p $d)) $g)
         $q (proveHyp $a $b)))))

(= (ot:cmd proveHyp)
   (let $b (ot:pop-thm) (let $a (ot:pop-thm) (ot:push (ot:make-prove-hyp $a $b)))))

(= (ot:make-sym $a)
   (let (sequent $g $p) (ot:theorem $a)
     (let (equation $ty $l $r) (ot:dest-eq $p)
       (ot:new-thm $g (ot:eq $ty $r $l) (sym $a)))))

(= (ot:cmd sym) (let $a (ot:pop-thm) (ot:push (ot:make-sym $a))))

; OpenTheory builds a substitution's map from its list in order: a later
; pair for a key replaces an earlier one.
(= (ot:has-key $key $pairs)
   (case $pairs
     ((() false)
      ($_ (let (($other $value) $tail) (decons-atom $pairs)
            (if (== $other $key) true (ot:has-key $key $tail)))))))

(= (ot:last-wins $pairs)
   (case $pairs
     ((() ())
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $rest (ot:last-wins $tail)
              (if (ot:has-key $key $tail) $rest
                  (let $pair (op:list2 $key $value) (cons-atom $pair $rest)))))))))

; The theorem A under the type pairs, then the term pairs.
; A pair whose key occurs in none of the terms does nothing, and is left out:
; OpenTheory does not look at the term of a pair it never uses.
(= (ot:occurs-in-some $key $terms)
   (case $terms
     ((() false)
      ($_ (let ($head $tail) (decons-atom $terms)
            (if (op:occurs $key $head) true (ot:occurs-in-some $key $tail)))))))

(= (ot:used-pairs $pairs $terms)
   (case $pairs
     ((() ())
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $rest (ot:used-pairs $tail $terms)
              (if (ot:occurs-in-some $key $terms)
                  (let $pair (op:list2 $key $value) (cons-atom $pair $rest))
                  $rest)))))))

(= (ot:make-subst $a $type-pairs $all-term-pairs)
   (let (sequent $g $p) (ot:theorem $a)
     (let $g1 (ot:apply-set $type-pairs $g)
       (let $p1 (ot:apply $type-pairs $p)
         (let $term-pairs (ot:used-pairs $all-term-pairs (cons-atom $p1 (ot:members $g1)))
           (let $g2 (ot:apply-set $term-pairs $g1)
             (let $p2 (ot:apply $term-pairs $p1)
               (ot:new-thm $g2 $p2 (subst $a $type-pairs $term-pairs $g1 $p1)))))))))

(= (ot:cmd subst)
   (let $a (ot:pop-thm)
     (case (ot:pop)
       (((ot-cons $types (ot-cons $terms ot-nil))
         (let $type-pairs (ot:last-wins (ot:type-pairs $types))
           (let $term-pairs (ot:last-wins (ot:term-pairs $terms))
             (ot:push (ot:make-subst $a $type-pairs $term-pairs)))))
        ($_ (ot:fail (subst-without-substitution)))))))

; An axiom: a claim an earlier article exported with this sequent, else an
; assumption.
; The hypotheses of a stated sequent, as a set: OpenTheory refuses a list
; that states one hypothesis twice.  Answers the set, or failed.
(= (ot:stated-set $hyps)
   (if (== (size-atom (unique-atom $hyps)) (size-atom $hyps)) (ot:set $hyps)
       (ot:fail (hypothesis-stated-twice))))

(= (ot:all-bool $terms-list)
   (case $terms-list
     ((ot-nil true)
      ((ot-cons (term $id) $tail)
       (let (typed-term $t $ty) (ot:term $id)
         (if (== $ty (hol:tyapp "bool")) (ot:all-bool $tail) false)))
      ($_ false))))

(= (ot:cmd axiom)
   (let $id (ot:pop-term)
     (let $list (ot:pop)
       (let (typed-term $t $ty) (ot:term $id)
         (if (if (== $ty (hol:tyapp "bool")) (ot:all-bool $list) false)
             (let $set (ot:stated-set (ot:terms $list))
               (if (== $set failed) failed (ot:axiom-of $set $t)))
             (ot:fail (axiom-is-no-proposition)))))))

(= (ot:axiom-of $set $t)
   (case (collapse (match &ot:X (exported (hol.thm $set $t) $rule $axioms) (claim $rule $axioms)))
     ((() (ot:push (ot:new-thm $set $t (axiom))))
      ($found (ot:push (ot:new-thm $set $t (car-atom $found)))))))

; ---- definitions

; The constant NAME defined as the term T of type TY: (thm ID) of
; |- NAME = T, or failed.
(= (ot:define-const $n $t $ty)
   (case (ot:publish-typing $t)
     (((typing $claim $typed)
       (case (hol:define-const $n $claim)
         (((defined $rule $equation)
           (let $_ (add-atom &ot:X (status constant $n))
             (ot:new-thm (set) $equation (rule $rule ()))))
          ((refused (name-has-a-status $name))
           (ot:fail (not-replayable-here (a-constant-is-its-name-and-this-one-is-taken $name))))
          ($_ (ot:fail (defineConst-refused $n))))))
      ($_ (ot:fail (defineConst-term-not-typed $n))))))

(= (ot:cmd defineConst)
   (let $id (ot:pop-term)
     (case (ot:pop)
       (((name $n $q-n)
         (let (typed-term $t $ty) (ot:term $id)
           (case (ot:define-const $n $t $ty)
             (((thm $th) (let $_ (ot:push (const $n)) (ot:push (thm $th))))
              ($_ failed)))))
        ($_ (ot:fail (defineConst-without-name)))))))

; defineConstList: the theorem {v1 = t1, ..} |- p and the list ((NAME VAR) ..).
; Each constant is defined as its variable's term; the variables become the
; constants (subst); each definition discharges its hypothesis (proveHyp).
(= (ot:definiens $v $members)
   (case $members
     ((() (ot:fail (variable-not-among-hypotheses $v)))
      ($_ (let ($head $tail) (decons-atom $members)
            (case $head
              (((hol:comb (hol:comb (hol:const "=" $eqty) $v) $t) $t)
               ($_ (ot:definiens $v $tail)))))))))

; Answers (defs CONSTANTS PAIRS DEFINITIONS): the list of constant objects,
; the pairs (VAR CONSTANT-TERM), the theorem ids of the definitions.
(= (ot:define-each $list $members)
   (case $list
     ((ot-nil (defs ot-nil () ()))
      ((ot-cons (ot-cons (name $n $q-n) (ot-cons (var $v $ty) ot-nil)) $tail)
       (case (ot:define-each $tail $members)
         (((defs $consts $pairs $ids)
           (let $t (ot:definiens (hol:var $v $ty) $members)
             (case (ot:define-const $n $t $ty)
               (((thm $id)
                 (let $pair (op:list2 (hol:var $v $ty) (hol:const $n $ty))
                   (let $pairs2 (cons-atom $pair $pairs)
                     (let $ids2 (cons-atom $id $ids)
                       (defs (ot-cons (const $n) $consts) $pairs2 $ids2)))))
                ($_ failed)))))
          ($_ failed))))
      ($_ (ot:fail (not-a-list-of-names-and-variables))))))

(= (ot:discharge-each $ids $th)
   (case $ids
     ((() $th)
      ($_ (let ($id $rest) (decons-atom $ids)
            (case (ot:make-prove-hyp $id $th)
              (((thm $next) (ot:discharge-each $rest $next))
               ($_ failed))))))))

; Every hypothesis is VARIABLE = TERM, as many as the list has names.
(= (ot:definitions-only $members)
   (case $members
     ((() true)
      ($_ (let ($head $tail) (decons-atom $members)
            (case $head
              (((hol:comb (hol:comb (hol:const "=" $eqty) (hol:var $v $vty)) $t) (ot:definitions-only $tail))
               ($_ false))))))))

(= (ot:length $list) (case $list ((ot-nil 0) ((ot-cons $h $t) (+ 1 (ot:length $t))) ($_ 0))))

(= (ot:cmd defineConstList)
   (let $a (ot:pop-thm)
     (let $list (ot:pop)
       (let (sequent $g $p) (ot:theorem $a)
         (if (if (ot:definitions-only (ot:members $g))
                 (== (size-atom (ot:members $g)) (ot:length $list))
                 false)
             (case (ot:define-each $list (ot:members $g))
               (((defs $consts $pairs $ids)
                 (case (ot:make-subst $a () $pairs)
                   (((thm $b)
                     (let $final (ot:discharge-each $ids $b)
                       (let $_ (ot:push $consts) (ot:push (thm $final)))))
                    ($_ failed))))
                ($_ (ot:fail (defineConstList-failed)))))
             (ot:fail (defineConstList-hypotheses-are-not-the-definitions)))))))

; defineTypeOp: the theorem |- P X, the type variables, and the names of
; the representation, the abstraction and the type operator.
(= (ot:names $list)
   (case $list
     ((ot-nil ())
      ((ot-cons (name $n $q-n) $tail) (let $rest (ot:names $tail) (cons-atom $n $rest)))
      ($_ (ot:fail (not-a-list-of-names))))))

(= (ot:note-statuses $op $abs $rep)
   (let $_ (add-atom &ot:X (status operator $op))
     (let $_ (add-atom &ot:X (status constant $abs))
       (add-atom &ot:X (status constant $rep)))))

(= (ot:cmd defineTypeOp)
   (let $e (ot:pop-thm)
     (let $tyvars (ot:names (ot:pop))
       (case (ot:pop)
         (((name $rep $q-rep)
           (case (ot:pop)
             (((name $abs $q-abs)
               (case (ot:pop)
                 (((name $op $q-op)
                   (let (sequent $g $p) (ot:theorem $e)
                     (case $p
                       (((hol:comb $pred $x)
                         (case (ot:publish-typing $pred)
                           (((typing $claim $typed)
                             (case (hol:define-type-op $op $abs $rep $tyvars $claim $x)
                               (((defined $abs-rule $rep-rule $aty $rty $abs-rep $rep-abs)
                                 (let $_ (ot:note-statuses $op $abs $rep)
                                 (let (thm $ar) (ot:new-thm (set) $abs-rep (rule $abs-rule (op:list1 $e)))
                                   (let (thm $ra) (ot:new-thm (set) $rep-abs (rule $rep-rule (op:list1 $e)))
                                     (let $_ (ot:push (typeop $op))
                                       (let $_ (ot:push (const $abs))
                                         (let $_ (ot:push (const $rep))
                                           (if (< (get-state &ot:version) 6)
                                               (let $_ (ot:push (thm $ar)) (ot:push (thm $ra)))
                                               (let $_ (ot:push (ot:make-abs-thm "a" $aty $ar))
                                                 (let (thm $sym) (ot:make-sym $ra)
                                                   (ot:push (ot:make-abs-thm "r" $rty $sym))))))))))))
                                ((refused (name-has-a-status $name))
                                 (ot:fail (not-replayable-here (a-name-is-its-own-identity-and-this-one-is-taken $name))))
                                ($_ (ot:fail (defineTypeOp-refused $op))))))
                            ($_ (ot:fail (defineTypeOp-predicate-not-typed $op))))))
                        ($_ (ot:fail (defineTypeOp-theorem-is-no-application)))))))
                  ($_ (ot:fail (defineTypeOp-without-name))))))
              ($_ (ot:fail (defineTypeOp-without-abstraction))))))
          ($_ (ot:fail (defineTypeOp-without-representation))))))))

; ---- the export

; After an error the article is not being read as written, and nothing more
; of it is exported.
;
; A stated hypothesis the theorem lacks is added as OpenTheory adds it:
; assume it, deductAntisym, eqMp.
(= (ot:weaken $th $list)
   (case $list
     ((ot-nil $th)
      ((ot-cons (term $id) $tail)
       (let (typed-term $h $ty) (ot:term $id)
         (let (sequent $g $p) (ot:theorem $th)
           (if (op:member $h (ot:members $g)) (ot:weaken $th $tail)
               (let (thm $assumed) (ot:make-assume $id)
                 (let (thm $equal) (ot:make-deduct $assumed $th)
                   (let (thm $weaker) (ot:make-eq-mp $equal $assumed)
                     (ot:weaken $weaker $tail))))))))
      ($_ $th))))

(= (ot:cmd thm)
   (let $id (ot:pop-term)
     (let $list (ot:pop)
       (let $th0 (ot:pop-thm)
         (let (typed-term $t $ty) (ot:term $id)
           (let $n (ot:count &ot:exports)
             (let $stated (if (> (get-state &ot:errors) 0) failed (ot:stated-set (ot:terms $list)))
               (if (== $stated failed) (not-exported $n)
                   (let $th (ot:weaken $th0 $list)
                     (case (collapse (ot:publish $th $stated $t))
                       (((accepted) (let $_ (ot:count &ot:passed) (exported $n)))
                        ($other (let $_ (println! (ot:thm-check-failed (get-state &ot:article) $n $other))
                                  (not-exported $n))))))))))))))

; A theorem kept in the dictionary is used again: with lemmas on, it is
; exported as a claim of its own at once, and later cones cite it.
(= (ot:lemma $object)
   (if (get-state &ot:lemmas)
       (case $object
         (((thm $id)
           (let (sequent $set $concl) (ot:theorem $id)
             (if (ot:is-cut $id) kept (ot:publish $id $set $concl))))
          ($_ kept)))
       kept))

; ===========================================================================
; 2. A theorem's cone as a claim
; ===========================================================================

(= (ot:emit $rule $kids)
   (let $n (ot:count &ot:nodes)
     (let $_ (add-atom (get-state &ot:claim) (node $n $rule $kids)) $n)))

; A cited term: its id in the claim's term store, as a child.
(= (ot:cite $t)
   (let $c (get-state &ot:claim)
     (case (collapse (match $c (cited $t $id) $id))
       ((($id) (term $id))
        ($_ (let $id (ot:count &ot:cites)
              (let $_ (add-atom $c (cited $t $id))
                (let $_ (add-atom $c (given $id $t)) (term $id)))))))))

; A hypothesis of the claim, as a child.
(= (ot:hyp $judgment)
   (let $c (get-state &ot:claim)
     (case (collapse (match $c (assumed $judgment $i) $i))
       ((($i) (hyp $i))
        ($_ (let $i (ot:count &ot:hyps)
              (let $_ (add-atom $c (assumed $judgment $i)) (hyp $i))))))))

(= (ot:hyp-each $judgments)
   (case $judgments
     ((() ())
      ($_ (let ($head $tail) (decons-atom $judgments)
            (let $kid (ot:hyp $head)
              (let $rest (ot:hyp-each $tail) (cons-atom $kid $rest))))))))

; ---- the formation of a type: its node

(= (ot:ty $ty)
   (let $c (get-state &ot:claim)
     (case (collapse (match $c (type-node $ty $n) $n))
       ((($n) $n)
        ($_ (let $n (ot:ty-new $ty)
              (let $_ (add-atom $c (type-node $ty $n)) $n)))))))

(= (ot:ty-each $types)
   (case $types
     ((() ())
      ($_ (let ($head $tail) (decons-atom $types)
            (let $kid (ot:ty $head)
              (let $rest (ot:ty-each $tail) (cons-atom $kid $rest))))))))



(= (ot:ty-new $ty)
   (case $ty
     (((hol:tyvar $n) (let $name (ot:cite $n) (ot:emit hol:ty.var (op:list1 $name))))
      ($_ (let $arguments (cdr-atom (cdr-atom $ty))
            (let $kids (ot:ty-each $arguments)
              (ot:emit (hol:rule-symbol "hol:ty." (car-atom (cdr-atom $ty))) $kids)))))))

; ---- the formation of a term: (typed NODE TYPE)

(= (ot:tm $t)
   (let $c (get-state &ot:claim)
     (case (collapse (match $c (term-node $t $n $ty) (typed $n $ty)))
       ((($found) $found)
        ($_ (let (typed $n $ty) (ot:tm-new $t)
              (let $_ (add-atom $c (term-node $t $n $ty)) (typed $n $ty))))))))

; A variable of type A that does not occur in the term.
(= (ot:new-variable $a $t)
   (let $k (ot:count &ot:fresh)
     (let $z (hol:var (str:concat "%" (str:number->string $k)) $a)
       (if (op:occurs $z $t) (ot:new-variable $a $t) $z))))

; The children of a constant's formation: its rule on the board, read at
; this type, names the types its formals stand for, one a premise.
(= (ot:constant-kids $n $ty)
   (let $rule (hol:rule-symbol "hol:const." $n)
     (case (collapse (match &t0:L (rule $rule $home $k)
                       (match $home (body $space $kids $source $sides (hol.tm (hol:const $n $ty) $ty)) $source)))
       ((($source) (ot:ty-each (ot:premise-types $source)))
        ($_ (ot:fail (constant-not-at-an-instance-of-its-type $n $ty)))))))

; The types T of a source (once (, (read (known K (hol.ty T))) ...)), by
; position.
(= (ot:premise-types $source)
   (if (== $source ()) ()
       (ot:conjunct-types (cdr-atom (index-atom $source 1)))))

(= (ot:conjunct-types $conjuncts)
   (case $conjuncts
     ((() ())
      ($_ (let ($c $rest) (decons-atom $conjuncts)
            (let $ty (index-atom (index-atom (index-atom $c 1) 2) 1)
              (let $more (ot:conjunct-types $rest) (cons-atom $ty $more))))))))

(= (ot:tm-new $t)
   (case $t
     (((hol:var $n $ty)
       (let $name (ot:cite $n)
         (let $k (ot:ty $ty) (let $node (ot:emit hol:tm.var (op:list2 $name $k)) (typed $node $ty)))))
      ((hol:const $n $ty)
       (let $kids (ot:constant-kids $n $ty)
         (if (== $kids failed) failed
             (let $node (ot:emit (hol:rule-symbol "hol:const." $n) $kids) (typed $node $ty)))))
      ((hol:comb $f $x)
       (let (typed $kf $tf) (ot:tm $f)
         (let (typed $kx $tx) (ot:tm $x)
           (case $tf
             (((hol:tyapp "fun" $from $to)
               (let $node (ot:emit hol:tm.comb (op:list2 $kf $kx)) (typed $node $to)))
              ($_ (ot:fail (application-of-no-function))))))))
      ((bind $a $body)
       (let $z (ot:new-variable $a $body)
         (case (op:open $body $z)
           (((some $opened)
             (let (typed $kz $tz) (ot:tm $z)
               (let (typed $kb $tb) (ot:tm $opened)
                 (let $node (ot:emit hol:tm.abs (op:list2 $kz $kb))
                   (typed $node (hol:tyapp "fun" $a $tb))))))
            ($_ (ot:fail (abstraction-not-opened)))))))
      ($_ (ot:fail (not-a-term))))))

(= (ot:tm-node $t) (let (typed $n $ty) (ot:tm $t) $n))

; ---- a theorem: its child in the claim

(= (ot:th $id)
   (let $c (get-state &ot:claim)
     (case (collapse (match $c (theorem-node $id $kid) $kid))
       ((($kid) $kid)
        ($_ (let $kid (ot:th-new $id)
              (let $_ (add-atom $c (theorem-node $id $kid)) $kid)))))))

(= (ot:th-each $ids)
   (case $ids
     ((() ())
      ($_ (let ($head $tail) (decons-atom $ids)
            (let $kid (ot:th $head)
              (let $rest (ot:th-each $tail) (cons-atom $kid $rest))))))))

(= (ot:reason $id)
   (let $r (ot:R)
     (case (collapse (match $r (by $id $reason) $reason))
       ((($reason) $reason)
        ($_ (ot:fail (no-reason $id)))))))

(= (ot:is-cut $id)
   (case (ot:reason $id)
     (((claim $rule $axioms) true)
      ((rule $rule $premises) true)
      ((axiom) true)
      ($_ false))))

(= (ot:th-new $id) (ot:elaborate $id (ot:reason $id)))

; One pair node a pair of a substitution.
(= (ot:type-pair-nodes $pairs)
   (case $pairs
     ((() ())
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $kk (ot:ty $key)
              (let $kv (ot:ty $value)
                (let $node (ot:emit hol:type-pair (op:list2 $kk $kv))
                  (let $rest (ot:type-pair-nodes $tail) (cons-atom $node $rest))))))))))

(= (ot:term-pair-nodes $pairs)
   (case $pairs
     ((() ())
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $kk (ot:tm-node $key)
              (let $kv (ot:tm-node $value)
                (let $node (ot:emit hol:inst-pair (op:list2 $kk $kv))
                  (let $rest (ot:term-pair-nodes $tail) (cons-atom $node $rest))))))))))

; hol:INST or hol:INST_TYPE: the theorem, the substitution, one pair node a
; pair, the hypothesis set of the result.
(= (ot:instance $rule $kid $pairs $pair-nodes $set)
   (let $s (ot:cite $pairs)
     (let $g (ot:cite $set)
       (let $tail (op:append $pair-nodes (op:list1 $g))
         (let $more (cons-atom $s $tail)
           (let $kids (cons-atom $kid $more) (ot:emit $rule $kids)))))))

(= (ot:elaborate $id $reason)
   (case $reason
     (((axiom)
       (let (sequent $set $concl) (ot:theorem $id) (ot:hyp (hol.thm $set $concl))))
      ((claim $rule $axioms) (let $kids (ot:hyp-each $axioms) (ot:emit $rule $kids)))
      ((rule $rule $premises) (let $kids (ot:th-each $premises) (ot:emit $rule $kids)))
      ((refl $tid)
       (let (typed-term $t $ty) (ot:term $tid)
         (let $k (ot:tm-node $t) (ot:emit hol:REFL (op:list1 $k)))))
      ((assume $tid)
       (let (typed-term $t $ty) (ot:term $tid)
         (let $k (ot:tm-node $t)
           (let $s (ot:cite (ot:set (op:list1 $t))) (ot:emit hol:ASSUME (op:list2 $k $s))))))
      ((eqMp $a $b) (ot:binary hol:EQ_MP $id $a $b))
      ((trans $a $b) (ot:binary hol:TRANS $id $a $b))
      ((appThm $a $b) (ot:binary hol:MK_COMB $id $a $b))
      ((absThm $v $a)
       (let $ka (ot:th $a) (let $kv (ot:tm-node $v) (ot:emit hol:ABS (op:list2 $ka $kv)))))
      ((betaConv $tid)
       (let (typed-term $t $ty) (ot:term $tid) (ot:beta $t)))
      ((deductAntisym $a $b)
       (let $ka (ot:th $a)
         (let $kb (ot:th $b)
           (let (sequent $g $p) (ot:theorem $a)
             (let (sequent $d $q) (ot:theorem $b)
               (let $g1 (ot:without $q $g)
                 (let $d1 (ot:without $p $d)
                   (let $c1 (ot:cite $g1)
                     (let $c2 (ot:cite $d1)
                       (let $c3 (ot:cite (ot:union $g1 $d1))
                         (ot:emit hol:DEDUCT_ANTISYM_RULE (op:list5 $ka $kb $c1 $c2 $c3))))))))))))
      ((proveHyp $a $b)
       (let $ka (ot:th $a)
         (let $kb (ot:th $b)
           (let (sequent $g $p) (ot:theorem $a)
             (let (sequent $d $q) (ot:theorem $b)
               (let $g1 (ot:without $q $g)
                 (let $d1 (ot:without $p $d)
                   (let $u1 (ot:union $g1 $d1)
                     (let $c1 (ot:cite $g1)
                       (let $c2 (ot:cite $d1)
                         (let $c3 (ot:cite $u1)
                           (let $deduct (ot:emit hol:DEDUCT_ANTISYM_RULE (op:list5 $ka $kb $c1 $c2 $c3))
                             (let $c4 (ot:cite (ot:union $u1 $g))
                               (ot:emit hol:EQ_MP (op:list3 $deduct $ka $c4)))))))))))))))
      ((sym $a)
       (let $ka (ot:th $a)
         (let (sequent $g $p) (ot:theorem $a)
           (let (equation $ty $l $r) (ot:dest-eq $p)
             (let $ke (ot:tm-node (hol:const "=" (hol:tyapp "fun" $ty (hol:tyapp "fun" $ty (hol:tyapp "bool")))))
               (let $n2 (ot:emit hol:REFL (op:list1 $ke))
                 (let $cg (ot:cite $g)
                   (let $n3 (ot:emit hol:MK_COMB (op:list3 $n2 $ka $cg))
                     (let $kl (ot:tm-node $l)
                       (let $n4 (ot:emit hol:REFL (op:list1 $kl))
                         (let $n5 (ot:emit hol:MK_COMB (op:list3 $n3 $n4 $cg))
                           (ot:emit hol:EQ_MP (op:list3 $n5 $n4 $cg)))))))))))))
      ((subst $a $type-pairs $term-pairs $g1 $p1)
       (let $ka (ot:th $a)
         (let $k1 (if (== $type-pairs ()) $ka
                      (let $type-nodes (ot:type-pair-nodes $type-pairs)
                        (ot:instance hol:INST_TYPE $ka $type-pairs $type-nodes $g1)))
           (if (== $term-pairs ()) $k1
               (let (sequent $g2 $p2) (ot:theorem $id)
                 (let $term-nodes (ot:term-pair-nodes $term-pairs)
                   (ot:instance hol:INST $k1 $term-pairs $term-nodes $g2)))))))
      ($_ (ot:fail (unknown-reason $reason))))))

; Two theorems and the cited hypothesis set of the result.
(= (ot:binary $rule $id $a $b)
   (let $ka (ot:th $a)
     (let $kb (ot:th $b)
       (let (sequent $set $concl) (ot:theorem $id)
         (let $u (ot:cite $set) (ot:emit $rule (op:list3 $ka $kb $u)))))))

; |- ((bind A BODY) U) = BODY opened with U.  hol:BETA takes a variable for
; U; any other U goes in by hol:INST for a variable new to BODY.
(= (ot:beta $redex)
   (case $redex
     (((hol:comb (bind $a $body) (hol:var $n $a))
       (let $k (ot:tm-node $redex) (ot:emit hol:BETA (op:list1 $k))))
      ((hol:comb (bind $a $body) $u)
       (let $z (ot:new-variable $a $redex)
         (let $kz (ot:tm-node $z)
           (let $kr (ot:tm-node (hol:comb (bind $a $body) $z))
             (let $beta (ot:emit hol:BETA (op:list1 $kr))
               (let $ku (ot:tm-node $u)
                 (let $pair (ot:emit hol:inst-pair (op:list2 $kz $ku))
                   (let $pairs (op:list1 (op:list2 $z $u))
                     (ot:instance hol:INST $beta $pairs (op:list1 $pair) (set))))))))))
      ($_ (ot:fail (beta-of-no-redex))))))

; ---- the claim
;
; A space does not give its atoms back in the order they came in, so the
; nodes and the hypotheses are sorted by their numbers.

(= (ot:start-claim)
   (let $_ (change-state! &ot:claim (new-space))
     (let $_ (change-state! &ot:nodes 0)
       (let $_ (change-state! &ot:cites 0)
         (let $_ (change-state! &ot:hyps 0) (change-state! &ot:fresh 0))))))

(= (ot:claim-name)
   (let $k (ot:count &ot:claims)
     (str:string->symbol
       (str:concat (str:concat (get-state &ot:article) ":") (str:number->string $k)))))

(= (ot:node-chain $nodes)
   (case $nodes
     ((() no-node)
      ($_ (let ((node $n $rule $kids) $rest) (decons-atom $nodes)
            (let $more (ot:node-chain $rest) (node $n $rule $kids $more)))))))

(= (ot:prem-chain $judgments)
   (case $judgments
     ((() no-prem)
      ($_ (let ($head $rest) (decons-atom $judgments)
            (let $more (ot:prem-chain $rest) (prem $head $more)))))))

; Send what the claim's space holds as the claim ROOT |- GOAL; answer
; (sent ID AXIOMS) once the kernel has run.
(= (ot:send-claim $root $goal)
   (let $c (get-state &ot:claim)
     (let $id (ot:claim-name)
       (let $axioms (t0:seconds (sort-atom (collapse (match $c (assumed $judgment $i) (op:list2 $i $judgment)))))
         (let $terms (collapse (match $c (given $tid $t) (op:list2 $tid $t)))
           (let $nodes (sort-atom (collapse (match $c (node $n $rule $kids) (node $n $rule $kids))))
             (let $_ (change-state! &ot:kernel-nodes (+ (get-state &ot:kernel-nodes) (size-atom $nodes)))
               (let $proof (ot:node-chain $nodes)
                 (let $hyps (ot:prem-chain $axioms)
                   (let $message (claim $id $root () () $hyps () () $goal $terms $proof)
                     (let $_ (t0:send-claim $message)
                       (let $_ (t0:run) (sent $id $axioms)))))))))))))

; The cone of theorem TH as a claim of the sequent SET |- CONCL.
(= (ot:publish $th $set $concl)
   (let $_ (ot:start-claim)
     (let $root (ot:th $th)
       (let $goal (hol.thm $set $concl)
         (case (ot:send-claim $root $goal)
           (((sent $id $axioms)
             (if (t0:is-accepted $id)
                 (let $r (ot:R)
                   (let $old (collapse (transform $r (once (take (by $th $reason))) gone))
                     (let $_ (add-atom $r (by $th (claim $id $axioms)))
                       (let $_ (add-atom &ot:X (exported $goal $id $axioms)) accepted))))
                 (refused $id (t0:outcome $id))))
            ($other (not-sent $other))))))))

; The claim |- (hol.tm T TY), from no hypothesis: (typing ID TY).
(= (ot:publish-typing $t)
   (let $_ (ot:start-claim)
     (let (typed $root $ty) (ot:tm $t)
       (case (ot:send-claim $root (hol.tm $t $ty))
         (((sent $id $axioms)
           (if (t0:is-accepted $id) (typing $id $ty) (refused $id)))
          ($other (not-sent $other)))))))

; ---- the article

(= (ot:begin $name)
   (let $_ (change-state! &ot:reader (new-space))
     (let $_ (change-state! &ot:article $name)
       (let $_ (change-state! &ot:depth 0)
         (let $_ (change-state! &ot:version 5)
         (let $_ (change-state! &ot:top none)
         (let $_ (change-state! &ot:claims 0)
           (let $_ (change-state! &ot:errors 0)
             (let $_ (change-state! &ot:exports 0)
               (let $_ (change-state! &ot:passed 0)
                 (change-state! &ot:kernel-nodes 0)))))))))))

(= (ot:end)
   (println!
     (article (get-state &ot:article)
       (exports (get-state &ot:exports))
       (passed (get-state &ot:passed))
       (errors (get-state &ot:errors))
       (claims (get-state &ot:claims))
       (nodes (get-state &ot:kernel-nodes))
       (stack (get-state &ot:depth)))))
