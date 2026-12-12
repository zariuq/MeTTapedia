; The shared operations: what the side conditions of every logic's rules compute.
;
; Classification: generic substrate.
;
; A term is an atom.  The one binder form is (bind A B): B is under one
; binder, whose bound variable is (idx 0) there; (idx k) is the k-th binder
; outward.  A claim's name is (t0:fv CODE) with CODE a negative integer, or
; (t0:fv CODE NAME ...) for a name over the names it depends on.  Every other
; expression is a node whose elements, the first included, are its fields.
;
; Each operation is total and has one answer: a check answers true or false,
; a computed value answers (some VALUE) or none.  The definitions by clauses
; they are meant to equal are LogicalFramework.Syntax (occursAt, abstractAt, substAt,
; openT, fvsOf) and LogicalFramework.Rules (openVal, abstractVal, substVal, unionOfOk,
; removeOfOk, singletonOfOk, imageOfOk, atomKindOk, Frame.dvOk).
;
; Binder operations go through the engine for abstract binding trees, with
; the signature below.  The engine leaves the first element of an expression
; alone when it is a symbol, where a term here counts it as a field; so an
; operation whose key is a symbol runs the plain definition (the op:*-plain
; equations) and every other key runs the engine.  The two routes are compared
; on the same inputs by tests/operations.metta.

(= (op:signature)
   (AbtSignatures (AbtSignature bind (Fields annotation body) (Bind1 body))))

; ---- lists (an expression read as the list of its elements)
;
; The dialect evaluates an expression whose first element is a variable as a
; call of whatever that variable holds.  No equation here or in the kernel
; writes such an expression: a list of values is built with cons-atom.

(= (op:list1 $a) (cons-atom $a ()))
(= (op:list2 $a $b) (let $tail (cons-atom $b ()) (cons-atom $a $tail)))
(= (op:list3 $a $b $c) (let $tail (op:list2 $b $c) (cons-atom $a $tail)))
(= (op:list4 $a $b $c $d) (let $tail (op:list3 $b $c $d) (cons-atom $a $tail)))
(= (op:list5 $a $b $c $d $e) (let $tail (op:list4 $b $c $d $e) (cons-atom $a $tail)))

(= (op:member $x $list)
   (case $list
     ((() false)
      ($_ (let ($head $tail) (decons-atom $list)
            (if (== $x $head) true (op:member $x $tail)))))))

; Every element of the first list is an element of the second.
(= (op:subset $xs $ys)
   (case $xs
     ((() true)
      ($_ (let ($head $tail) (decons-atom $xs)
            (if (op:member $head $ys) (op:subset $tail $ys) false))))))

(= (op:append $xs $ys)
   (case $xs
     ((() $ys)
      ($_ (let ($head $tail) (decons-atom $xs)
            (let $rest (op:append $tail $ys) (cons-atom $head $rest)))))))

; ---- the shapes of terms

; The sort of an atom: variable, expression, number, string, symbol, or
; other.  A name the dialect gives an operation (id, not, =) is a symbol
; here, as every atom that is no variable, expression, number or string is,
; the truth values excepted.
(= (op:sort $t)
   (case (get-metatype $t)
     ((Variable variable)
      (Expression expression)
      (Symbol symbol)
      (Grounded
       (case (get-type $t)
         ((Number number)
          (String string)
          (Bool other)
          ($_ symbol))))
      ($_ other))))

(= (op:is-expression $t) (== (get-metatype $t) Expression))
(= (op:is-symbol $t) (== (op:sort $t) symbol))

; A claim's name, plain or over other names.
(= (op:is-name $t)
   (if (op:is-expression $t)
       (if (== $t ()) false (== (car-atom $t) t0:fv))
       false))

(= (op:is-plain-name $t) (case $t (((t0:fv $code) true) ($_ false))))

(= (op:is-index $t) (case $t (((idx $k) true) ($_ false))))

(= (op:is-binder $t) (case $t (((bind $a $b) true) ($_ false))))

; A node that is an expression of the kernel's terms: not a bound variable,
; not a binder, not a name.
(= (op:is-node $t)
   (if (op:is-expression $t)
       (if (op:is-index $t) false
           (if (op:is-binder $t) false
               (not (op:is-name $t))))
       false))

; The engine's operations at this signature.  The signature is bound before
; each call: an engine call nested in another call's argument keeps its own
; arguments as written.
(= (op:engine-closed $d $t) (let $sig (op:signature) (__cetta_abt_scope_check $sig $d $t)))
(= (op:engine-close $x $t) (let $sig (op:signature) (__cetta_abt_close $sig $x $t)))
(= (op:engine-bind $x $t) (let $sig (op:signature) (__cetta_abt_bind $sig $x $t)))
(= (op:engine-shift $d $t) (let $sig (op:signature) (__cetta_abt_shift $sig $d 0 $t)))
(= (op:engine-open $v $t) (let $sig (op:signature) (__cetta_abt_subst $sig 0 $v $t)))

; Locally closed at depth d: every free bound variable is below d.
(= (op:closed-at $d $t) (op:engine-closed $d $t))

; ---- (differ X Y)

(= (op:differ $x $y) (not (== $x $y)))

; ---- occurrence: X, seen under the binders, is a subterm of T

(= (op:occurs $x $t)
   (if (op:is-symbol $x)
       (op:occurs-plain $x 0 $t)
       (if (op:closed-at 0 $x)
           (let $closed (op:engine-close $x $t) (not (== $closed $t)))
           (op:occurs-plain $x 0 $t))))

(= (op:occurs-plain $x $d $t)
   (if (let $seen (op:engine-shift $d $x) (== $seen $t)) true
       (case $t
         (((idx $k) false)
          ((bind $a $b)
           (if (op:occurs-plain $x $d $a) true (op:occurs-plain $x (+ $d 1) $b)))
          ($_ (if (op:is-expression $t) (op:occurs-in-fields $x $d $t) false))))))

(= (op:occurs-in-fields $x $d $fields)
   (case $fields
     ((() false)
      ($_ (let ($head $tail) (decons-atom $fields)
            (if (op:occurs-plain $x $d $head) true
                (op:occurs-in-fields $x $d $tail)))))))

; (absent-from X B)
(= (op:absent-from $x $b) (not (op:occurs $x $b)))

; ---- (is R (open B V)): the body B of a binder with V for its variable

(= (op:open $b $v)
   (if (op:closed-at 1 $b)
       (if (op:closed-at 0 $v)
           (let $opened (op:engine-open $v $b) (some $opened))
           none)
       none))

; ---- (is R (abstract X B)): B with X replaced by the variable of a new binder

(= (op:abstract $x $b)
   (if (op:closed-at 0 $x)
       (if (op:closed-at 0 $b)
           (if (op:is-symbol $x)
               (let $body (op:abstract-plain $x 0 $b) (some $body))
               (let $body (op:engine-bind $x $b) (some $body)))
           none)
       none))

; On closed X and B: no bound variable of B is free, so none moves.
(= (op:abstract-plain $x $d $t)
   (if (== $x $t) (idx $d)
       (case $t
         (((idx $k) $t)
          ((bind $a $b)
           (let $a2 (op:abstract-plain $x $d $a)
             (let $b2 (op:abstract-plain $x (+ $d 1) $b) (bind $a2 $b2))))
          ($_ (if (op:is-expression $t) (op:abstract-fields $x $d $t) $t))))))

(= (op:abstract-fields $x $d $fields)
   (case $fields
     ((() ())
      ($_ (let ($head $tail) (decons-atom $fields)
            (let $head2 (op:abstract-plain $x $d $head)
              (let $tail2 (op:abstract-fields $x $d $tail)
                (cons-atom $head2 $tail2))))))))

; ---- (is R (subst S B)): simultaneous replacement, outermost first

; S is ((KEY VALUE) ...); answers (some PAIRS) when it is, none otherwise.
(= (op:pairs $s)
   (if (op:is-node $s) (op:pairs-of $s) none))

(= (op:pairs-of $elements)
   (case $elements
     ((() (some ()))
      ($_ (let ($head $tail) (decons-atom $elements)
            (if (op:is-node $head)
                (case $head
                  ((($key $value)
                    (case (op:pairs-of $tail)
                      (((some $rest)
                        (let $pair (op:list2 $key $value)
                          (let $all (cons-atom $pair $rest) (some $all))))
                       (none none))))
                   ($_ none)))
                none))))))

(= (op:pairs-closed $pairs)
   (case $pairs
     ((() true)
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (if (op:closed-at 0 $key)
                (if (op:closed-at 0 $value) (op:pairs-closed $tail) false)
                false))))))

(= (op:subst $s $b)
   (case (op:pairs $s)
     (((some $pairs)
       (if (op:pairs-closed $pairs)
           (if (op:closed-at 0 $b) (let $result (op:replace $pairs $b) (some $result)) none)
           none))
      (none none))))

; The replacement on closed pairs and a closed term.  The engine binds one
; key at a time; that equals the simultaneous outermost-first replacement
; when no key is a symbol and no key occurs in another key.
(= (op:replace $pairs $t)
   (if (op:keys-apart $pairs)
       (let $bound (op:replace-keys $pairs $t) (op:replace-values $pairs $bound))
       (op:replace-plain $pairs $t)))

(= (op:keys-apart $pairs)
   (case $pairs
     ((() true)
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (if (op:is-symbol $key) false
                (if (op:key-apart $key $tail) (op:keys-apart $tail) false)))))))

; KEY and each later key: neither occurs in the other, unless they are equal.
(= (op:key-apart $key $pairs)
   (case $pairs
     ((() true)
      ($_ (let (($other $value) $tail) (decons-atom $pairs)
            (if (== $key $other) (op:key-apart $key $tail)
                (if (op:occurs $key $other) false
                    (if (op:occurs $other $key) false
                        (op:key-apart $key $tail)))))))))

; Each key in turn becomes the variable of a new outermost binder.
(= (op:replace-keys $pairs $t)
   (case $pairs
     ((() $t)
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $bound (op:engine-bind $key $t) (op:replace-keys $tail $bound)))))))

; The binders are opened innermost first: the last key's first.
(= (op:replace-values $pairs $t)
   (case $pairs
     ((() $t)
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (let $inner (op:replace-values $tail $t)
              (op:engine-open $value $inner)))))))

(= (op:lookup $pairs $t)
   (case $pairs
     ((() none)
      ($_ (let (($key $value) $tail) (decons-atom $pairs)
            (if (== $key $t) (some $value) (op:lookup $tail $t)))))))

(= (op:replace-plain $pairs $t)
   (case (op:lookup $pairs $t)
     (((some $value) $value)
      (none
       (case $t
         (((idx $k) $t)
          ((bind $a $b)
           (let $a2 (op:replace-plain $pairs $a)
             (let $b2 (op:replace-plain $pairs $b) (bind $a2 $b2))))
          ($_ (if (op:is-expression $t) (op:replace-fields $pairs $t) $t))))))))

(= (op:replace-fields $pairs $fields)
   (case $fields
     ((() ())
      ($_ (let ($head $tail) (decons-atom $fields)
            (let $head2 (op:replace-plain $pairs $head)
              (let $tail2 (op:replace-fields $pairs $tail)
                (cons-atom $head2 $tail2))))))))

; ---- finite sets: (set M ...) in any order, repetitions allowed

(= (op:members $s)
   (if (op:is-expression $s)
       (if (== $s ()) none
           (let ($head $tail) (decons-atom $s)
             (if (== $head set) (some $tail) none)))
       none))

; (union-of U G D)
(= (op:union-of $u $g $d)
   (case ((op:members $u) (op:members $g) (op:members $d))
     ((((some $us) (some $gs) (some $ds))
       (if (op:subset $us (op:append $gs $ds))
           (if (op:subset $gs $us) (op:subset $ds $us) false)
           false))
      ($_ false))))

; (remove-of R X G)
(= (op:remove-of $r $x $g)
   (case ((op:members $r) (op:members $g))
     ((((some $rs) (some $gs))
       (if (op:member $x $rs) false
           (if (op:subset $rs $gs)
               (let $with (cons-atom $x $rs) (op:subset $gs $with))
               false)))
      ($_ false))))

; (singleton-of S X)
(= (op:singleton-of $s $x)
   (case (op:members $s)
     (((some $ms) (if (== $ms ()) false (let $only (op:list1 $x) (op:subset $ms $only))))
      (none false))))

; (image-of H2 S H)
(= (op:image-of $h2 $s $h)
   (case ((op:members $h2) (op:pairs $s) (op:members $h))
     ((((some $ms2) (some $pairs) (some $ms))
       (if (op:pairs-closed $pairs)
           (if (op:all-closed $ms)
               (let $image (op:replace-each $pairs $ms)
                 (if (op:subset $image $ms2) (op:subset $ms2 $image) false))
               false)
           false))
      ($_ false))))

(= (op:all-closed $terms)
   (case $terms
     ((() true)
      ($_ (let ($head $tail) (decons-atom $terms)
            (if (op:closed-at 0 $head) (op:all-closed $tail) false))))))

(= (op:replace-each $pairs $terms)
   (case $terms
     ((() ())
      ($_ (let ($head $tail) (decons-atom $terms)
            (let $head2 (op:replace $pairs $head)
              (let $tail2 (op:replace-each $pairs $tail)
                (cons-atom $head2 $tail2))))))))

; ---- (atom-kind X K): symbol, number, string, or name

(= (op:atom-kind $x $k)
   (case $k
     ((symbol (op:is-symbol $x))
      (number (== (op:sort $x) number))
      (string (== (op:sort $x) string))
      (name (op:is-plain-name $x))
      ($_ false))))

; ---- the elements of a list value (E ...)

(= (op:elements $l) (if (op:is-node $l) (some $l) none))

; ---- the names occurring in a term, by their codes

(= (op:names $t)
   (if (op:is-expression $t)
       (if (op:is-name $t)
           (let ($head $tail) (decons-atom $t)
             (let ($code $over) (decons-atom $tail)
               (let $rest (op:names-in $over) (cons-atom $code $rest))))
           (op:names-in $t))
       ()))

(= (op:names-in $fields)
   (case $fields
     ((() ())
      ($_ (let ($head $tail) (decons-atom $fields)
            (op:append (op:names $head) (op:names-in $tail)))))))

; ---- (dv X Y) in a frame of declared pairs ((A B) ...) of plain names:
; every name of X and every name of Y differ and are declared distinct.

(= (op:dv $declared $x $y) (op:dv-all $declared (op:names $x) (op:names $y)))

(= (op:dv-all $declared $as $bs)
   (case $as
     ((() true)
      ($_ (let ($a $tail) (decons-atom $as)
            (if (op:dv-one $declared $a $bs) (op:dv-all $declared $tail $bs) false))))))

(= (op:dv-one $declared $a $bs)
   (case $bs
     ((() true)
      ($_ (let ($b $tail) (decons-atom $bs)
            (if (== $a $b) false
                (if (op:dv-declared $declared $a $b) (op:dv-one $declared $a $tail) false)))))))

(= (op:dv-declared $declared $a $b)
   (if (op:member ((t0:fv $a) (t0:fv $b)) $declared) true
       (op:member ((t0:fv $b) (t0:fv $a)) $declared)))

; ---- the side conditions as a rule's compiled source calls them
;
; A source is data that the transform step evaluates, and a term in it that
; has the shape of a call of the dialect would be called.  These entries take
; their arguments as written, so a term is never evaluated: a rule premise
; (differ (f $x) $y) compares the term (f X), whatever f is.

(: side:differ (-> Atom Atom %Undefined%))
(= (side:differ $x $y) (op:differ $x $y))
(: side:absent-from (-> Atom Atom %Undefined%))
(= (side:absent-from $x $b) (op:absent-from $x $b))
(: side:open (-> Atom Atom %Undefined%))
(= (side:open $b $v) (op:open $b $v))
(: side:abstract (-> Atom Atom %Undefined%))
(= (side:abstract $x $b) (op:abstract $x $b))
(: side:subst (-> Atom Atom %Undefined%))
(= (side:subst $s $b) (op:subst $s $b))
(: side:union-of (-> Atom Atom Atom %Undefined%))
(= (side:union-of $u $g $d) (op:union-of $u $g $d))
(: side:remove-of (-> Atom Atom Atom %Undefined%))
(= (side:remove-of $r $x $g) (op:remove-of $r $x $g))
(: side:singleton-of (-> Atom Atom %Undefined%))
(= (side:singleton-of $s $x) (op:singleton-of $s $x))
(: side:image-of (-> Atom Atom Atom %Undefined%))
(= (side:image-of $h2 $s $h) (op:image-of $h2 $s $h))
(: side:atom-kind (-> Atom Atom %Undefined%))
(= (side:atom-kind $x $k) (op:atom-kind $x $k))

; ---- the subterms of T that are expressions beginning with the symbol HEAD,
; outermost first; a subterm found is searched too.  (Added for the
; conditions of a definition: the free variables and the type variables of
; a term, in a syntax where each is an expression with its own head.)

(= (op:headed $head $t)
   (if (op:is-expression $t)
       (if (== $t ()) ()
           (if (== (car-atom $t) $head)
               (let $inner (op:headed-in $head (cdr-atom $t)) (cons-atom $t $inner))
               (op:headed-in $head $t)))
       ()))

(= (op:headed-in $head $fields)
   (case $fields
     ((() ())
      ($_ (let ($first $rest) (decons-atom $fields)
            (op:append (op:headed $head $first) (op:headed-in $head $rest)))))))
