; Lean 4 kernel exports (lean4export 3.1.0 NDJSON) read into the Lean kernel module's terms.
;
; Ingest: every line becomes one table atom, keyed by its id, in the order of the file:
;   (lk:n ID PRE STR) (lk:nn ID PRE K)        names: a string or a number after the prefix PRE
;   (lk:l ID NODE)                             levels: (l:succ A) (l:max A B) (l:imax A B) (l:param NAME)
;   (lk:e ID NODE)                             expressions, children by id:
;     (x:bvar K) (x:sort L) (x:const NAME (L ...)) (x:app F A) (x:lam T B) (x:pi T B)
;     (x:let T V B) (x:nat TEXT) (x:str TEXT) (x:proj NAME K S)
;   (lk:d SEQ KIND FIELDS)                     declarations, SEQ their position in the file
;   (lk:unread SEQ LINE)                       a line of no known kind
; Name 0 is the anonymous name and level 0 is zero; neither has a line.
;
; Materialize: a declaration's terms as trees in the module's syntax, its level parameters
; (names) replaced by their positions in its levelParams:
;   levels      (lv:zero) (lv:succ L) (lv:max L L) (lv:imax L L) (lv:param I)
;   expressions (e:bvar I) (e:sort L) (e:const N LS) (e:app F A) (e:lam T B) (e:pi T B)
;               (e:let T V B) (e:nat NUM) (e:str TEXT) (e:proj N I S); NUM is lk:num's binary form
;   level lists (lvs:nil) (lvs:cons L LS)
;   naturals    (nat:z) (nat:s N);  names: the export id in binary, least bit first,
;               (nm:nil) (nm:o N) (nm:i N); the export gives one id to each name.
; Binder names and binder information are not read: the kernel never observes them.

!(import! &self fs)
!(import! &self str)
!(import! &self json)

;; ---- ingest ----------------------------------------------------------------

(= (lk:ingest-file $path)
   (let $owner (fs:open-read $path)
     (let (fs:chunk $text $offset) (fs:read-chunk $owner 268435456)
       (let $closed (fs:close $owner)
         (let (LineSegmentsV1 $segments $pending) (str:line-segments $text true)
           (lk:ingest $segments 0))))))

(= (lk:ingest LNil $seq) $seq)
(= (lk:ingest (LCons (LinePartV1 $line $complete) $rest) $seq)
   (let $stored (lk:row $seq $line (json:parse $line))
     (lk:ingest $rest (+ $seq 1))))

(= (lk:row $seq $line $json)
   (case $json
     (((JsonObject ((JsonPair "in" $i) (JsonPair "str" (JsonObject ((JsonPair "pre" $p) (JsonPair "str" $s))))))
       (add-atom &self (lk:n $i $p $s)))
      ((JsonObject ((JsonPair "in" $i) (JsonPair "num" (JsonObject ((JsonPair "i" $k) (JsonPair "pre" $p))))))
       (add-atom &self (lk:nn $i $p $k)))
      ((JsonObject ((JsonPair "il" $i) (JsonPair "succ" $a)))
       (add-atom &self (lk:l $i (l:succ $a))))
      ((JsonObject ((JsonPair "il" $i) (JsonPair "max" (JsonArray $ab))))
       (let $a (index-atom $ab 0) (let $b (index-atom $ab 1) (add-atom &self (lk:l $i (l:max $a $b))))))
      ((JsonObject ((JsonPair "il" $i) (JsonPair "imax" (JsonArray $ab))))
       (let $a (index-atom $ab 0) (let $b (index-atom $ab 1) (add-atom &self (lk:l $i (l:imax $a $b))))))
      ((JsonObject ((JsonPair "il" $i) (JsonPair "param" $n)))
       (add-atom &self (lk:l $i (l:param $n))))
      ((JsonObject ((JsonPair "bvar" $k) (JsonPair "ie" $i)))
       (add-atom &self (lk:e $i (x:bvar $k))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "sort" $l)))
       (add-atom &self (lk:e $i (x:sort $l))))
      ((JsonObject ((JsonPair "const" (JsonObject ((JsonPair "name" $n) (JsonPair "us" (JsonArray $us))))) (JsonPair "ie" $i)))
       (add-atom &self (lk:e $i (x:const $n $us))))
      ((JsonObject ((JsonPair "app" (JsonObject ((JsonPair "arg" $a) (JsonPair "fn" $f)))) (JsonPair "ie" $i)))
       (add-atom &self (lk:e $i (x:app $f $a))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "lam" (JsonObject ((JsonPair "binderInfo" $bi) (JsonPair "body" $b) (JsonPair "name" $x) (JsonPair "type" $t))))))
       (add-atom &self (lk:e $i (x:lam $t $b))))
      ((JsonObject ((JsonPair "forallE" (JsonObject ((JsonPair "binderInfo" $bi) (JsonPair "body" $b) (JsonPair "name" $x) (JsonPair "type" $t)))) (JsonPair "ie" $i)))
       (add-atom &self (lk:e $i (x:pi $t $b))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "letE" (JsonObject ((JsonPair "body" $b) (JsonPair "name" $x) (JsonPair "nondep" $nd) (JsonPair "type" $t) (JsonPair "value" $v))))))
       (add-atom &self (lk:e $i (x:let $t $v $b))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "natVal" $s)))
       (add-atom &self (lk:e $i (x:nat $s))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "strVal" $s)))
       (add-atom &self (lk:e $i (x:str $s))))
      ((JsonObject ((JsonPair "ie" $i) (JsonPair "proj" (JsonObject ((JsonPair "idx" $k) (JsonPair "struct" $s) (JsonPair "typeName" $n))))))
       (add-atom &self (lk:e $i (x:proj $n $k $s))))
      ((JsonObject ((JsonPair $kind $fields)))
       (if (lk:decl-kind $kind) (add-atom &self (lk:d $seq $kind $fields)) (add-atom &self (lk:unread $seq $line))))
      ($other
       (add-atom &self (lk:unread $seq $line))))))

(= (lk:decl-kind $k)
   (or (== $k "axiom") (or (== $k "def") (or (== $k "thm") (or (== $k "opaque")
       (or (== $k "quot") (== $k "inductive")))))))

;; ---- materialize --------------------------------------------------------------

(= (lk:unary $k) (if (== $k 0) (nat:z) (nat:s (lk:unary (- $k 1)))))

; A natural in binary, as mathlib's Num: (num:zero) or (num:pos P), P built from (pos:one),
; (pos:bit0 P) = 2P and (pos:bit1 P) = 2P+1, the outermost constructor the least bit. Canonical
; by construction. Used for fuel, chain budgets and Nat literals.
(= (lk:num $n) (if (== $n 0) (num:zero) (num:pos (lk:pos $n))))
(= (lk:pos $n)
   (if (== $n 1) (pos:one)
       (let $half (/ (- $n (% $n 2)) 2)
         (if (== (% $n 2) 0) (pos:bit0 (lk:pos $half)) (pos:bit1 (lk:pos $half))))))
(= (lk:num-value (num:zero)) 0)
(= (lk:num-value (num:pos $p)) (lk:pos-value $p))
(= (lk:pos-value (pos:one)) 1)
(= (lk:pos-value (pos:bit0 $p)) (* 2 (lk:pos-value $p)))
(= (lk:pos-value (pos:bit1 $p)) (+ 1 (* 2 (lk:pos-value $p))))

(= (lk:name $n)
   (if (== $n 0) (nm:nil)
       (let $half (/ (- $n (% $n 2)) 2)
         (if (== (% $n 2) 0) (nm:o (lk:name $half)) (nm:i (lk:name $half))))))

; The position of the level parameter NAME among PS (a list of name ids). A name PS lacks, which
; KernelRead refuses to read, is read as the position past PS: no well-formed level of the
; declaration has it, so the checker refuses what mentions it.
(= (lk:position $ps $n $k)
   (if (== $ps ()) (lk:unary $k)
       (if (== (car-atom $ps) $n) (lk:unary $k) (lk:position (cdr-atom $ps) $n (+ $k 1)))))

(= (lk:level $ps $i)
   (if (== $i 0) (lv:zero) (lk:level-node $ps (match &self (lk:l $i $node) $node))))

(= (lk:level-node $ps $node)
   (case $node
     (((l:succ $a) (lv:succ (lk:level $ps $a)))
      ((l:max $a $b) (lv:max (lk:level $ps $a) (lk:level $ps $b)))
      ((l:imax $a $b) (lv:imax (lk:level $ps $a) (lk:level $ps $b)))
      ((l:param $n) (lv:param (lk:position $ps $n 0))))))

(= (lk:levels $ps $us)
   (if (== $us ()) (lvs:nil) (lvs:cons (lk:level $ps (car-atom $us)) (lk:levels $ps (cdr-atom $us)))))

(= (lk:expr $ps $i) (lk:expr-node $ps (match &self (lk:e $i $node) $node)))

(= (lk:expr-node $ps $node)
   (case $node
     (((x:bvar $k) (e:bvar (lk:unary $k)))
      ((x:sort $l) (e:sort (lk:level $ps $l)))
      ((x:const $n $us) (e:const (lk:name $n) (lk:levels $ps $us)))
      ((x:app $f $a) (e:app (lk:expr $ps $f) (lk:expr $ps $a)))
      ((x:lam $t $b) (e:lam (lk:expr $ps $t) (lk:expr $ps $b)))
      ((x:pi $t $b) (e:pi (lk:expr $ps $t) (lk:expr $ps $b)))
      ((x:let $t $v $b) (e:let (lk:expr $ps $t) (lk:expr $ps $v) (lk:expr $ps $b)))
      ((x:nat $s) (e:nat (lk:num (json:parse $s))))
      ((x:str $s) (e:str $s))
      ((x:proj $n $k $s) (e:proj (lk:name $n) (lk:unary $k) (lk:expr $ps $s))))))

;; ---- names as text, for reports -------------------------------------------------

(= (lk:name-text $n)
   (if (== $n 0) ""
       (let $strs (collapse (match &self (lk:n $n $p $s) (s $p $s)))
         (if (== $strs ())
             (let (k $p $k) (match &self (lk:nn $n $p $k) (k $p $k))
               (lk:join (lk:name-text $p) (repr $k)))
             (let (s $p $s) (car-atom $strs) (lk:join (lk:name-text $p) $s))))))

(= (lk:join $pre $s) (if (== $pre "") $s (str:concat $pre (str:concat "." $s))))

;; ---- declarations ---------------------------------------------------------------

; A declaration's level parameters (name ids), type and value, materialized.
(= (lk:params $f) (case (json:get $f "levelParams") (((JsonArray $ps) $ps))))
(= (lk:type-of $f) (lk:expr (lk:params $f) (json:get $f "type")))
(= (lk:value-of $f) (lk:expr (lk:params $f) (json:get $f "value")))

; The declarations: ((lk:d SEQ KIND FIELDS) ...).
(= (lk:decls) (collapse (match &self (lk:d $s $k $f) (lk:d $s $k $f))))

;; ---- inductive blocks, read as the specification's InductDecl ------------------
;
; As KernelRead section 4, over the terms above. Results are (lk:ok VALUE) or (lk:err MESSAGE).
;   (ind:decl UVARS PARAMS TYPES)                     InductDecl
;   (ity:mk NAME TYPE INDICES LEVEL CTORS (cont:none)) InductiveType
;   (ctor:mk NAME PARAMS FIELDS RET)                  Constructor
;   (field:mk DOM TYPE LEVEL KIND)                    Field; KIND (fk:nonrec) or (fk:rec XS J IS)
;   lists (es:nil) (es:cons E ES), and likewise itys, ctors, fields
; A field's level is the level of the sort its domain lies in, in the context of the binders
; before it (outermost first). As in KernelRead it is a claim, which the block's check verifies,
; so a wrong one is refused, never admitted. The reader asks (lk:field-level LEVELS CTX DOM) of
; the LEVELS its caller passes, (lk:level-source SOURCE U UNSAFE) with the block's universe parameter
; count and safety, and gets (lk:ok LEVEL) or (lk:err MESSAGE); the binding answers it.
;
; The kernel consumes the type annotations of every binder it makes for a block (inductive.cpp,
; mk_local_decl_for): the block's parameters, each type former's indices, each field's type and
; the binders of a recursive field. A constructor's parameters, a field's domain, a type former's
; type and a constructor's result are read as written, and the block's check compares them with
; the consumed ones.

(= (lk:es-from $xs)
   (if (== $xs ()) (es:nil) (es:cons (car-atom $xs) (lk:es-from (cdr-atom $xs)))))
(= (lk:es-append (es:nil) $ys) $ys)
(= (lk:es-append (es:cons $x $xs) $ys) (es:cons $x (lk:es-append $xs $ys)))
(= (lk:es-drop $n $xs)
   (if (== $n 0) $xs (case $xs (((es:cons $x $rest) (lk:es-drop (- $n 1) $rest)) ((es:nil) (es:nil))))))
(= (lk:es-snoc $xs $x) (lk:es-append $xs (es:cons $x (es:nil))))
(= (lk:es-length (es:nil) $k) $k)
(= (lk:es-length (es:cons $x $xs) $k) (lk:es-length $xs (+ $k 1)))
(= (lk:es-first (es:cons $x $xs)) $x)

; Lean's Expr.consumeTypeAnnotations: optParam T D, autoParam T D, outParam T and semiOutParam T
; give T, again while the head is one of them. The runner stores (lk:annotation NAME ARITY) for
; those the export names.
(= (lk:consume $e)
   (let (lk:spine $h $args) (lk:spine-of $e)
     (case $h
       (((e:const $n $us)
         (case (collapse (match &self (lk:annotation $n $k) $k))
           ((($k) (if (== (lk:es-length $args 0) $k) (lk:consume (lk:es-first $args)) $e))
            ($other $e))))
        ($other $e)))))
(= (lk:consume-all (es:nil)) (es:nil))
(= (lk:consume-all (es:cons $e $es)) (es:cons (lk:consume $e) (lk:consume-all $es)))

; The first N products of a term: (lk:peeled BINDER-TYPES BODY), or (lk:err ...).
(= (lk:peel-n $n $ty)
   (if (== $n 0) (lk:peeled (es:nil) $ty)
       (case $ty
         (((e:pi $a $b)
           (case (lk:peel-n (- $n 1) $b)
             (((lk:peeled $ps $r) (lk:peeled (es:cons $a $ps) $r))
              ($e $e))))
          ($other (lk:err "fewer parameters than the block declares"))))))

; All the products of a term.
(= (lk:peel-all $ty)
   (case $ty
     (((e:pi $a $b) (let (lk:peeled $ps $r) (lk:peel-all $b) (lk:peeled (es:cons $a $ps) $r)))
      ($other (lk:peeled (es:nil) $ty)))))

; A term as its head and its arguments: (lk:spine HEAD ARGS).
(= (lk:spine-of $e) (lk:spine-acc $e (es:nil)))
(= (lk:spine-acc $e $args)
   (case $e
     (((e:app $f $a) (lk:spine-acc $f (es:cons $a $args)))
      ($other (lk:spine $e $args)))))

; The position of NAME among the block's type names (an es-style list of names), or none.
(= (lk:type-index (es:nil) $n $k) (lk:none))
(= (lk:type-index (es:cons $m $rest) $n $k)
   (if (== $m $n) (lk:some $k) (lk:type-index $rest $n (+ $k 1))))

; A field is recursive when its type (annotations consumed) is ∀ xs, I params is for the J-th
; type former I of the block.
(= (lk:field-kind $names $np $ty)
   (let (lk:peeled $xs $body) (lk:peel-all $ty)
     (let (lk:spine $head $args) (lk:spine-of $body)
       (case $head
         (((e:const $n $us)
           (case (lk:type-index $names $n 0)
             (((lk:some $j) (fk:rec (lk:consume-all $xs) (lk:unary $j) (lk:es-drop $np $args)))
              ((lk:none) (fk:nonrec)))))
          ($other (fk:nonrec)))))))

; The fields of a constructor whose binders so far are CTX: (lk:ok FIELDS) or (lk:err ...).
(= (lk:read-fields $levels $names $np $ctx (es:nil)) (lk:ok (fields:nil)))
(= (lk:read-fields $levels $names $np $ctx (es:cons $d $ds))
   (case (lk:field-level $levels $ctx $d)
     (((lk:ok $lv)
       (let $ty (lk:consume $d)
         (case (lk:read-fields $levels $names $np (lk:es-snoc $ctx $d) $ds)
           (((lk:ok $fs) (lk:ok (fields:cons (field:mk $d $ty $lv (lk:field-kind $names $np $ty)) $fs)))
            ($e $e)))))
      ($e $e))))

(= (lk:read-ctor $levels $ps $names $np $tn $c)
   (let $ty (lk:expr $ps (json:get $c "type"))
     (case (lk:peel-n $np $ty)
       (((lk:peeled $params $rest)
         (let (lk:peeled $doms $res) (lk:peel-all $rest)
           (let (lk:spine $head $args) (lk:spine-of $res)
             (case $head
               (((e:const $n $us)
                 (if (== $n $tn)
                     (case (lk:read-fields $levels $names $np $params $doms)
                       (((lk:ok $fs)
                         (lk:ok (ctor:mk (lk:name (json:get $c "name")) $params $fs (lk:es-drop $np $args))))
                        ($e $e)))
                     (lk:err "a constructor does not construct its type")))
                ($other (lk:err "a constructor does not construct its type")))))))
        ($e $e)))))

; The constructor record named N among the block's constructor records.
(= (lk:ctor-record $cs $n)
   (if (== (json:get (car-atom $cs) "name") $n) (car-atom $cs) (lk:ctor-record (cdr-atom $cs) $n)))

(= (lk:read-ctors $levels $ps $names $np $tn $crecs $cnames)
   (if (== $cnames ()) (lk:ok (ctors:nil))
       (case (lk:read-ctor $levels $ps $names $np $tn (lk:ctor-record $crecs (car-atom $cnames)))
         (((lk:ok $c)
           (case (lk:read-ctors $levels $ps $names $np $tn $crecs (cdr-atom $cnames))
             (((lk:ok $cs) (lk:ok (ctors:cons $c $cs)))
              ($e $e))))
          ($e $e)))))

(= (lk:read-type $levels $ps $names $np $crecs $t)
   (let $tn (lk:name (json:get $t "name"))
     (let $ty (lk:expr $ps (json:get $t "type"))
       (case (lk:peel-n $np $ty)
         (((lk:peeled $params $rest)
           (let (lk:peeled $indices $res) (lk:peel-all $rest)
             (case $res
               (((e:sort $l)
                 (case (json:get $t "ctors")
                   (((JsonArray $cnames)
                     (case (lk:read-ctors $levels $ps $names $np $tn $crecs $cnames)
                       (((lk:ok $cs) (lk:ok (ity:mk $tn $ty (lk:consume-all $indices) $l $cs (cont:none))))
                        ($e $e)))))))
                ($other (lk:err "a type former is not a family of sorts"))))))
          ($e $e))))))

(= (lk:read-types $levels $ps $names $np $crecs $ts)
   (if (== $ts ()) (lk:ok (itys:nil))
       (case (lk:read-type $levels $ps $names $np $crecs (car-atom $ts))
         (((lk:ok $t)
           (case (lk:read-types $levels $ps $names $np $crecs (cdr-atom $ts))
             (((lk:ok $rest) (lk:ok (itys:cons $t $rest)))
              ($e $e))))
          ($e $e)))))

(= (lk:type-names $ts)
   (if (== $ts ()) (es:nil)
       (es:cons (lk:name (json:get (car-atom $ts) "name")) (lk:type-names (cdr-atom $ts)))))

; A block (the FIELDS of an "inductive" line), its fields' levels from SOURCE:
; (lk:ok (lk:block UNSAFE INDDECL)) or (lk:err ...). A nested block is refused, as
; KernelRead.readBlock refuses it.
(= (lk:read-block $source $f)
   (let (JsonArray $ts) (json:get $f "types")
     (let (JsonArray $crecs) (json:get $f "ctors")
       (let $t0 (car-atom $ts)
         (let $ps (lk:params $t0)
           (let $np (json:get $t0 "numParams")
             (if (== (json:get $t0 "numNested") 0)
                 (case (lk:peel-n $np (lk:expr $ps (json:get $t0 "type")))
                   (((lk:peeled $params $rest)
                     (let $u (lk:unary (size-atom $ps))
                       (case (lk:read-types (lk:level-source $source $u (json:get $t0 "isUnsafe"))
                                            $ps (lk:type-names $ts) $np $crecs $ts)
                         (((lk:ok $types)
                           (lk:ok (lk:block (json:get $t0 "isUnsafe")
                                            (ind:decl $u (lk:consume-all $params) $types))))
                          ($e $e)))))
                    ($e $e)))
                 (lk:err "nested block"))))))))

;; ---- constant records, as Spec's ConstInfo ---------------------------------------
;
; As KernelRead.readConst. Spec's constructors with the prefix ci, KernelPrim's Bool, Names and Nat:
;   (ci:axiomInfo N U T UNSAFE) (ci:defnInfo N U T V SAFETY) (ci:thmInfo N U T V)
;   (ci:opaqueInfo N U T V UNSAFE) (ci:quotInfo N U T KIND)
;   (ci:inductInfo N U T NPARAMS NINDICES NNESTED ALL CTORS ISREC ISREFLEXIVE UNSAFE)
;   (ci:ctorInfo N U T INDUCT CIDX NPARAMS NFIELDS UNSAFE)
;   (ci:recInfo N U T ALL NPARAMS NINDICES NMOTIVES NMINORS RULES K UNSAFE), RULES of (rr:mk CTOR NFIELDS RHS)
; SAFETY (safety:safe) (safety:unsafe) (safety:partial); KIND (qk:type) (qk:ctor) (qk:lift) (qk:ind).

(= (lk:bool $b) (if (== $b true) (bool:t) (bool:f)))

(= (lk:names $ids)
   (if (== $ids ()) (names:nil) (names:cons (lk:name (car-atom $ids)) (lk:names (cdr-atom $ids)))))
(= (lk:names-of $f $key) (let (JsonArray $ids) (json:get $f $key) (lk:names $ids)))

(= (lk:nat-of $f $key) (lk:unary (json:get $f $key)))
(= (lk:uvars $f) (lk:unary (size-atom (lk:params $f))))

(= (lk:safety $s)
   (if (== $s "safe") (safety:safe) (if (== $s "unsafe") (safety:unsafe) (safety:partial))))
(= (lk:quot-kind $s)
   (if (== $s "type") (qk:type) (if (== $s "ctor") (qk:ctor) (if (== $s "lift") (qk:lift) (qk:ind)))))

(= (lk:rules $ps $rs)
   (if (== $rs ()) (rules:nil)
       (let $r (car-atom $rs)
         (rules:cons (rr:mk (lk:name (json:get $r "ctor")) (lk:nat-of $r "nfields")
                            (lk:expr $ps (json:get $r "rhs")))
                     (lk:rules $ps (cdr-atom $rs))))))

(= (lk:induct-record $t)
   (ci:inductInfo (lk:name (json:get $t "name")) (lk:uvars $t) (lk:type-of $t)
     (lk:nat-of $t "numParams") (lk:nat-of $t "numIndices") (lk:nat-of $t "numNested")
     (lk:names-of $t "all") (lk:names-of $t "ctors")
     (lk:bool (json:get $t "isRec")) (lk:bool (json:get $t "isReflexive"))
     (lk:bool (json:get $t "isUnsafe"))))

(= (lk:ctor-info $c)
   (ci:ctorInfo (lk:name (json:get $c "name")) (lk:uvars $c) (lk:type-of $c)
     (lk:name (json:get $c "induct")) (lk:nat-of $c "cidx") (lk:nat-of $c "numParams")
     (lk:nat-of $c "numFields") (lk:bool (json:get $c "isUnsafe"))))

(= (lk:rec-record $r)
   (let (JsonArray $rs) (json:get $r "rules")
     (ci:recInfo (lk:name (json:get $r "name")) (lk:uvars $r) (lk:type-of $r)
       (lk:names-of $r "all") (lk:nat-of $r "numParams") (lk:nat-of $r "numIndices")
       (lk:nat-of $r "numMotives") (lk:nat-of $r "numMinors") (lk:rules (lk:params $r) $rs)
       (lk:bool (json:get $r "k")) (lk:bool (json:get $r "isUnsafe")))))

(= (lk:map-records $kind $xs)
   (if (== $xs ()) ()
       (let $head (lk:record-of $kind (car-atom $xs))
         (let $tail (lk:map-records $kind (cdr-atom $xs)) (cons-atom $head $tail)))))
(= (lk:record-of type $x) (lk:induct-record $x))
(= (lk:record-of ctor $x) (lk:ctor-info $x))
(= (lk:record-of rec $x) (lk:rec-record $x))

; The records of a declaration line, as a tuple of ConstInfo: an inductive line gives its type
; formers, constructors and recursors, in that order; any other line gives one record.
(= (lk:records $kind $f)
   (if (== $kind "inductive")
       (let (JsonArray $ts) (json:get $f "types")
         (let (JsonArray $cs) (json:get $f "ctors")
           (let (JsonArray $rs) (json:get $f "recs")
             (let $a (lk:map-records type $ts)
               (let $b (lk:map-records ctor $cs)
                 (let $c (lk:map-records rec $rs)
                   (let $ab (union-atom $a $b) (union-atom $ab $c))))))))
       (cons-atom (lk:record $kind $f) ())))

(= (lk:record $kind $f)
   (let $n (lk:name (json:get $f "name"))
     (let $u (lk:uvars $f)
       (if (== $kind "axiom") (ci:axiomInfo $n $u (lk:type-of $f) (lk:bool (json:get $f "isUnsafe")))
       (if (== $kind "def") (ci:defnInfo $n $u (lk:type-of $f) (lk:value-of $f) (lk:safety (json:get $f "safety")))
       (if (== $kind "thm") (ci:thmInfo $n $u (lk:type-of $f) (lk:value-of $f))
       (if (== $kind "opaque") (ci:opaqueInfo $n $u (lk:type-of $f) (lk:value-of $f) (lk:bool (json:get $f "isUnsafe")))
       (ci:quotInfo $n $u (lk:type-of $f) (lk:quot-kind (json:get $f "kind"))))))))))
