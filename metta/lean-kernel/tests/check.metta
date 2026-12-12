; LeanKernel.module's checker on hand-made terms: the search, then declarations.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment holds one axiom, named 6: (lk:const NAME RECORD)
(lk:const (nm:o (nm:i (nm:i (nm:nil)))) (ci:axiomInfo (nm:o (nm:i (nm:i (nm:nil)))) (nat:z) (e:sort (lv:zero)) (bool:f)))

; the checker's parameters: no extensions, no equations, no arithmetic, U parameters, safe
(= (lkt:kx $env $u) (kx (bool:f) (pg:semEqZero) $env (eqns:nil) (ops:nil) $u (safety:safe)))
(= (lkt:four) (num:pos (pos:bit0 (pos:bit0 (pos:one)))))
(= (lkt:synth $k $f $a $b) (lkt:ev (chk:run $k $f (task:synth (lds:nil) $a $b))))

; id.{u} : (α : Sort u) → α → α := fun α a => a, named 1
(= (lkt:idT) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:bvar (nat:s (nat:z))))))
(= (lkt:idV) (e:lam (e:sort (lv:param (nat:z))) (e:lam (e:bvar (nat:z)) (e:bvar (nat:z)))))
(= (lkt:idCI) (ci:defnInfo (nm:i (nm:nil)) (nat:s (nat:z)) (lkt:idT) (lkt:idV) (safety:safe)))
(= (lkt:withId) (env:ext (lkt:idCI) (env:host)))

; ---- the search

; Sort 0 : Sort 1
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four) (e:sort (lv:zero)) (e:sort (lv:zero)))
   (res:ok (e:sort (lv:succ (lv:zero)))))
; at fuel 0 the search ends without an answer
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (num:zero) (e:sort (lv:zero)) (e:sort (lv:zero))) (res:out))
; Sort 0 → Sort 0 : Sort (imax 1 1)
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four)
         (e:pi (e:sort (lv:zero)) (e:sort (lv:zero))) (e:pi (e:sort (lv:zero)) (e:sort (lv:zero))))
   (res:ok (e:sort (lv:imax (lv:succ (lv:zero)) (lv:succ (lv:zero))))))
; id's type at a level parameter, and id itself
!(test (let $t (lkt:idT) (lkt:synth (lkt:kx (env:host) (nat:s (nat:z))) (lkt:four) $t $t))
   (res:ok (e:sort (lv:imax (lv:succ (lv:param (nat:z))) (lv:imax (lv:param (nat:z)) (lv:param (nat:z)))))))
!(test (let $v (lkt:idV) (lkt:synth (lkt:kx (env:host) (nat:s (nat:z))) (lkt:four) $v $v))
   (res:ok (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))))
; an axiom of the host's environment
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four)
         (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)))
   (res:ok (e:sort (lv:zero))))
; id.{1} (Sort 0) : Sort 0 → Sort 0
!(test (let $e (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:sort (lv:zero)))
         (lkt:synth (lkt:kx (lkt:withId) (nat:z)) (lkt:four) $e $e))
   (res:ok (e:pi (e:sort (lv:zero)) (e:sort (lv:zero)))))
; id.{2} (Sort 1) (Sort 0) ≡ Sort 0 : Sort 1, by delta, then beta twice
!(test (lkt:synth (lkt:kx (lkt:withId) (nat:z)) (lkt:four)
         (e:app (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:succ (lv:zero))) (lvs:nil)))
                       (e:sort (lv:succ (lv:zero))))
                (e:sort (lv:zero)))
         (e:sort (lv:zero)))
   (res:ok (e:sort (lv:succ (lv:zero)))))
; refused: Sort 0 is no function
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four)
         (e:app (e:sort (lv:zero)) (e:sort (lv:zero))) (e:app (e:sort (lv:zero)) (e:sort (lv:zero))))
   (res:no))
; refused: a variable out of scope
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four) (e:bvar (nat:z)) (e:bvar (nat:z))) (res:no))
; refused: an unknown constant
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four)
         (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)))
   (res:no))
; refused: id at a level outside the declaration's scope
!(test (let $e (e:const (nm:i (nm:nil)) (lvs:cons (lv:param (nat:z)) (lvs:nil)))
         (lkt:synth (lkt:kx (lkt:withId) (nat:z)) (lkt:four) $e $e))
   (res:no))
; refused: Sort 0 and Sort 1 differ
!(test (lkt:synth (lkt:kx (env:host) (nat:z)) (lkt:four) (e:sort (lv:zero)) (e:sort (lv:succ (lv:zero)))) (res:no))
; refused: fun α a => α does not have id's type
!(test (let* (($t (lkt:idT))
              ($v (e:lam (e:sort (lv:param (nat:z))) (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))))
         (lkt:ev (chk:checkRes (lkt:kx (env:host) (nat:s (nat:z))) (lkt:four) (lds:nil) $v $v $t)))
   (res:no))

; ---- declarations

(= (lkt:decl $env $allowUnsafe $d)
   (lkt:ev (decl:check (bool:f) (pg:semEqZero) (pol:mk $allowUnsafe (bool:f) (opt:none)) $env (eqns:nil) (ops:nil)
                       (lkt:four) $d)))

; id checks
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:decl (env:host) (bool:f) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe))))
   (bool:t))
; a second id under a taken name does not
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)) ($e (lkt:withId)))
         (lkt:decl $e (bool:f) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe))))
   (bool:f))
; fun α a => α at id's type does not
!(test (let* (($t (lkt:idT)) ($v (e:lam (e:sort (lv:param (nat:z))) (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))))
         (lkt:decl (env:host) (bool:f) (d:defn (nm:o (nm:i (nm:nil))) (nat:s (nat:z)) $t $v (safety:safe))))
   (bool:f))
; an axiom P : Prop
!(test (lkt:decl (env:host) (bool:f) (d:axiom (nm:i (nm:i (nm:nil))) (nat:z) (e:sort (lv:zero)) (bool:f))) (bool:t))
; an axiom at a level parameter it does not declare
!(test (lkt:decl (env:host) (bool:f) (d:axiom (nm:i (nm:i (nm:nil))) (nat:z) (e:sort (lv:param (nat:z))) (bool:f)))
   (bool:f))
; an unsafe axiom, refused unless the policy allows unsafe declarations
!(test (lkt:decl (env:host) (bool:f) (d:axiom (nm:i (nm:i (nm:nil))) (nat:z) (e:sort (lv:zero)) (bool:t))) (bool:f))
!(test (lkt:decl (env:host) (bool:t) (d:axiom (nm:i (nm:i (nm:nil))) (nat:z) (e:sort (lv:zero)) (bool:t))) (bool:t))
; a theorem: ∀ p : Prop, p → p, proved by fun p h => h
!(test (let* (($t (e:pi (e:sort (lv:zero)) (e:pi (e:bvar (nat:z)) (e:bvar (nat:s (nat:z))))))
              ($v (e:lam (e:sort (lv:zero)) (e:lam (e:bvar (nat:z)) (e:bvar (nat:z))))))
         (lkt:decl (env:host) (bool:f) (d:thm (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) $t $v)))
   (bool:t))
; id's statement is no proposition: no theorem
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:decl (env:host) (bool:f) (d:thm (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) $t $v)))
   (bool:f))
; an opaque constant Sort 0 : Sort 1
!(test (lkt:decl (env:host) (bool:f) (d:opaque (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (bool:f)))
   (bool:t))
; an unsafe definition: refused by the default policy, checked at unsafe when allowed
!(test (lkt:decl (env:host) (bool:f) (d:defn (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (safety:unsafe)))
   (bool:f))
!(test (lkt:decl (env:host) (bool:t) (d:defn (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (safety:unsafe)))
   (bool:t))
; an unsafe definition whose value is not closed
!(test (lkt:decl (env:host) (bool:t) (d:defn (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:succ (lv:zero))) (e:bvar (nat:z)) (safety:unsafe)))
   (bool:f))
; at fuel 0 nothing checks
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:ev (decl:check (bool:f) (pg:semEqZero) (pol:mk (bool:f) (bool:f) (opt:none)) (env:host) (eqns:nil) (ops:nil)
                             (num:zero) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe)))))
   (bool:f))

; ---- blocks of mutual definitions

(= (lkt:declP $env $allowUnsafe $allowPartial $d)
   (lkt:ev (decl:check (bool:f) (pg:semEqZero) (pol:mk $allowUnsafe $allowPartial (opt:none)) $env (eqns:nil)
                       (ops:nil) (lkt:four) $d)))
; Sort 0 → Sort 0, and fun p => C p for a constant C
(= (lkt:pp) (e:pi (e:sort (lv:zero)) (e:sort (lv:zero))))
(= (lkt:callV $c) (e:lam (e:sort (lv:zero)) (e:app (e:const $c (lvs:nil)) (e:bvar (nat:z)))))
; names 9, 10 and 11
(= (lkt:n9) (nm:i (nm:o (nm:o (nm:i (nm:nil))))))
(= (lkt:n10) (nm:o (nm:i (nm:o (nm:i (nm:nil))))))
(= (lkt:n11) (nm:i (nm:i (nm:o (nm:i (nm:nil))))))
; partial def f : Sort 0 → Sort 0 := fun p => f p, a block of one, at safety S
(= (lkt:loop $s) (d:mutual (nat:z) $s (defs:cons (def:mk (lkt:n9) (lkt:pp) (lkt:callV (lkt:n9))) (defs:nil))))
; unsafe def g := fun p => h p, unsafe def h := fun p => g p
(= (lkt:pair) (d:mutual (nat:z) (safety:unsafe)
                (defs:cons (def:mk (lkt:n10) (lkt:pp) (lkt:callV (lkt:n11)))
                  (defs:cons (def:mk (lkt:n11) (lkt:pp) (lkt:callV (lkt:n10))) (defs:nil)))))
(= (lkt:one $n $t $v) (d:mutual (nat:z) (safety:partial) (defs:cons (def:mk $n $t $v) (defs:nil))))

; a partial definition calling itself checks, with the policy allowing partial definitions
!(test (lkt:declP (env:host) (bool:f) (bool:t) (lkt:loop (safety:partial))) (bool:t))
!(test (lkt:declP (env:host) (bool:f) (bool:f) (lkt:loop (safety:partial))) (bool:f))
; a block at safe is not a block of mutual definitions
!(test (lkt:declP (env:host) (bool:t) (bool:t) (lkt:loop (safety:safe))) (bool:f))
; two unsafe definitions calling each other check when unsafe ones are allowed
!(test (lkt:declP (env:host) (bool:t) (bool:f) (lkt:pair)) (bool:t))
!(test (lkt:declP (env:host) (bool:f) (bool:t) (lkt:pair)) (bool:f))
; an empty block, two members of one name, a taken name, a value not closed, a value of
; another type
!(test (lkt:declP (env:host) (bool:t) (bool:t) (d:mutual (nat:z) (safety:partial) (defs:nil))) (bool:f))
!(test (lkt:declP (env:host) (bool:t) (bool:t)
         (d:mutual (nat:z) (safety:partial)
           (defs:cons (def:mk (lkt:n9) (lkt:pp) (lkt:callV (lkt:n9)))
             (defs:cons (def:mk (lkt:n9) (lkt:pp) (lkt:callV (lkt:n9))) (defs:nil)))))
   (bool:f))
!(test (lkt:declP (env:host) (bool:t) (bool:t) (lkt:one (nm:o (nm:i (nm:i (nm:nil)))) (lkt:pp) (lkt:callV (lkt:n9))))
   (bool:f))
!(test (lkt:declP (env:host) (bool:t) (bool:t) (lkt:one (lkt:n9) (lkt:pp) (e:bvar (nat:z)))) (bool:f))
!(test (lkt:declP (env:host) (bool:t) (bool:t) (lkt:one (lkt:n9) (lkt:pp) (e:lam (e:sort (lv:zero)) (e:sort (lv:zero)))))
   (bool:f))

; ---- a declaration's records, and why a refused one is refused

(= (lkt:why $env $fuel $d)
   (lkt:ev (decl:diagnose (bool:f) (pg:semEqZero) $env (eqns:nil) (ops:nil) $fuel $d)))

!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:ev (decl:infos (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe)))))
   (cis:cons (ci:defnInfo (nm:i (nm:nil)) (nat:s (nat:z))
               (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))
               (e:lam (e:sort (lv:param (nat:z))) (e:lam (e:bvar (nat:z)) (e:bvar (nat:z))))
               (safety:safe))
             (cis:nil)))
; the value's search refuses
!(test (let* (($t (lkt:idT)) ($v (e:lam (e:sort (lv:param (nat:z))) (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))))
         (lkt:why (env:host) (lkt:four) (d:defn (nm:o (nm:i (nm:nil))) (nat:s (nat:z)) $t $v (safety:safe))))
   (dg:valueNo))
; the type's search ends with the fuel, at fuel 0 and at fuel 1
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:why (env:host) (num:zero) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe))))
   (dg:typeOut))
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:why (env:host) (num:pos (pos:one)) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe))))
   (dg:typeOut))
; a type with no sort: a loose variable
!(test (lkt:why (env:host) (lkt:four) (d:axiom (nm:i (nm:i (nm:nil))) (nat:z) (e:bvar (nat:z)) (bool:f))) (dg:typeNo))
; both searches answer: a side condition, here the taken name
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)) ($e (lkt:withId)))
         (lkt:why $e (lkt:four) (d:defn (nm:i (nm:nil)) (nat:s (nat:z)) $t $v (safety:safe))))
   (dg:side))
; and a theorem whose statement is no proposition
!(test (let* (($t (lkt:idT)) ($v (lkt:idV)))
         (lkt:why (env:host) (lkt:four) (d:thm (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) $t $v)))
   (dg:side))

; a block of mutual definitions: its records, one for each member at the block's safety
!(test (lkt:ev (decl:infos (lkt:pair)))
   (cis:cons (ci:defnInfo (lkt:n10) (nat:z) (lkt:pp) (lkt:callV (lkt:n11)) (safety:unsafe))
     (cis:cons (ci:defnInfo (lkt:n11) (nat:z) (lkt:pp) (lkt:callV (lkt:n10)) (safety:unsafe)) (cis:nil))))
; why: a value of another type, a type with no sort, the end of the fuel, and side conditions (an
; empty block, the names repeated)
!(test (lkt:why (env:host) (lkt:four) (lkt:one (lkt:n9) (lkt:pp) (e:lam (e:sort (lv:zero)) (e:sort (lv:zero)))))
   (dg:valueNo))
!(test (lkt:why (env:host) (lkt:four) (lkt:one (lkt:n9) (e:bvar (nat:z)) (lkt:callV (lkt:n9)))) (dg:typeNo))
!(test (lkt:why (env:host) (num:zero) (lkt:loop (safety:partial))) (dg:typeOut))
!(test (lkt:why (env:host) (lkt:four) (d:mutual (nat:z) (safety:partial) (defs:nil))) (dg:side))
!(test (lkt:why (env:host) (lkt:four)
         (d:mutual (nat:z) (safety:partial)
           (defs:cons (def:mk (lkt:n9) (lkt:pp) (lkt:callV (lkt:n9)))
             (defs:cons (def:mk (lkt:n9) (lkt:pp) (lkt:callV (lkt:n9))) (defs:nil)))))
   (dg:side))
