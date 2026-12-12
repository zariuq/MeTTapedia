; The runner's hook bound to the lowered Lean kernel module (generated/leankernel_program.metta,
; made by lower.sh from LeanKernel.module, theory Standalone, relation lk:rewrite, with
; LeanKernelHost.metta).
;
; A declaration line becomes Spec's Decl as KernelRead.readDecl reads it, and is checked with
; PreludeRun's settings: let extension on, projection policy semEqZero, a policy admitting
; unsafe and partial declarations with no axiom list, the host environment, the equations the
; admitted declarations installed (Decl.eqns, in order of admission), and no admitted arithmetic.
; An admitted declaration's records are Decl.infos; a refused one is diagnosed as PreludeRun
; diagnoses it. A query the module has no rule for is "norule": it is neither a refusal nor the
; end of the fuel. An answer the module should not give (several answers, a check without
; records or without a diagnosis) is a "defect" of the module, never a refusal.

!(import! &self "generated/leankernel_program.metta")
!(import! &self "host.metta")
!(import! &self "runner.metta")

(= (lk:ask $term)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $term))
     (if (== $rs ()) (lk:none)
         (if (== (size-atom $rs) 1)
             (let (gslt:result:lk:rewrite:10 $out) (car-atom $rs) (lk:some $out))
             (lk:many (size-atom $rs))))))

; A declaration line as Spec's Decl. A partial or unsafe definition is a block of one, refused
; when its all names more, as readDecl and readDefns read it.
(= (lk:decl $kind $f)
   (if (== $kind "inductive")
       (lk:block-decl
         (lk:read-block (lk:sort-of (lk:with-types (lk:records $kind $f) (env:host)) (eqns:host)) $f))
   (let $n (lk:name (json:get $f "name"))
     (let $u (lk:uvars $f)
       (if (== $kind "axiom") (d:axiom $n $u (lk:type-of $f) (lk:bool (json:get $f "isUnsafe")))
       (if (== $kind "thm") (d:thm $n $u (lk:type-of $f) (lk:value-of $f))
       (if (== $kind "opaque")
           (d:opaque $n $u (lk:type-of $f) (lk:value-of $f) (lk:bool (json:get $f "isUnsafe")))
       (if (== $kind "quot") (d:quot)
       (let $s (json:get $f "safety")
         (if (== $s "safe") (d:defn $n $u (lk:type-of $f) (lk:value-of $f) (safety:safe))
             (let (JsonArray $all) (json:get $f "all")
               (if (== (size-atom $all) 1)
                   (d:mutual $u (lk:safety $s) (defs:cons (def:mk $n (lk:type-of $f) (lk:value-of $f)) (defs:nil)))
                   (lk:unread-decl "a partial or unsafe definition whose block has several members")))))))))))))

; An inductive line as Spec's Decl.induct, from the block KernelRead.readBlock reads.
(= (lk:block-decl $read)
   (case $read
     (((lk:ok (lk:block $unsafe $ind)) (d:induct (lk:bool $unsafe) $ind))
      ((lk:err $message) (lk:unread-decl $message)))))

; A field's level, which the reader asks, by the module's own Check.sortOf as the block's check
; asks it: in the block's context (its universe parameters and safety, the equations so far, the
; environment with the block's type formers), at fuel 64. The reader's context is outermost
; first; Spec's is innermost first.
(= (lk:field-level (lk:level-source (lk:sort-of $env $eqns) $u $unsafe) $ctx $d)
   (case (lk:ask (chk:sortOf (kx (bool:t) (pg:semEqZero) $env $eqns (ops:nil) $u (lk:block-safety $unsafe))
                             (lk:num 64) (lk:lds $ctx (lds:nil)) $d))
     (((lk:some (res:ok $l)) (lk:ok $l))
      ($other (lk:err "a field's sort is not established")))))
(= (lk:block-safety $unsafe) (if (== $unsafe true) (safety:unsafe) (safety:safe)))
(= (lk:lds (es:nil) $acc) $acc)
(= (lk:lds (es:cons $t $ts) $acc) (lk:lds $ts (lds:cons (ld:c $t) $acc)))

; ENV extended by the type formers among a block's records.
(= (lk:with-types $records $env)
   (if (== $records ()) $env
       (let $r (car-atom $records)
         (lk:with-types (cdr-atom $records)
                        (if (== (car-atom $r) ci:inductInfo) (env:ext $r $env) $env)))))

(= (lk:settings-check $eqns $fuel $d)
   (decl:check (bool:t) (pg:semEqZero) (pol:mk (bool:t) (bool:t) (opt:none)) (env:host)
               $eqns (ops:nil) $fuel $d))
(= (lk:settings-diagnose $eqns $fuel $d)
   (decl:diagnose (bool:t) (pg:semEqZero) (env:host) $eqns (ops:nil) $fuel $d))

; The equations installed so far, PreludeRun's eqL, held by the host under their heads: one atom
; (lk:eqns-for HEAD EQNS) per head, EQNS in order of admission, which the checker reads through
; eqns.host (lkhost:eqns-for). Looking an equation up by the head of the term it rewrites gives
; the answer the whole list gives (Spec's eqStep_eqsFor). An equation whose left side has no head
; constant under its abstractions (an eta rule) never matches, and is not stored.
;
; After an admission: each equation of Decl.eqns D, computed by the module, is appended under its
; head (the module's eqn.head). Answers installed, or (lk:eqns-unknown) when the module has no
; rule for D's equations or for an equation's head.
(= (lk:install-eqns $d)
   (case (lk:ask (decl:eqns $d))
     (((lk:some $new) (lk:store-eqns $new))
      ($other (lk:eqns-unknown)))))
(= (lk:store-eqns (eqns:nil)) installed)
(= (lk:store-eqns (eqns:cons $df $rest))
   (case (lk:ask (eqn:head $df))
     (((lk:some (opt:none)) (lk:store-eqns $rest))
      ((lk:some (opt:some $c))
       (let $old (lkhost:eqns-for $c)
         (let $new (lk:eqns-snoc $old $df)
           (let $r (remove-atom &self (lk:eqns-for $c $old))
             (let $a (add-atom &self (lk:eqns-for $c $new))
               (lk:store-eqns $rest))))))
      ($other (lk:eqns-unknown)))))
(= (lk:eqns-snoc (eqns:nil) $d) (eqns:cons $d (eqns:nil)))
(= (lk:eqns-snoc (eqns:cons $x $xs) $d) (let $r (lk:eqns-snoc $xs $d) (eqns:cons $x $r)))

(= (lk:cis-tuple (cis:nil)) ())
(= (lk:cis-tuple (cis:cons $c $cs)) (let $rest (lk:cis-tuple $cs) (cons-atom $c $rest)))

(= (lk:diagnosis $dg)
   (case $dg
     (((dg:typeOut) (lk:verdict out))
      ((dg:valueOut) (lk:verdict out))
      ((dg:typeNo) (lk:verdict no "type"))
      ((dg:valueNo) (lk:verdict no "value"))
      ((dg:side) (lk:verdict no "side"))
      ((dg:block) (lk:verdict no "block"))
      ((dg:blockOut) (lk:verdict out))
      ($other (lk:verdict defect "an unknown diagnosis")))))

(= (lk:check $d $fuel)
   (case $d
     (((lk:unread-decl $message) (lk:verdict no (format-args "reader gap: {}" ($message))))
      ($read (lk:check-read $read $fuel)))))
(= (lk:check-read $d $fuel)
   (let $f (lk:num $fuel)
     (let $eqns (eqns:host)
       (case (lk:ask (lk:settings-check $eqns $f $d))
         (((lk:none) (lk:verdict norule))
          ((lk:many $k) (lk:verdict defect "several answers"))
          ((lk:some (bool:t))
           (case (lk:ask (decl:infos $d))
             (((lk:some $cis) (lk:verdict ok (lk:cis-tuple $cis)))
              ($other (lk:verdict defect "no records")))))
          ((lk:some (bool:f))
           (case (lk:ask (lk:settings-diagnose $eqns $f $d))
             (((lk:some $dg) (lk:diagnosis $dg))
              ($other (lk:verdict defect "undiagnosed"))))))))))
