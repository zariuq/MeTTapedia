; LeanKernel.module's inductive blocks: the computation rules a block generates, the eta rules of
; its structure-like type formers and the equations it installs, on six blocks of Init.Prelude as
; the reader reads them, against the recursor rules the export records; the sort of a type in a
; context, by the checker and by inference; and the check of a block, its records and its refusals.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the names of the recursors, from the export's name table: TYPE.rec, and one TYPE.rec_1

(lk:n 24 22 "rec")
(lk:n 32 30 "rec")
(lk:n 106 102 "rec")
(lk:n 357 353 "rec")
(lk:n 170 166 "rec")
(lk:n 16 4 "rec")
(lk:n 1866 1836 "rec_1")
(lk:fresh-base 100000)

; the blocks, as the reader reads them from the export
(= (blkt:decl Eq)
   (ind:decl (nat:s (nat:z)) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil))) (itys:cons (ity:mk (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero))))) (es:cons (e:bvar (nat:s (nat:z))) (es:nil)) (lv:zero) (ctors:cons (ctor:mk (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil))) (fields:nil) (es:cons (e:bvar (nat:z)) (es:nil))) (ctors:nil)) (cont:none)) (itys:nil))))
(= (blkt:decl HEq)
   (ind:decl (nat:s (nat:z)) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil))) (itys:cons (ity:mk (nm:o (nm:i (nm:i (nm:i (nm:i (nm:nil)))))) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:sort (lv:zero)))))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil))) (lv:zero) (ctors:cons (ctor:mk (nm:i (nm:i (nm:i (nm:i (nm:i (nm:nil)))))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil))) (fields:nil) (es:cons (e:bvar (nat:s (nat:z))) (es:cons (e:bvar (nat:z)) (es:nil)))) (ctors:nil)) (cont:none)) (itys:nil))))
(= (blkt:decl Nat)
   (ind:decl (nat:z) (es:nil) (itys:cons (ity:mk (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (e:sort (lv:succ (lv:zero))) (es:nil) (lv:succ (lv:zero)) (ctors:cons (ctor:mk (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (es:nil) (fields:nil) (es:nil)) (ctors:cons (ctor:mk (nm:o (nm:o (nm:o (nm:i (nm:o (nm:i (nm:i (nm:nil)))))))) (es:nil) (fields:cons (field:mk (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (lv:succ (lv:zero)) (fk:rec (es:nil) (nat:z) (es:nil))) (fields:nil)) (es:nil)) (ctors:nil))) (cont:none)) (itys:nil))))
(= (blkt:decl And)
   (ind:decl (nat:z) (es:cons (e:sort (lv:zero)) (es:cons (e:sort (lv:zero)) (es:nil))) (itys:cons (ity:mk (nm:i (nm:o (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (e:pi (e:sort (lv:zero)) (e:pi (e:sort (lv:zero)) (e:sort (lv:zero)))) (es:nil) (lv:zero) (ctors:cons (ctor:mk (nm:o (nm:i (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (es:cons (e:sort (lv:zero)) (es:cons (e:sort (lv:zero)) (es:nil))) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:zero) (fk:nonrec)) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:zero) (fk:nonrec)) (fields:nil))) (es:nil)) (ctors:nil)) (cont:none)) (itys:nil))))
(= (blkt:decl PProd)
   (ind:decl (nat:s (nat:s (nat:z))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:sort (lv:param (nat:s (nat:z)))) (es:nil))) (itys:cons (ity:mk (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:sort (lv:param (nat:s (nat:z)))) (e:sort (lv:max (lv:max (lv:succ (lv:zero)) (lv:param (nat:z))) (lv:param (nat:s (nat:z))))))) (es:nil) (lv:max (lv:max (lv:succ (lv:zero)) (lv:param (nat:z))) (lv:param (nat:s (nat:z)))) (ctors:cons (ctor:mk (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:sort (lv:param (nat:s (nat:z)))) (es:nil))) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:param (nat:z)) (fk:nonrec)) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:param (nat:s (nat:z))) (fk:nonrec)) (fields:nil))) (es:nil)) (ctors:nil)) (cont:none)) (itys:nil))))
(= (blkt:decl HXor)
   (ind:decl (nat:s (nat:s (nat:s (nat:z)))) (es:cons (e:sort (lv:succ (lv:param (nat:z)))) (es:cons (e:sort (lv:succ (lv:param (nat:s (nat:z))))) (es:cons (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:succ (lv:param (nat:s (nat:s (nat:z)))))) (lvs:nil))) (e:sort (lv:succ (lv:param (nat:s (nat:s (nat:z))))))) (es:nil)))) (itys:cons (ity:mk (nm:o (nm:o (nm:i (nm:nil)))) (e:pi (e:sort (lv:succ (lv:param (nat:z)))) (e:pi (e:sort (lv:succ (lv:param (nat:s (nat:z))))) (e:pi (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:succ (lv:param (nat:s (nat:s (nat:z)))))) (lvs:nil))) (e:sort (lv:succ (lv:param (nat:s (nat:s (nat:z))))))) (e:sort (lv:max (lv:max (lv:succ (lv:param (nat:z))) (lv:succ (lv:param (nat:s (nat:z))))) (lv:succ (lv:param (nat:s (nat:s (nat:z)))))))))) (es:nil) (lv:max (lv:max (lv:succ (lv:param (nat:z))) (lv:succ (lv:param (nat:s (nat:z))))) (lv:succ (lv:param (nat:s (nat:s (nat:z)))))) (ctors:cons (ctor:mk (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (es:cons (e:sort (lv:succ (lv:param (nat:z)))) (es:cons (e:sort (lv:succ (lv:param (nat:s (nat:z))))) (es:cons (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:succ (lv:param (nat:s (nat:s (nat:z)))))) (lvs:nil))) (e:sort (lv:succ (lv:param (nat:s (nat:s (nat:z))))))) (es:nil)))) (fields:cons (field:mk (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:s (nat:s (nat:z)))))) (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:s (nat:s (nat:z)))))) (lv:imax (lv:succ (lv:param (nat:z))) (lv:imax (lv:succ (lv:param (nat:s (nat:z)))) (lv:succ (lv:param (nat:s (nat:s (nat:z))))))) (fk:nonrec)) (fields:nil)) (es:nil)) (ctors:nil)) (cont:none)) (itys:nil))))

; the right-hand sides of the recursor rules the export records, in constructor order
(= (blkt:export Eq)
   ((e:lam (e:sort (lv:param (nat:s (nat:z)))) (e:lam (e:bvar (nat:z)) (e:lam (e:pi (e:bvar (nat:s (nat:z))) (e:pi (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:param (nat:z))))) (e:lam (e:app (e:app (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))) (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z))))) (e:bvar (nat:z))))))))
(= (blkt:export HEq)
   ((e:lam (e:sort (lv:param (nat:s (nat:z)))) (e:lam (e:bvar (nat:z)) (e:lam (e:pi (e:sort (lv:param (nat:s (nat:z)))) (e:pi (e:bvar (nat:z)) (e:pi (e:app (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:i (nm:i (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:param (nat:z)))))) (e:lam (e:app (e:app (e:app (e:bvar (nat:z)) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))) (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z))))) (e:bvar (nat:z))))))))
(= (blkt:export Nat)
   ((e:lam (e:pi (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:sort (lv:param (nat:z)))) (e:lam (e:app (e:bvar (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil))) (e:lam (e:pi (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:pi (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:z))) (e:app (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:bvar (nat:s (nat:z))))))) (e:bvar (nat:s (nat:z)))))) (e:lam (e:pi (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:sort (lv:param (nat:z)))) (e:lam (e:app (e:bvar (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil))) (e:lam (e:pi (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:pi (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:z))) (e:app (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:bvar (nat:s (nat:z))))))) (e:lam (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:nil)) (e:app (e:app (e:bvar (nat:s (nat:z))) (e:bvar (nat:z))) (e:app (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:o (nm:i (nm:i (nm:nil)))))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))))))))))
(= (blkt:export And)
   ((e:lam (e:sort (lv:zero)) (e:lam (e:sort (lv:zero)) (e:lam (e:pi (e:app (e:app (e:const (nm:i (nm:o (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (lvs:nil)) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:param (nat:z)))) (e:lam (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:app (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (lvs:nil)) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z)))))) (e:lam (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:lam (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:app (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z)))))))))))
(= (blkt:export PProd)
   ((e:lam (e:sort (lv:param (nat:s (nat:z)))) (e:lam (e:sort (lv:param (nat:s (nat:s (nat:z))))) (e:lam (e:pi (e:app (e:app (e:const (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:cons (lv:param (nat:s (nat:s (nat:z)))) (lvs:nil)))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:param (nat:z)))) (e:lam (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:app (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:cons (lv:param (nat:s (nat:s (nat:z)))) (lvs:nil)))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z)))))) (e:lam (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:lam (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:app (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z)))))))))))
(= (blkt:export HXor)
   ((e:lam (e:sort (lv:succ (lv:param (nat:s (nat:z))))) (e:lam (e:sort (lv:succ (lv:param (nat:s (nat:s (nat:z)))))) (e:lam (e:sort (lv:succ (lv:param (nat:s (nat:s (nat:s (nat:z))))))) (e:lam (e:pi (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:cons (lv:param (nat:s (nat:s (nat:z)))) (lvs:cons (lv:param (nat:s (nat:s (nat:s (nat:z))))) (lvs:nil))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:param (nat:z)))) (e:lam (e:pi (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:s (nat:s (nat:z))))))) (e:app (e:bvar (nat:s (nat:z))) (e:app (e:app (e:app (e:app (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:cons (lv:param (nat:s (nat:s (nat:z)))) (lvs:cons (lv:param (nat:s (nat:s (nat:s (nat:z))))) (lvs:nil))))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:z))))) (e:lam (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z)))))) (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z)))))))) (e:app (e:bvar (nat:s (nat:z))) (e:bvar (nat:z)))))))))))
; And with fields at level 1: a proposition with two fields that are not proofs
(= (blkt:decl AndTyped)
   (ind:decl (nat:z) (es:cons (e:sort (lv:zero)) (es:cons (e:sort (lv:zero)) (es:nil))) (itys:cons (ity:mk (nm:i (nm:o (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (e:pi (e:sort (lv:zero)) (e:pi (e:sort (lv:zero)) (e:sort (lv:zero)))) (es:nil) (lv:zero) (ctors:cons (ctor:mk (nm:o (nm:i (nm:o (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))))))) (es:cons (e:sort (lv:zero)) (es:cons (e:sort (lv:zero)) (es:nil))) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:succ (lv:zero)) (fk:nonrec)) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:succ (lv:zero)) (fk:nonrec)) (fields:nil))) (es:nil)) (ctors:nil)) (cont:none)) (itys:nil))))

(= (blkt:rhs (eqns:nil)) ())
(= (blkt:rhs (eqns:cons (eqn:mk $u $l $r $t $x) $qs)) (let $tl (blkt:rhs $qs) (cons-atom $r $tl)))
(= (blkt:flags (eqns:nil)) ())
(= (blkt:flags (eqns:cons (eqn:mk $u $l $r $t $x) $qs)) (let $tl (blkt:flags $qs) (cons-atom $x $tl)))
(= (blkt:iota $b) (blkt:rhs (lkt:ev (blk:iotaRules (blkt:decl $b)))))
(= (blkt:agrees $b) (== (blkt:iota $b) (blkt:export $b)))
(= (blkt:etaCount $b) (size-atom (blkt:rhs (lkt:ev (blk:etaRules (blkt:decl $b))))))
(= (blkt:installs $x $b) (blkt:flags (lkt:ev (decl:eqns (d:induct $x (blkt:decl $b))))))
; outParam (export name 1) dropped from a term, as the kernel drops it from a parameter's type
(= (blkt:strip $e)
   (case $e
     (((e:app (e:const (nm:i (nm:nil)) $ls) $x) (blkt:strip $x))
      ((e:app $f $a) (e:app (blkt:strip $f) (blkt:strip $a)))
      ((e:lam $a $b) (e:lam (blkt:strip $a) (blkt:strip $b)))
      ((e:pi $a $b) (e:pi (blkt:strip $a) (blkt:strip $b)))
      ($o $o))))
(= (blkt:stripAll $es) (if (== $es ()) () (let $h (blkt:strip (car-atom $es)) (let $t (blkt:stripAll (cdr-atom $es)) (cons-atom $h $t)))))
(= (blkt:agreesStripped $b) (== (blkt:stripAll (blkt:iota $b)) (blkt:export $b)))
; the head constants of a block's equations, by kind: (opt:some C) as some, (opt:none) as none
(= (blkt:headKind (opt:some $c)) some)
(= (blkt:headKind (opt:none)) none)
(= (blkt:heads (eqns:nil)) ())
(= (blkt:heads (eqns:cons $df $qs)) (let $h (blkt:headKind (lkt:ev (eqn:head $df))) (let $tl (blkt:heads $qs) (cons-atom $h $tl))))
(= (blkt:eqns $b) (lkt:ev (decl:eqns (d:induct (bool:f) (blkt:decl $b)))))

; each computation rule is the export's recursor rule of the same constructor
!(test (blkt:agrees Eq) True)
!(test (blkt:agrees HEq) True)
!(test (blkt:agrees Nat) True)
!(test (blkt:agrees And) True)
!(test (blkt:agrees PProd) True)
; HXor's third parameter is an outParam: the specification keeps the annotation in the rule's
; binder, the kernel drops it, and the two rules differ only there
!(test (blkt:agrees HXor) False)
!(test (blkt:agreesStripped HXor) True)
; the rules of another block are not these
!(test (== (blkt:iota And) (blkt:export PProd)) False)

; one eta rule for each structure-like type former: none for an indexed family or two constructors
!(test (blkt:etaCount And) 1)
!(test (blkt:etaCount PProd) 1)
; the host holds a computation rule under its recursor; PProd's η rule has no head constant
!(test (blkt:heads (blkt:eqns PProd)) (some none))
!(test (blkt:heads (blkt:eqns Nat)) (some some))
!(test (let (eqns:cons $z (eqns:cons $s (eqns:nil))) (blkt:eqns Nat) (== (lkt:ev (eqn:head $z)) (lkt:ev (eqn:head $s)))) True)
!(test (blkt:etaCount HXor) 1)
!(test (blkt:etaCount Eq) 0)
!(test (blkt:etaCount Nat) 0)

; And eliminates into every sort, its fields being proofs; with fields that are not proofs, only
; into Prop, and its recursor has no universe of its own
!(test (lkt:ev (blk:largeElim (blkt:decl And))) (bool:t))
!(test (lkt:ev (blk:largeElim (blkt:decl AndTyped))) (bool:f))
!(test (lkt:ev (blk:recUvars (blkt:decl And))) (nat:s (nat:z)))
!(test (lkt:ev (blk:recUvars (blkt:decl AndTyped))) (nat:z))

; a block installs its computation rules and its eta rules, marked unsafe as the block is
!(test (blkt:installs (bool:f) And) ((bool:f) (bool:f)))
!(test (blkt:installs (bool:t) And) ((bool:t) (bool:t)))
!(test (blkt:installs (bool:f) Nat) ((bool:f) (bool:f)))
!(test (blkt:installs (bool:f) Eq) ((bool:f)))

; the recursor names: TYPE.rec, TYPE.rec_1 when the table has it, and a fresh name when not
!(test (lkhost:rec-name (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z)) (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))
!(test (lkhost:rec-name (nm:o (nm:o (nm:i (nm:i (nm:o (nm:i (nm:o (nm:o (nm:i (nm:i (nm:i (nm:nil)))))))))))) (nat:s (nat:z))) (nm:o (nm:i (nm:o (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:i (nm:i (nm:nil)))))))))))))
!(test (lkhost:rec-name (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:s (nat:z))) (nm:i (nm:o (nm:i (nm:o (nm:i (nm:i (nm:o (nm:i (nm:i (nm:i (nm:i (nm:o (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))))))))))))))

; outParam.{u} (a : Sort u) : Sort u := a
(= (blkt:out)
   (env:ext (ci:defnInfo (nm:i (nm:nil)) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:sort (lv:param (nat:z)))) (e:lam (e:sort (lv:param (nat:z))) (e:bvar (nat:z))) (safety:safe)) (env:host)))
(= (blkt:kx) (kx (bool:t) (pg:semEqZero) (blkt:out) (eqns:nil) (ops:nil) (nat:z) (safety:safe)))
(= (blkt:sixteen) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))
; a : outParam Type
(= (blkt:outCtx) (lds:cons (ld:c (e:app (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:succ (lv:zero))) (lvs:nil))) (e:sort (lv:succ (lv:zero))))) (lds:nil)))
; A : Type, x : A
(= (blkt:varCtx) (lds:cons (ld:c (e:bvar (nat:z))) (lds:cons (ld:c (e:sort (lv:succ (lv:zero)))) (lds:nil))))

; the checker finds the sort of a type whose own type converts to a sort; inference does not
; convert, so it finds none for a type declared at outParam Type
!(test (lkt:ev (chk:sortOf (blkt:kx) (blkt:sixteen) (blkt:outCtx) (e:bvar (nat:z)))) (res:ok (lv:succ (lv:zero))))
!(test (lkt:ev (chk:inferSort (blkt:kx) (blkt:sixteen) (blkt:outCtx) (e:bvar (nat:z)))) (res:no))
; A is a type in Type; x is not a type
!(test (lkt:ev (chk:sortOf (blkt:kx) (blkt:sixteen) (blkt:varCtx) (e:bvar (nat:s (nat:z))))) (res:ok (lv:succ (lv:zero))))
!(test (lkt:ev (chk:sortOf (blkt:kx) (blkt:sixteen) (blkt:varCtx) (e:bvar (nat:z)))) (res:no))
!(test (lkt:ev (chk:inferSort (blkt:kx) (blkt:sixteen) (blkt:varCtx) (e:bvar (nat:z)))) (res:no))
; with no fuel neither answers: the end of the fuel, not a refusal
!(test (lkt:ev (chk:sortOf (blkt:kx) (num:zero) (blkt:outCtx) (e:bvar (nat:z)))) (res:out))
!(test (lkt:ev (chk:inferSort (blkt:kx) (num:zero) (blkt:outCtx) (e:bvar (nat:z)))) (res:out))

; PProd as though it were the auxiliary type former of a nested block
(= (blkt:decl PProdAux)
   (ind:decl (nat:s (nat:s (nat:z))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:sort (lv:param (nat:s (nat:z)))) (es:nil))) (itys:cons (ity:mk (nm:o (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:sort (lv:param (nat:s (nat:z)))) (e:sort (lv:max (lv:max (lv:succ (lv:zero)) (lv:param (nat:z))) (lv:param (nat:s (nat:z))))))) (es:nil) (lv:max (lv:max (lv:succ (lv:zero)) (lv:param (nat:z))) (lv:param (nat:s (nat:z)))) (ctors:cons (ctor:mk (nm:i (nm:i (nm:i (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil))))))))) (es:cons (e:sort (lv:param (nat:z))) (es:cons (e:sort (lv:param (nat:s (nat:z)))) (es:nil))) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:param (nat:z)) (fk:nonrec)) (fields:cons (field:mk (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:z))) (lv:param (nat:s (nat:z))) (fk:nonrec)) (fields:nil))) (es:nil)) (ctors:nil)) (cont:some (nm:nil) (lvs:nil) (es:nil))) (itys:nil))))

(= (blkt:f32) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))))
(= (blkt:pol $unsafeOk) (pol:mk $unsafeOk (bool:t) (opt:none)))
(= (blkt:chkAt $pol $env $x $b)
   (lkt:ev (decl:check (bool:t) (pg:semEqZero) $pol $env (eqns:nil) (ops:nil) (blkt:f32) (d:induct $x (blkt:decl $b)))))
(= (blkt:chk $env $b) (blkt:chkAt (blkt:pol (bool:t)) $env (bool:f) $b))
(= (blkt:diag $env $b)
   (lkt:ev (decl:diagnose (bool:t) (pg:semEqZero) $env (eqns:nil) (ops:nil) (blkt:f32) (d:induct (bool:f) (blkt:decl $b)))))
(= (blkt:infos $b) (lkt:ev (decl:infos (d:induct (bool:f) (blkt:decl $b)))))
(= (blkt:kind (ci:inductInfo $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $a10 $a11)) induct)
(= (blkt:kind (ci:ctorInfo $b1 $b2 $b3 $b4 $b5 $b6 $b7 $b8)) ctor)
(= (blkt:kind (ci:recInfo $c1 $c2 $c3 $c4 $c5 $c6 $c7 $c8 $c9 $c10 $c11)) rec)
(= (blkt:kinds (cis:nil)) ())
(= (blkt:kinds (cis:cons $c $cs)) (let $h (blkt:kind $c) (let $tl (blkt:kinds $cs) (cons-atom $h $tl))))
; the environment holding Eq's type former
(= (blkt:withEq) (let (cis:cons $c $r) (blkt:infos Eq) (env:ext $c (env:host))))

; each block is admitted in an environment without it
!(test (blkt:chk (env:host) Eq) (bool:t))
!(test (blkt:chk (env:host) HEq) (bool:t))
!(test (blkt:chk (env:host) Nat) (bool:t))
!(test (blkt:chk (env:host) And) (bool:t))
!(test (blkt:chk (env:host) PProd) (bool:t))
; HXor's third parameter is declared at outParam: admitted where outParam is defined, refused where
; it is not
!(test (blkt:chk (blkt:out) HXor) (bool:t))
!(test (blkt:chk (env:host) HXor) (bool:f))
; fields at a level their types do not lie in are refused by the block's claims
!(test (blkt:chk (env:host) AndTyped) (bool:f))
!(test (blkt:diag (env:host) AndTyped) (dg:block))
; a nested block has no claims and is refused
!(test (blkt:chk (env:host) PProdAux) (bool:f))
!(test (blkt:diag (env:host) PProdAux) (dg:block))
;
; the claims answer as a search does: the claims, a refusal, or the end of the fuel; every part is
; read, so a refusal is the answer wherever it arises, and the end of the fuel only where nothing
; refuses
(= (blkt:one) (num:pos (pos:one)))
(= (blkt:two) (num:pos (pos:bit0 (pos:one))))
(= (blkt:resKind (res:ok $x)) ok)
(= (blkt:resKind (res:no)) no)
(= (blkt:resKind (res:out)) out)
(= (blkt:claimsAt $f $env $b)
   (let $bk (blkt:decl $b)
     (let $ts (lkt:ev (blk:typeInfos $bk (bool:f)))
       (let $et (lkt:ev (env:extendAll $env $ts))
         (blkt:resKind
           (lkt:ev (blk:blockClaims (so:sortOf (bool:t) (pg:semEqZero) $env (eqns:nil) (safety:safe) $f)
                                    (so:sortOf (bool:t) (pg:semEqZero) $et (eqns:nil) (safety:safe) $f)
                                    $bk)))))))
(= (blkt:chkF $f $env $b)
   (lkt:ev (decl:check (bool:t) (pg:semEqZero) (blkt:pol (bool:t)) $env (eqns:nil) (ops:nil) $f (d:induct (bool:f) (blkt:decl $b)))))
(= (blkt:diagF $f $env $b)
   (lkt:ev (decl:diagnose (bool:t) (pg:semEqZero) $env (eqns:nil) (ops:nil) $f (d:induct (bool:f) (blkt:decl $b)))))
; inductive Big : Type | mk : Type -> Big, a field above the block's level
(= (blkt:decl Big)
   (ind:decl (nat:z) (es:nil) (itys:cons (ity:mk (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:nil)))))))))))) (e:sort (lv:succ (lv:zero))) (es:nil) (lv:succ (lv:zero)) (ctors:cons (ctor:mk (nm:o (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:i (nm:nil))))))))))))) (es:nil) (fields:cons (field:mk (e:sort (lv:succ (lv:zero))) (e:sort (lv:succ (lv:zero))) (lv:succ (lv:succ (lv:zero))) (fk:nonrec)) (fields:nil)) (es:nil)) (ctors:nil)) (cont:none)) (itys:nil))))
; Nat's sorts are not found at fuels 0 and 1, so its claims end with the fuel there, and the
; block's refusal is the end of the fuel, not a refusal; at fuel 2 its claims are defined, and the
; block is admitted with fuel to spare
!(test (blkt:claimsAt (num:zero) (env:host) Nat) out)
!(test (blkt:claimsAt (blkt:one) (env:host) Nat) out)
!(test (blkt:chkF (blkt:one) (env:host) Nat) (bool:f))
!(test (blkt:diagF (blkt:one) (env:host) Nat) (dg:blockOut))
!(test (blkt:claimsAt (blkt:two) (env:host) Nat) ok)
!(test (blkt:claimsAt (blkt:f32) (env:host) Nat) ok)
; a field above the block's level, and a nested block, refuse the claims at every fuel, at no fuel
; too: the refusal is the answer though the sorts' searches end there
!(test (blkt:claimsAt (num:zero) (env:host) Big) no)
!(test (blkt:diagF (num:zero) (env:host) Big) (dg:block))
!(test (blkt:claimsAt (blkt:f32) (env:host) Big) no)
!(test (blkt:chkF (blkt:f32) (env:host) Big) (bool:f))
!(test (blkt:diagF (blkt:f32) (env:host) Big) (dg:block))
!(test (blkt:claimsAt (num:zero) (env:host) PProdAux) no)
!(test (blkt:diagF (num:zero) (env:host) PProdAux) (dg:block))
; AndTyped's claims are defined, one of them refused: at no fuel they end with the fuel, nothing
; refusing them before they are checked
!(test (blkt:claimsAt (num:zero) (env:host) AndTyped) out)
!(test (blkt:claimsAt (blkt:f32) (env:host) AndTyped) ok)
; a block whose type former is taken is refused by a side condition, its claims holding
!(test (blkt:chk (blkt:withEq) Eq) (bool:f))
!(test (blkt:diag (blkt:withEq) Eq) (dg:side))
; an unsafe block, admitted only under a policy that allows unsafe declarations
!(test (blkt:chkAt (blkt:pol (bool:t)) (env:host) (bool:t) Eq) (bool:t))
!(test (blkt:chkAt (blkt:pol (bool:f)) (env:host) (bool:t) Eq) (bool:f))

; the records a block adds: its type formers, their constructors, their recursors
!(test (blkt:kinds (blkt:infos Eq)) (induct ctor rec))
!(test (blkt:kinds (blkt:infos Nat)) (induct ctor ctor rec))
