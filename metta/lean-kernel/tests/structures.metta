; LeanKernel.module's projections and structure eta, on hand-made structures.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment
; A : Type (2), a : A (3)
(lk:const (nm:o (nm:i (nm:nil))) (ci:axiomInfo (nm:o (nm:i (nm:nil))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)))
(lk:const (nm:i (nm:i (nm:nil))) (ci:axiomInfo (nm:i (nm:i (nm:nil))) (nat:z) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (bool:f)))
; structure Pt : Type where mk :: (x y : A) (4, 5), p : Pt (7)
(lk:const (nm:o (nm:o (nm:i (nm:nil)))) (ci:inductInfo (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:sort (lv:succ (lv:zero))) (nat:z) (nat:z) (nat:s (nat:z)) (names:cons (nm:o (nm:o (nm:i (nm:nil)))) (names:nil)) (names:cons (nm:i (nm:o (nm:i (nm:nil)))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:i (nm:o (nm:i (nm:nil)))) (ci:ctorInfo (nm:i (nm:o (nm:i (nm:nil)))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))) (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (nat:z) (nat:s (nat:s (nat:z))) (bool:f)))
(lk:const (nm:i (nm:i (nm:i (nm:nil)))) (ci:axiomInfo (nm:i (nm:i (nm:i (nm:nil)))) (nat:z) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)) (bool:f)))
; Q : Prop (8), q : Q (9); structure PQ : Prop where mk :: (x : A) (h : Q) (10, 11), pq : PQ (14)
(lk:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:zero)) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (bool:f)))
(lk:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (ci:inductInfo (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:zero)) (nat:z) (nat:z) (nat:s (nat:z)) (names:cons (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (names:nil)) (names:cons (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (ci:ctorInfo (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)))) (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (nat:z) (nat:s (nat:s (nat:z))) (bool:f)))
(lk:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (nat:z) (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)) (bool:f)))
; B : A → Prop (16); structure Ex : Prop where mk :: (w : A) (h : B w) (17, 18), ex : Ex (19)
(lk:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:sort (lv:zero))) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (ci:inductInfo (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (e:sort (lv:zero)) (nat:z) (nat:z) (nat:s (nat:z)) (names:cons (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (names:nil)) (names:cons (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (ci:ctorInfo (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:bvar (nat:z))) (e:const (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)))) (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (nat:z) (nat:s (nat:s (nat:z))) (bool:f)))
(lk:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (e:const (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (bool:f)))
; structure Box (α : Type) : Type where mk :: (val : α) (20, 21), bx : Box A (22)
(lk:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (ci:inductInfo (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:pi (e:sort (lv:succ (lv:zero))) (e:sort (lv:succ (lv:zero)))) (nat:s (nat:z)) (nat:z) (nat:s (nat:z)) (names:cons (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (names:nil)) (names:cons (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (ci:ctorInfo (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:pi (e:sort (lv:succ (lv:zero))) (e:pi (e:bvar (nat:z)) (e:app (e:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:bvar (nat:s (nat:z)))))) (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (nat:s (nat:z)) (nat:s (nat:z)) (bool:f)))
(lk:const (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:app (e:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (bool:f)))
; structure TB : Type 1 where mk :: (ty : Type) (23, 24)
(lk:const (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (ci:inductInfo (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:sort (lv:succ (lv:succ (lv:zero)))) (nat:z) (nat:z) (nat:s (nat:z)) (names:cons (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (names:nil)) (names:cons (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))) (ci:ctorInfo (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))) (nat:z) (e:pi (e:sort (lv:succ (lv:zero))) (e:const (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil))) (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (nat:z) (nat:s (nat:z)) (bool:f)))

(= (lkt:kx $ext) (kx $ext (pg:semEqZero) (env:host) (eqns:nil) (ops:nil) (nat:z) (safety:safe)))
; a projection is typed four premises deep (the structure, its type, the walk, the field)
(= (lkt:eight) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))
(= (lkt:synth $ext $a $b) (lkt:ev (chk:run (lkt:kx $ext) (lkt:eight) (task:synth (lds:nil) $a $b))))
(= (lkt:same $ext $a) (lkt:synth $ext $a $a))

; ---- a structure's records
; Pt is a structure
!(test (lkt:ev (chk:structRec (env:host) (nm:o (nm:o (nm:i (nm:nil))))))
   (opt:some (sr:mk (nat:z) (nat:z) (nat:z) (bool:f) (nm:i (nm:o (nm:i (nm:nil)))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))) (nat:s (nat:s (nat:z))))))
; an axiom is none
!(test (lkt:ev (chk:structRec (env:host) (nm:o (nm:i (nm:nil)))))
   (opt:none))
; a constructor is none
!(test (lkt:ev (chk:structRec (env:host) (nm:i (nm:o (nm:i (nm:nil))))))
   (opt:none))
; the spine of Pt.mk a a
!(test (lkt:ev (e:spine (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (es:nil)))
   (pr:mk (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (es:cons (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (es:cons (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (es:nil)))))
; #0 occurs under a binder as #1
!(test (lkt:ev (e:hasLoose (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:bvar (nat:s (nat:z))))) (nat:z)))
   (bool:t))
; #0 bound by the binder is not loose
!(test (lkt:ev (e:hasLoose (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:bvar (nat:z)))) (nat:z)))
   (bool:f))

; ---- typing a projection
; p.0 : A
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; p.1 : A, past the first field
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; bx.0 : A, at the parameter A
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:const (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; pq.1 : Q, a proof out of a proof
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:s (nat:z)) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))))
; refused: without the extensions
!(test (lkt:same (bool:f) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))))
   (res:no))
; refused: Pt has two fields
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:s (nat:z))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))))
   (res:no))
; refused: A is no structure
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:i (nm:nil))) (nat:z) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:no))
; refused: a is no Pt
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:no))
; refused: data out of a proof
!(test (lkt:same (bool:t) (e:proj (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))))
   (res:no))
; refused: h depends on the data w (the guard)
!(test (lkt:same (bool:t) (e:proj (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:s (nat:z)) (e:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil))))
   (res:no))

; ---- a projection of a constructor application
; (Pt.mk a a).0 ≡ a : A
!(test (lkt:synth (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; (Box.mk A a).0 ≡ a : A, past the parameter
!(test (lkt:synth (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; a : (TB.mk A).0, the type reducing by the projection
!(test (lkt:ev (chk:checkRes (lkt:kx (bool:t)) (lkt:eight) (lds:nil) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:proj (nm:i (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))))
   (res:ok (unit:mk)))
; refused: (Pt.mk a a).0 is not p
!(test (lkt:synth (bool:t) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))
   (res:no))
; refused: without the extensions
!(test (lkt:synth (bool:f) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))
   (res:no))

; ---- structure eta
; p ≡ Pt.mk p.0 p.1 : Pt
!(test (lkt:synth (bool:t) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))))
   (res:ok (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil))))
; and the other way round
!(test (lkt:synth (bool:t) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))
   (res:ok (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil))))
; bx ≡ Box.mk A bx.0 : Box A
!(test (lkt:synth (bool:t) (e:const (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:proj (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:const (nm:o (nm:i (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)))))
   (res:ok (e:app (e:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)))))
; refused: p is no Box
!(test (lkt:synth (bool:t) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:no))
; p against Pt.mk a a ends with the fuel: structure eta compares the expansion Pt.mk p.0 p.1
; with Pt.mk a a, where structure eta applies again, one level deeper each time
!(test (lkt:synth (bool:t) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:out))
; refused: without the extensions
!(test (lkt:synth (bool:f) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))) (e:proj (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))))
   (res:no))
