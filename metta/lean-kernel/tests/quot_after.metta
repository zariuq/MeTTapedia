; LeanKernel.module's quotient once it is initialized: the host holds its four records, as the
; runner stores them after admitting it (quot.metta: before).
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment of quot.metta, and the quotient's records (Quot, Quot.mk, Quot.lift,
; Quot.ind)
(lk:const (nm:o (nm:i (nm:nil))) (ci:axiomInfo (nm:o (nm:i (nm:nil))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)))
(lk:const (nm:i (nm:i (nm:nil))) (ci:axiomInfo (nm:i (nm:i (nm:nil))) (nat:z) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (bool:f)))
(lk:const (nm:o (nm:o (nm:i (nm:nil)))) (ci:axiomInfo (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (bool:f)))
(lk:const (nm:i (nm:o (nm:i (nm:nil)))) (ci:inductInfo (nm:i (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero))))) (nat:s (nat:s (nat:z))) (nat:s (nat:z)) (nat:s (nat:z)) (names:cons (nm:i (nm:o (nm:i (nm:nil)))) (names:nil)) (names:cons (nm:o (nm:i (nm:i (nm:nil)))) (names:nil)) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:o (nm:i (nm:i (nm:nil)))) (ci:ctorInfo (nm:o (nm:i (nm:i (nm:nil)))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:bvar (nat:z)) (e:app (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:bvar (nat:z))))) (nm:i (nm:o (nm:i (nm:nil)))) (nat:z) (nat:s (nat:s (nat:z))) (nat:z) (bool:f)))
(lk:const (nm:i (nm:i (nm:i (nm:nil)))) (ci:axiomInfo (nm:i (nm:i (nm:i (nm:nil)))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:sort (lv:zero)))) (bool:f)))
(lk:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:pi (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:app (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:bvar (nat:s (nat:s (nat:z)))))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:bvar (nat:s (nat:z)))))))) (bool:f)))
(lk:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (ci:defnInfo (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (nat:z) (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (safety:safe)))
(lk:lean-name (kn:eq) (nm:i (nm:o (nm:i (nm:nil)))))
(lk:lean-name (kn:quot) (nm:o (nm:i (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:quotMk) (nm:i (nm:i (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:quotLift) (nm:o (nm:o (nm:i (nm:i (nm:nil))))))
(lk:lean-name (kn:quotInd) (nm:i (nm:o (nm:i (nm:i (nm:nil))))))
(lk:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (ci:quotInfo (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:sort (lv:param (nat:z))))) (qk:type)))
(lk:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (ci:quotInfo (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:pi (e:bvar (nat:s (nat:z))) (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z))))))) (qk:ctor)))
(lk:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (ci:quotInfo (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (nat:s (nat:s (nat:z))) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:pi (e:sort (lv:param (nat:s (nat:z)))) (e:pi (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:s (nat:z)))) (e:pi (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:pi (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z)))))) (e:pi (e:app (e:app (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:app (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:cons (lv:param (nat:s (nat:z))) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:app (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:s (nat:z)))))) (e:app (e:bvar (nat:s (nat:s (nat:s (nat:z))))) (e:bvar (nat:s (nat:z)))))))) (e:pi (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:s (nat:z))))))))))) (qk:lift)))
(lk:const (nm:i (nm:o (nm:i (nm:i (nm:nil))))) (ci:quotInfo (nm:i (nm:o (nm:i (nm:i (nm:nil))))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:pi (e:pi (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z))) (e:sort (lv:zero))) (e:pi (e:pi (e:bvar (nat:s (nat:s (nat:z)))) (e:app (e:bvar (nat:s (nat:z))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:bvar (nat:z))))) (e:pi (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:z)))))) (e:bvar (nat:s (nat:s (nat:z))))) (e:app (e:bvar (nat:s (nat:s (nat:z)))) (e:bvar (nat:z)))))))) (qk:ind)))

(= (lkt:eight) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))
(= (lkt:twelve) (num:pos (pos:bit0 (pos:bit0 (pos:bit1 (pos:one))))))
(= (lkt:sixteen) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))
(= (lkt:check) (lkt:ev (decl:check (bool:t) (pg:semEqZero) (pol:mk (bool:t) (bool:t) (opt:none)) (env:host) (eqns:nil) (ops:nil) (lkt:eight) (d:quot))))
(= (lkt:eqs) (lkt:ev (decl:eqns (d:quot))))
(= (lkt:synth $x $y) (lkt:ev (chk:run (kx (bool:t) (pg:semEqZero) (env:host) (lkt:eqs) (ops:nil) (nat:z) (safety:safe)) (lkt:sixteen) (task:synth (lds:nil) $x $y))))

; the quotient is initialized
!(test (lkt:ev (env:quotInit (env:host)))
   (bool:t))
; so it is refused a second time, on a side condition
!(test (lkt:check)
   (bool:f))
!(test (lkt:ev (decl:diagnose (bool:t) (pg:semEqZero) (env:host) (eqns:nil) (ops:nil) (lkt:eight) (d:quot)))
   (dg:side))
; its computation rule, with the host's records: Quot.lift f h (Quot.mk r a) ≡ f a : A
!(test (lkt:synth (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
