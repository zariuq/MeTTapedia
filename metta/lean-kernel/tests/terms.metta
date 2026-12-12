; LeanKernel.module's operations on terms and contexts, and the checker's let, eta and proof
; irrelevance rows, on hand-made terms.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment: P Q : Prop (6, 10), f : Prop → Prop (7), h₁ h₂ : P (8, 9)
(lk:const (nm:o (nm:i (nm:i (nm:nil)))) (ci:axiomInfo (nm:o (nm:i (nm:i (nm:nil)))) (nat:z) (e:sort (lv:zero)) (bool:f)))
(lk:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:sort (lv:zero)) (bool:f)))
(lk:const (nm:i (nm:i (nm:i (nm:nil))))
  (ci:axiomInfo (nm:i (nm:i (nm:i (nm:nil)))) (nat:z) (e:pi (e:sort (lv:zero)) (e:sort (lv:zero))) (bool:f)))
(lk:const (nm:o (nm:o (nm:o (nm:i (nm:nil)))))
  (ci:axiomInfo (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:i (nm:nil)))))
  (ci:axiomInfo (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)) (bool:f)))

(= (lkt:kx $ext) (kx $ext (pg:semEqZero) (env:host) (eqns:nil) (ops:nil) (nat:z) (safety:safe)))
(= (lkt:four) (num:pos (pos:bit0 (pos:bit0 (pos:one)))))
(= (lkt:synth $ext $a $b) (lkt:ev (chk:run (lkt:kx $ext) (lkt:four) (task:synth (lds:nil) $a $b))))

; ---- lifting, instantiation, closedness, equality

!(test (lkt:ev (e:liftN (nat:s (nat:z)) (nat:z) (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z))))))
   (e:lam (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:s (nat:z))))))
!(test (lkt:ev (e:liftN (nat:s (nat:z)) (nat:s (nat:z)) (e:app (e:bvar (nat:z)) (e:bvar (nat:s (nat:z))))))
   (e:app (e:bvar (nat:z)) (e:bvar (nat:s (nat:s (nat:z))))))
!(test (lkt:ev (e:inst (e:app (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))) (e:sort (lv:zero)) (nat:z)))
   (e:app (e:sort (lv:zero)) (e:bvar (nat:z))))
!(test (lkt:ev (e:inst (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))) (e:bvar (nat:z)) (nat:z)))
   (e:lam (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))
!(test (lkt:ev (e:inst (e:let (e:bvar (nat:z)) (e:bvar (nat:s (nat:z))) (e:bvar (nat:s (nat:s (nat:z))))) (e:sort (lv:zero)) (nat:z)))
   (e:let (e:sort (lv:zero)) (e:bvar (nat:z)) (e:bvar (nat:s (nat:z)))))
!(test (lkt:ev (e:instL (lvs:cons (lv:succ (lv:zero)) (lvs:nil))
                        (e:pi (e:sort (lv:param (nat:z))) (e:const (nm:i (nm:nil)) (lvs:cons (lv:param (nat:z)) (lvs:nil))))))
   (e:pi (e:sort (lv:succ (lv:zero))) (e:const (nm:i (nm:nil)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))))
!(test (lkt:ev (e:levelWF (nat:z) (e:lam (e:sort (lv:param (nat:z))) (e:bvar (nat:z))))) (bool:f))
!(test (lkt:ev (e:levelWF (nat:s (nat:z)) (e:lam (e:sort (lv:param (nat:z))) (e:bvar (nat:z))))) (bool:t))
!(test (lkt:ev (e:closedN (e:lam (e:sort (lv:zero)) (e:bvar (nat:z))) (nat:z))) (bool:t))
!(test (lkt:ev (e:closedN (e:lam (e:sort (lv:zero)) (e:bvar (nat:s (nat:z)))) (nat:z))) (bool:f))
!(test (lkt:ev (e:eqB (e:const (nm:i (nm:nil)) (lvs:cons (lv:zero) (lvs:nil))) (e:const (nm:i (nm:nil)) (lvs:cons (lv:zero) (lvs:nil)))))
   (bool:t))
!(test (lkt:ev (e:eqB (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)))) (bool:f))
!(test (lkt:ev (e:eqB (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))) (bool:t))
!(test (lkt:ev (e:eqB (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit0 (pos:bit1 (pos:one))))))) (bool:f))
!(test (lkt:ev (e:eqB (e:str "a") (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit1 (pos:one))))))))))) (bool:f))
!(test (lkt:ev (e:head (e:app (e:app (e:const (nm:i (nm:nil)) (lvs:nil)) (e:bvar (nat:z))) (e:sort (lv:zero)))))
   (e:const (nm:i (nm:nil)) (lvs:nil)))
!(test (lkt:ev (e:headsDiffer (e:app (e:const (nm:i (nm:nil)) (lvs:nil)) (e:bvar (nat:z))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
   (bool:t))
!(test (lkt:ev (e:headsDiffer (e:app (e:const (nm:i (nm:nil)) (lvs:nil)) (e:bvar (nat:z))) (e:const (nm:i (nm:nil)) (lvs:nil))))
   (bool:f))
!(test (lkt:ev (e:headsDiffer (e:const (nm:i (nm:nil)) (lvs:nil)) (e:lam (e:sort (lv:zero)) (e:bvar (nat:z))))) (bool:t))
!(test (lkt:ev (e:headsDiffer (e:sort (lv:zero)) (e:bvar (nat:z)))) (bool:f))

; ---- contexts: x₀ : Prop, x₁ : x₀ (innermost first), and a let variable

!(test (lkt:ev (ctx:localTy (lds:cons (ld:c (e:bvar (nat:z))) (lds:cons (ld:c (e:sort (lv:zero))) (lds:nil))) (nat:z)))
   (opt:some (e:bvar (nat:s (nat:z)))))
!(test (lkt:ev (ctx:localTy (lds:cons (ld:c (e:bvar (nat:z))) (lds:cons (ld:c (e:sort (lv:zero))) (lds:nil))) (nat:s (nat:z))))
   (opt:some (e:sort (lv:zero))))
!(test (lkt:ev (ctx:localTy (lds:cons (ld:c (e:bvar (nat:z))) (lds:cons (ld:c (e:sort (lv:zero))) (lds:nil))) (nat:s (nat:s (nat:z)))))
   (opt:none))
!(test (lkt:ev (ctx:localVal (lds:cons (ld:c (e:bvar (nat:z))) (lds:cons (ld:l (e:sort (lv:succ (lv:zero))) (e:bvar (nat:z))) (lds:nil))) (nat:s (nat:z))))
   (opt:some (pr:mk (e:bvar (nat:s (nat:s (nat:z)))) (e:sort (lv:succ (lv:zero))))))
!(test (lkt:ev (ctx:localVal (lds:cons (ld:c (e:bvar (nat:z))) (lds:nil)) (nat:z))) (opt:none))

; ---- let, with the extensions on

; (let x : Sort 1 := Sort 0; x) : Sort 1
!(test (let $e (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:bvar (nat:z))) (lkt:synth (bool:t) $e $e))
   (res:ok (e:sort (lv:succ (lv:zero)))))
; (let x : Sort 1 := Sort 0; x) ≡ Sort 0, by the let step
!(test (lkt:synth (bool:t) (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:bvar (nat:z))) (e:sort (lv:zero)))
   (res:ok (e:sort (lv:succ (lv:zero)))))
; the bodies compared under the let: x ≡ Sort 0 by the let variable's value
!(test (lkt:synth (bool:t) (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:bvar (nat:z)))
                           (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:sort (lv:zero))))
   (res:ok (e:sort (lv:succ (lv:zero)))))
; without the extensions, let is refused
!(test (let $e (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:bvar (nat:z))) (lkt:synth (bool:f) $e $e))
   (res:no))
!(test (lkt:synth (bool:f) (e:let (e:sort (lv:succ (lv:zero))) (e:sort (lv:zero)) (e:bvar (nat:z))) (e:sort (lv:zero)))
   (res:no))
; the value's type must convert to the declared one
!(test (let $e (e:let (e:sort (lv:zero)) (e:sort (lv:zero)) (e:bvar (nat:z))) (lkt:synth (bool:t) $e $e))
   (res:no))

; ---- function eta and proof irrelevance

; (fun x : Prop => f x) ≡ f : Prop → Prop
!(test (lkt:synth (bool:f) (e:lam (e:sort (lv:zero)) (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:bvar (nat:z))))
                           (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))
   (res:ok (e:pi (e:sort (lv:zero)) (e:sort (lv:zero)))))
!(test (lkt:synth (bool:f) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))
                           (e:lam (e:sort (lv:zero)) (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:bvar (nat:z)))))
   (res:ok (e:pi (e:sort (lv:zero)) (e:sort (lv:zero)))))
; (fun x : Prop => x) and f differ
!(test (lkt:synth (bool:f) (e:lam (e:sort (lv:zero)) (e:bvar (nat:z))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)))
   (res:no))
; h₁ ≡ h₂ : P, two proofs of a proposition
!(test (lkt:synth (bool:f) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)))
   (res:ok (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil))))
; P and Q are propositions, not proofs: they differ
!(test (lkt:synth (bool:f) (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)))
   (res:no))
