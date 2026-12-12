; LeanKernel.module's literals: their typing, comparison and constructor forms, the numerals in
; an operation's argument, and arithmetic, on a hand-made Prelude.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment
; Nat (1) with Nat.zero (2) and Nat.succ (3); Bool (4) with Bool.true (5) and Bool.false (6)
(lk:const (nm:i (nm:nil)) (ci:inductInfo (nm:i (nm:nil)) (nat:z) (e:sort (lv:succ (lv:zero))) (nat:z) (nat:z) (nat:z) (names:cons (nm:i (nm:nil)) (names:nil)) (names:cons (nm:o (nm:i (nm:nil))) (names:cons (nm:i (nm:i (nm:nil))) (names:nil))) (bool:t) (bool:f) (bool:f)))
(lk:const (nm:o (nm:i (nm:nil))) (ci:ctorInfo (nm:o (nm:i (nm:nil))) (nat:z) (e:const (nm:i (nm:nil)) (lvs:nil)) (nm:i (nm:nil)) (nat:z) (nat:z) (nat:z) (bool:f)))
(lk:const (nm:i (nm:i (nm:nil))) (ci:ctorInfo (nm:i (nm:i (nm:nil))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil))) (nm:i (nm:nil)) (nat:s (nat:z)) (nat:z) (nat:s (nat:z)) (bool:f)))
(lk:const (nm:o (nm:o (nm:i (nm:nil)))) (ci:inductInfo (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (e:sort (lv:succ (lv:zero))) (nat:z) (nat:z) (nat:z) (names:cons (nm:o (nm:o (nm:i (nm:nil)))) (names:nil)) (names:cons (nm:i (nm:o (nm:i (nm:nil)))) (names:cons (nm:o (nm:i (nm:i (nm:nil)))) (names:nil))) (bool:f) (bool:f) (bool:f)))
(lk:const (nm:i (nm:o (nm:i (nm:nil)))) (ci:ctorInfo (nm:i (nm:o (nm:i (nm:nil)))) (nat:z) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)) (nm:o (nm:o (nm:i (nm:nil)))) (nat:z) (nat:z) (nat:z) (bool:f)))
(lk:const (nm:o (nm:i (nm:i (nm:nil)))) (ci:ctorInfo (nm:o (nm:i (nm:i (nm:nil)))) (nat:z) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)) (nm:o (nm:o (nm:i (nm:nil)))) (nat:s (nat:z)) (nat:z) (nat:z) (bool:f)))
; the operations, as axioms at their types: Nat.add (7), Nat.beq (8), Nat.ble (9), Nat.sub (10),
; Nat.mul (11), Nat.pow (12), Nat.shiftLeft (13)
(lk:const (nm:i (nm:i (nm:i (nm:nil)))) (ci:axiomInfo (nm:i (nm:i (nm:i (nm:nil)))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))) (bool:f)))
(lk:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))) (bool:f)))
(lk:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))) (bool:f)))
(lk:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))) (bool:f)))
(lk:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))) (bool:f)))
(lk:const (nm:i (nm:o (nm:i (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:o (nm:i (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))) (bool:f)))
; Char (14), Char.ofNat (15), List.{u} (16), List.nil.{u} (17), List.cons.{u} (18), String (19),
; String.ofList (20), as axioms
(lk:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (ci:axiomInfo (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)))
(lk:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (ci:axiomInfo (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (nat:z) (e:pi (e:const (nm:i (nm:nil)) (lvs:nil)) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))) (bool:f)))
(lk:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:s (nat:z)) (e:pi (e:sort (lv:succ (lv:param (nat:z)))) (e:sort (lv:succ (lv:param (nat:z))))) (bool:f)))
(lk:const (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (nat:s (nat:z)) (e:pi (e:sort (lv:succ (lv:param (nat:z)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:z)))) (bool:f)))
(lk:const (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (nat:s (nat:z)) (e:pi (e:sort (lv:succ (lv:param (nat:z)))) (e:pi (e:bvar (nat:z)) (e:pi (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:z)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:z)))))))) (bool:f)))
(lk:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)))
(lk:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (ci:axiomInfo (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (nat:z) (e:pi (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:zero) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil))) (bool:f)))
; the names the logic refers to
(lk:lean-name (kn:nat) (nm:i (nm:nil)))
(lk:lean-name (kn:natZero) (nm:o (nm:i (nm:nil))))
(lk:lean-name (kn:natSucc) (nm:i (nm:i (nm:nil))))
(lk:lean-name (kn:bool) (nm:o (nm:o (nm:i (nm:nil)))))
(lk:lean-name (kn:boolTrue) (nm:i (nm:o (nm:i (nm:nil)))))
(lk:lean-name (kn:boolFalse) (nm:o (nm:i (nm:i (nm:nil)))))
(lk:lean-name (kn:natAdd) (nm:i (nm:i (nm:i (nm:nil)))))
(lk:lean-name (kn:natBeq) (nm:o (nm:o (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:natBle) (nm:i (nm:o (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:natSub) (nm:o (nm:i (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:natMul) (nm:i (nm:i (nm:o (nm:i (nm:nil))))))
(lk:lean-name (kn:natPow) (nm:o (nm:o (nm:i (nm:i (nm:nil))))))
(lk:lean-name (kn:natShiftLeft) (nm:i (nm:o (nm:i (nm:i (nm:nil))))))
(lk:lean-name (kn:char) (nm:o (nm:i (nm:i (nm:i (nm:nil))))))
(lk:lean-name (kn:charOfNat) (nm:i (nm:i (nm:i (nm:i (nm:nil))))))
(lk:lean-name (kn:list) (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))))
(lk:lean-name (kn:listNil) (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))))
(lk:lean-name (kn:listCons) (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))))
(lk:lean-name (kn:string) (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))))
(lk:lean-name (kn:stringOfList) (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))))

(= (lkt:sixteen) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))
(= (lkt:all) (ops:cons (op:add) (ops:cons (op:sub) (ops:cons (op:mul) (ops:cons (op:pow) (ops:cons (op:shiftLeft) (ops:cons (op:beq) (ops:cons (op:ble) (ops:nil)))))))))
(= (lkt:kx $ext $env $ops) (kx $ext (pg:semEqZero) $env (eqns:nil) $ops (nat:z) (safety:safe)))
(= (lkt:synth $ext $env $a $b)
   (lkt:ev (chk:run (lkt:kx $ext $env (ops:nil)) (lkt:sixteen) (task:synth (lds:nil) $a $b))))
(= (lkt:step $ops $d $nu $e)
   (lkt:ev (chk:stepJ (lkt:kx (bool:t) (env:host) $ops) (lkt:sixteen) (lds:nil) $d $nu $e)))
; Nat shadowed by an axiom of the same name
(= (lkt:notNat) (env:ext (ci:axiomInfo (nm:i (nm:nil)) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)) (env:host)))

; a natural literal has type Nat, 0 and 5 alike
!(test (lkt:synth (bool:t) (env:host) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (res:ok (e:const (nm:i (nm:nil)) (lvs:nil))))
!(test (lkt:synth (bool:t) (env:host) (e:nat (num:zero)) (e:nat (num:zero)))
   (res:ok (e:const (nm:i (nm:nil)) (lvs:nil))))
; without the extensions a literal has no type
!(test (lkt:synth (bool:f) (env:host) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (res:no))
; nor when Nat is not the Prelude's
!(test (lkt:synth (bool:t) (lkt:notNat) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (res:no))
; 5 is Nat.succ 4, and 5 is not 6
!(test (lkt:synth (bool:t) (env:host) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:one)))))))
   (res:ok (e:const (nm:i (nm:nil)) (lvs:nil))))
!(test (lkt:synth (bool:t) (env:host) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit0 (pos:bit1 (pos:one))))))
   (res:no))
; a literal's constructor form: 0 is Nat.zero, 5 is Nat.succ 4; only with delta
!(test (lkt:step (ops:nil) (bool:t) (bool:f) (e:nat (num:zero)))
   (res:ok (pr:mk (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (ops:nil) (bool:t) (bool:f) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (res:ok (pr:mk (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:one)))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (ops:nil) (bool:f) (bool:f) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (res:no))
; in an operation's argument Nat.zero reads as 0 and Nat.succ 4 as 5
!(test (lkt:step (ops:nil) (bool:f) (bool:t) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)))
   (res:ok (pr:mk (e:nat (num:zero)) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (ops:nil) (bool:f) (bool:t) (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:one)))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
; Nat.succ (Nat.succ 3) steps its argument to 4
!(test (lkt:step (ops:nil) (bool:f) (bool:t) (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:one)))))))
   (res:ok (pr:mk (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:one)))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
; outside an argument Nat.zero is a constant without a step
!(test (lkt:step (ops:nil) (bool:f) (bool:f) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)))
   (res:no))
; arithmetic on literals by the operations admitted: 2 + 3, 3 - 5, 6 * 7, 2 ^ 10, 3 <<< 4
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:one))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:one)))))))
   (res:ok (pr:mk (e:nat (num:zero)) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit1 (pos:one)))))) (e:nat (num:pos (pos:bit1 (pos:bit1 (pos:one)))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit0 (pos:bit1 (pos:bit0 (pos:bit1 (pos:bit0 (pos:one)))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit0 (pos:bit1 (pos:bit0 (pos:one))))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:o (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:one))))) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:one)))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit1 (pos:one)))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
; 2 ^ 64 and 2^32 * 2^32, in binary
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))))) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (e:nat (num:pos (pos:one)))))
   (res:ok (pr:mk (e:nat (num:pos (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:one)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
; comparisons give Bool.false and Bool.true
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:one))))))
   (res:ok (pr:mk (e:const (nm:o (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:one))))))
   (res:ok (pr:mk (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))))
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:bit1 (pos:one)))))) (e:nat (num:pos (pos:bit1 (pos:bit1 (pos:one)))))))
   (res:ok (pr:mk (e:const (nm:i (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))))
; with no operation admitted, Nat.add 2 3 takes no step
!(test (lkt:step (ops:nil) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:one))))))
   (res:no))
; an operation's argument that is not a literal takes its step
!(test (lkt:step (lkt:all) (bool:f) (bool:f) (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:app (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one)))))))
   (res:ok (pr:mk (e:app (e:app (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (e:nat (num:pos (pos:bit0 (pos:one))))) (e:nat (num:pos (pos:bit1 (pos:one))))) (e:const (nm:i (nm:nil)) (lvs:nil)))))
; a string literal has type String, and is String.ofList of its characters
!(test (lkt:synth (bool:t) (env:host) (e:str "ab") (e:str "ab"))
   (res:ok (e:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil))))
!(test (lkt:step (ops:nil) (bool:t) (bool:f) (e:str "aé"))
   (res:ok (pr:mk (e:app (e:const (nm:o (nm:o (nm:i (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:zero) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit1 (pos:one))))))))))) (e:app (e:app (e:app (e:const (nm:o (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:zero) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:nat (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:bit1 (pos:bit0 (pos:bit1 (pos:bit1 (pos:one)))))))))))) (e:app (e:const (nm:i (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:cons (lv:zero) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)))))) (e:const (nm:i (nm:i (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)))))
; without the extensions a string literal has no type
!(test (lkt:synth (bool:f) (env:host) (e:str "ab") (e:str "ab"))
   (res:no))
; "" is not "a"; "a" and "b" differ only at 97 and 98, which the search compares by their
; constructor forms, one successor a level, so at fuel 16 its search ends with the fuel
!(test (lkt:synth (bool:t) (env:host) (e:str "") (e:str "a"))
   (res:no))
!(test (lkt:synth (bool:t) (env:host) (e:str "a") (e:str "b"))
   (res:out))
