; LeanKernel.module's naturals and levels, rule group by rule group.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; naturals
!(test (lkt:ev (nat:lt (nat:s (nat:z)) (nat:s (nat:s (nat:z))))) (bool:t))
!(test (lkt:ev (nat:lt (nat:s (nat:z)) (nat:s (nat:z)))) (bool:f))
!(test (lkt:ev (nat:le (nat:s (nat:z)) (nat:s (nat:z)))) (bool:t))
!(test (lkt:ev (nat:le (nat:s (nat:s (nat:z))) (nat:s (nat:z)))) (bool:f))
!(test (lkt:ev (nat:max (nat:s (nat:z)) (nat:s (nat:s (nat:z))))) (nat:s (nat:s (nat:z))))
; binary naturals, Num and PosNum, the outermost constructor the least bit
; 7 + 1 = 8: the carry runs through every bit
!(test (lkt:ev (num:succ (num:pos (pos:bit1 (pos:bit1 (pos:one))))))
   (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))
!(test (lkt:ev (num:succ (num:zero)))
   (num:pos (pos:one)))
; 8 - 1 = 7, and 1 - 1 = 0
!(test (lkt:ev (pos:pred (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))
   (num:pos (pos:bit1 (pos:bit1 (pos:one)))))
!(test (lkt:ev (pos:pred (pos:one)))
   (num:zero))
!(test (lkt:ev (pos:pred (pos:bit0 (pos:bit1 (pos:one)))))
   (num:pos (pos:bit1 (pos:bit0 (pos:one)))))
; 13 + 11 = 24, with carries; 0 + 5 = 5 + 0 = 5
!(test (lkt:ev (num:add (num:pos (pos:bit1 (pos:bit0 (pos:bit1 (pos:one))))) (num:pos (pos:bit1 (pos:bit1 (pos:bit0 (pos:one)))))))
   (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit1 (pos:one)))))))
!(test (lkt:ev (num:add (num:zero) (num:pos (pos:bit1 (pos:bit0 (pos:one))))))
   (num:pos (pos:bit1 (pos:bit0 (pos:one)))))
!(test (lkt:ev (num:add (num:pos (pos:bit1 (pos:bit0 (pos:one)))) (num:zero)))
   (num:pos (pos:bit1 (pos:bit0 (pos:one)))))
; 15 * 15 = 225, the budget of fuel 16; a product with 0 is 0
!(test (lkt:ev (num:mul (num:pos (pos:bit1 (pos:bit1 (pos:bit1 (pos:one))))) (num:pos (pos:bit1 (pos:bit1 (pos:bit1 (pos:one)))))))
   (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit1 (pos:bit1 (pos:one))))))))))
!(test (lkt:ev (num:mul (num:zero) (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:one)))))))
   (num:zero))
!(test (lkt:ev (num:mul (num:pos (pos:bit1 (pos:bit0 (pos:bit0 (pos:one))))) (num:zero)))
   (num:zero))
; 2^32 * 2^32 = 2^64, in 65 bits
!(test (lkt:ev (num:mul (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))))))))))))))))))))))))))))))))
   (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
!(test (lkt:ev (num:succ (num:pos (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:bit1 (pos:one)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
   (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
; refused: 0 is no PosNum, so it has no predecessor here
!(test (lkt:ev (pos:pred (num:zero)))
   (lkt:results ()))
; 3 * 4 is 12, not 11
!(test (lkt:ev (num:mul (num:pos (pos:bit1 (pos:one))) (num:pos (pos:bit0 (pos:bit0 (pos:one))))))
   (num:pos (pos:bit0 (pos:bit0 (pos:bit1 (pos:one))))))
!(test (== (lkt:ev (num:mul (num:pos (pos:bit1 (pos:one))) (num:pos (pos:bit0 (pos:bit0 (pos:one)))))) (num:pos (pos:bit1 (pos:bit1 (pos:bit0 (pos:one))))))
   False)
!(test (lkt:ev (nat:pred (nat:z))) (nat:z))

; scope and instantiation of levels
!(test (lkt:ev (lv:wf (nat:s (nat:z)) (lv:max (lv:param (nat:z)) (lv:succ (lv:zero))))) (bool:t))
!(test (lkt:ev (lv:wf (nat:s (nat:z)) (lv:param (nat:s (nat:z))))) (bool:f))
!(test (lkt:ev (lv:inst (lvs:cons (lv:succ (lv:zero)) (lvs:nil)) (lv:imax (lv:param (nat:z)) (lv:param (nat:s (nat:z))))))
   (lv:imax (lv:succ (lv:zero)) (lv:zero)))
!(test (lkt:ev (lvs:len (lvs:cons (lv:zero) (lvs:cons (lv:zero) (lvs:nil))))) (nat:s (nat:s (nat:z))))

; structural equality
!(test (lkt:ev (lv:eq (lv:max (lv:param (nat:z)) (lv:zero)) (lv:max (lv:param (nat:z)) (lv:zero)))) (bool:t))
!(test (lkt:ev (lv:eq (lv:max (lv:param (nat:z)) (lv:zero)) (lv:param (nat:z)))) (bool:f))

; equivalence, by lean4lean's decision
!(test (lkt:ev (lv:equiv (lv:max (lv:param (nat:z)) (lv:param (nat:z))) (lv:param (nat:z)))) (bool:t))
!(test (lkt:ev (lv:equiv (lv:max (lv:param (nat:z)) (lv:zero)) (lv:param (nat:z)))) (bool:t))
!(test (lkt:ev (lv:equiv (lv:imax (lv:param (nat:z)) (lv:zero)) (lv:zero))) (bool:t))
!(test (lkt:ev (lv:equiv (lv:imax (lv:zero) (lv:param (nat:z))) (lv:param (nat:z)))) (bool:t))
!(test (lkt:ev (lv:equiv (lv:succ (lv:max (lv:param (nat:z)) (lv:param (nat:s (nat:z)))))
                                (lv:max (lv:succ (lv:param (nat:s (nat:z)))) (lv:succ (lv:param (nat:z))))))
   (bool:t))
!(test (lkt:ev (lv:equiv (lv:imax (lv:param (nat:z)) (lv:succ (lv:zero))) (lv:max (lv:param (nat:z)) (lv:succ (lv:zero)))))
   (bool:t))
!(test (lkt:ev (lv:equiv (lv:param (nat:z)) (lv:param (nat:s (nat:z))))) (bool:f))
!(test (lkt:ev (lv:equiv (lv:succ (lv:param (nat:z))) (lv:param (nat:z)))) (bool:f))
!(test (lkt:ev (lv:equiv (lv:imax (lv:param (nat:z)) (lv:param (nat:s (nat:z))))
                                (lv:max (lv:param (nat:z)) (lv:param (nat:s (nat:z))))))
   (bool:f))
!(test (lkt:ev (lvs:equivB (lvs:cons (lv:max (lv:zero) (lv:succ (lv:zero))) (lvs:nil)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))))
   (bool:t))
!(test (lkt:ev (lvs:equivB (lvs:cons (lv:zero) (lvs:nil)) (lvs:nil))) (bool:f))
