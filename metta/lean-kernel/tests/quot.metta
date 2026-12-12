; LeanKernel.module's quotient: its declaration, its records and its computation rule, also
; through the equations the host holds.
!(import! &self "../generated/leankernel_program.metta")
!(import! &self "../host.metta")

; the one result of a term, or (lkt:results RS) when it has none or several
(= (lkt:ev $t)
   (let $rs (collapse (gslt:mode:lk:rewrite:10 $t))
     (if (== (size-atom $rs) 1)
         (let (gslt:result:lk:rewrite:10 $o) (car-atom $rs) $o)
         (lkt:results $rs))))

; the host's environment: A : Type (2), a b : A (3, 4), Eq and Eq.refl as Lean declares them
; (5, 6), r : A → A → Prop (7), f : A → A (8), h : ∀ x y : A, r x y → f x = f y (9),
; qa : Quot r := Quot.mk r a (14); the names of Eq and of the quotient (10 to 13) the host knows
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

(= (lkt:eight) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:one))))))
; the environment after the quotient: its records over the host's
(= (lkt:extend (cis:nil) $e) $e)
(= (lkt:extend (cis:cons $ci $cs) $e) (lkt:extend $cs (env:ext $ci $e)))
(= (lkt:withQuot) (lkt:extend (lkt:ev (decl:infos (d:quot))) (env:host)))
(= (lkt:kx $env $eqs $u) (kx (bool:t) (pg:semEqZero) $env $eqs (ops:nil) $u (safety:safe)))
(= (lkt:check $env) (lkt:ev (decl:check (bool:t) (pg:semEqZero) (pol:mk (bool:t) (bool:t) (opt:none)) $env (eqns:nil) (ops:nil) (lkt:eight) (d:quot))))
; the canonical statements nest six products, so their sorts are found twelve premises deep
(= (lkt:twelve) (num:pos (pos:bit0 (pos:bit0 (pos:bit1 (pos:one))))))
; and the equation's sides, abstractions over that telescope, sixteen deep
(= (lkt:sixteen) (num:pos (pos:bit0 (pos:bit0 (pos:bit0 (pos:bit0 (pos:one)))))))
(= (lkt:sort $u $t) (lkt:ev (chk:sortRes (lkt:kx (lkt:withQuot) (eqns:nil) $u) (lkt:twelve) $t)))
; the computation rule closes fourteen premises deep: the redex at its arguments is typed
(= (lkt:synth $eqs $x $y) (lkt:ev (chk:run (lkt:kx (lkt:withQuot) $eqs (nat:z)) (lkt:sixteen) (task:synth (lds:nil) $x $y))))
(= (lkt:sorted $u $t) (let $s (lkt:sort $u $t) (lkt:ev (res:isOk $s))))
(= (lkt:eqs) (lkt:ev (decl:eqns (d:quot))))

; ---- the declaration
; the names, from the host
!(test (lkt:ev (quot:names))
   (opt:some (qn:mk (nm:i (nm:o (nm:i (nm:nil)))) (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (nm:i (nm:o (nm:i (nm:i (nm:nil))))))))
; Eq is installed
!(test (lkt:ev (quot:eqInstalled (env:host) (nm:i (nm:o (nm:i (nm:nil))))))
   (bool:t))
; A is no Eq
!(test (lkt:ev (quot:eqInstalled (env:host) (nm:o (nm:i (nm:nil)))))
   (bool:f))
; the quotient is admitted
!(test (lkt:check (env:host))
   (bool:t))
; the host's quotient is not initialized yet (quot_after.metta: once it is)
!(test (lkt:ev (env:quotInit (env:host)))
   (bool:f))
; refused: its names are taken
!(test (lkt:check (lkt:extend (lkt:ev (decl:infos (d:quot))) (env:host)))
   (bool:f))
; refused: Eq is an axiom here
!(test (lkt:check (env:ext (ci:axiomInfo (nm:i (nm:o (nm:i (nm:nil)))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f)) (env:host)))
   (bool:f))
; a refused quotient fails a side condition
!(test (lkt:ev (decl:diagnose (bool:t) (pg:semEqZero) (lkt:withQuot) (eqns:nil) (ops:nil) (lkt:eight) (d:quot)))
   (dg:side))
; the quotient is the quotient
!(test (lkt:ev (decl:isQuot (d:quot)))
   (bool:t))
; an axiom is not
!(test (lkt:ev (decl:isQuot (d:axiom (nm:o (nm:i (nm:nil))) (nat:z) (e:sort (lv:succ (lv:zero))) (bool:f))))
   (bool:f))

; ---- its records: Quot first, at its canonical type; each canonical statement has a sort
; Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u
!(test (let (cis:cons $q $rest) (lkt:ev (decl:infos (d:quot))) $q)
   (ci:quotInfo (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:sort (lv:param (nat:z))))) (qk:type)))
; the type of Quot
!(test (lkt:sort (nat:s (nat:z)) (e:pi (e:sort (lv:param (nat:z))) (e:pi (e:pi (e:bvar (nat:z)) (e:pi (e:bvar (nat:s (nat:z))) (e:sort (lv:zero)))) (e:sort (lv:param (nat:z))))))
   (res:ok (lv:imax (lv:succ (lv:param (nat:z))) (lv:imax (lv:imax (lv:param (nat:z)) (lv:imax (lv:param (nat:z)) (lv:succ (lv:zero)))) (lv:succ (lv:param (nat:z)))))))
; the type of Quot.mk has a sort
!(test (let $t (lkt:ev (quot:mkType (nm:o (nm:i (nm:o (nm:i (nm:nil))))))) (lkt:sorted (nat:s (nat:z)) $t))
   (bool:t))
; the type of Quot.lift has a sort
!(test (let $t (lkt:ev (quot:liftType (nm:i (nm:o (nm:i (nm:nil)))) (nm:o (nm:i (nm:o (nm:i (nm:nil))))))) (lkt:sorted (nat:s (nat:s (nat:z))) $t))
   (bool:t))
; the type of Quot.ind has a sort
!(test (let $t (lkt:ev (quot:indType (nm:o (nm:i (nm:o (nm:i (nm:nil))))) (nm:i (nm:i (nm:o (nm:i (nm:nil))))))) (lkt:sorted (nat:s (nat:z)) $t))
   (bool:t))
; the type of Eq.refl has a sort
!(test (let $t (lkt:ev (quot:eqReflType (nm:i (nm:o (nm:i (nm:nil)))))) (lkt:sorted (nat:s (nat:z)) $t))
   (bool:t))
; but not with one universe parameter
!(test (let $t (lkt:ev (quot:liftType (nm:i (nm:o (nm:i (nm:nil)))) (nm:o (nm:i (nm:o (nm:i (nm:nil))))))) (lkt:sorted (nat:s (nat:z)) $t))
   (bool:f))

; ---- its equation: well typed, matching the redex, setting the major premise
; the equation's type has a sort
!(test (let (eqns:cons (eqn:mk $u $l $r $t $x) (eqns:nil)) (lkt:eqs) (lkt:sorted $u $t))
   (bool:t))
; its left side has its type
!(test (let (eqns:cons (eqn:mk $u $l $r $t $x) (eqns:nil)) (lkt:eqs) (lkt:ev (chk:check (lkt:kx (lkt:withQuot) (eqns:nil) $u) (lkt:sixteen) (lds:nil) $l $l $t)))
   (bool:t))
; and so has its right side
!(test (let (eqns:cons (eqn:mk $u $l $r $t $x) (eqns:nil)) (lkt:eqs) (lkt:ev (chk:check (lkt:kx (lkt:withQuot) (eqns:nil) $u) (lkt:sixteen) (lds:nil) $r $r $t)))
   (bool:t))
; the redex matches at u v := 1 1 and α r β f h a := A r A f h a
!(test (let (eqns:cons $df (eqns:nil)) (lkt:eqs) (lkt:ev (eqn:match $df (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))))
   (opt:some (pr:mk (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (es:cons (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (es:cons (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil)) (es:cons (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (es:cons (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (es:cons (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (es:cons (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (es:nil))))))))))
; qa is no Quot.mk application
!(test (let (eqns:cons $df (eqns:nil)) (lkt:eqs) (lkt:ev (eqn:match $df (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))))))
   (opt:none))
; Quot.lift's major premise is a Quot.mk application
!(test (lkt:ev (chk:majorPat (lkt:eqs) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)))))
   (opt:some (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:s (nat:z)))))))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:z)))))
; f a has none
!(test (lkt:ev (chk:majorPat (lkt:eqs) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))
   (opt:none))

; ---- its computation rule
; Quot.lift f h (Quot.mk r a) ≡ f a : A
!(test (lkt:synth (lkt:eqs) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; qa unfolds to Quot.mk r a, the major premise, then the rule applies
!(test (lkt:synth (lkt:eqs) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; refused: f a is not f b
!(test (lkt:synth (lkt:eqs) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil))))
   (res:no))
; refused: without the equation
!(test (lkt:synth (eqns:nil) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:no))

; ---- the equations the host holds
; the quotient's equation is held under Quot.lift (12)
!(test (let (eqns:cons $df (eqns:nil)) (lkt:eqs) (lkt:ev (eqn:head $df)))
   (opt:some (nm:o (nm:o (nm:i (nm:i (nm:nil)))))))
; under Quot.lift (12) the quotient's equation; under 15 two equations, in the order of their
; admission, 15 a ≡ a then 15 b ≡ b; under 16 none
!(let $q (lkt:eqs) (add-atom &self (lk:eqns-for (nm:o (nm:o (nm:i (nm:i (nm:nil))))) $q)))
(lk:eqns-for (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (eqns:cons (eqn:mk (nat:z) (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (bool:f)) (eqns:cons (eqn:mk (nat:z) (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (bool:f)) (eqns:nil))))
; Quot.lift f h (Quot.mk r a) ≡ f a : A, through the host's equations
!(test (lkt:synth (eqns:host) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
   (res:ok (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))))
; refused: f a is not f b
!(test (lkt:synth (eqns:host) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))) (e:app (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil))))
   (res:no))
; Quot.lift's major premise, through the host's equations
!(test (lkt:ev (chk:majorPat (eqns:host) (e:app (e:app (e:app (e:app (e:app (e:app (e:const (nm:o (nm:o (nm:i (nm:i (nm:nil))))) (lvs:cons (lv:succ (lv:zero)) (lvs:cons (lv:succ (lv:zero)) (lvs:nil)))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:i (nm:i (nm:i (nm:nil)))) (lvs:nil))) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil))) (e:const (nm:o (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:i (nm:o (nm:o (nm:i (nm:nil))))) (lvs:nil))) (e:const (nm:o (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)))))
   (opt:some (e:app (e:app (e:app (e:const (nm:i (nm:i (nm:o (nm:i (nm:nil))))) (lvs:cons (lv:param (nat:z)) (lvs:nil))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:s (nat:z)))))))) (e:bvar (nat:s (nat:s (nat:s (nat:s (nat:z))))))) (e:bvar (nat:z)))))
; of the two equations under 15, the first admitted sets the pattern
!(test (lkt:ev (chk:majorPat (eqns:host) (e:app (e:const (nm:i (nm:i (nm:i (nm:i (nm:nil))))) (lvs:nil)) (e:const (nm:o (nm:o (nm:i (nm:nil)))) (lvs:nil)))))
   (opt:some (e:const (nm:i (nm:i (nm:nil))) (lvs:nil))))
; a term headed by 16, which has no equations: no step and no pattern
!(test (lkt:ev (chk:eqStep (lkt:kx (lkt:withQuot) (eqns:host) (nat:z)) (lkt:sixteen) (lds:nil) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))
   (res:no))
!(test (lkt:ev (chk:majorPat (eqns:host) (e:app (e:const (nm:o (nm:o (nm:o (nm:o (nm:i (nm:nil)))))) (lvs:nil)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))
   (opt:none))
; a term headed by a variable: no step and no pattern
!(test (lkt:ev (chk:eqStep (lkt:kx (lkt:withQuot) (eqns:host) (nat:z)) (lkt:sixteen) (lds:cons (ld:c (e:pi (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)) (e:const (nm:o (nm:i (nm:nil))) (lvs:nil)))) (lds:nil)) (e:app (e:bvar (nat:z)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))
   (res:no))
!(test (lkt:ev (chk:majorPat (eqns:host) (e:app (e:bvar (nat:z)) (e:const (nm:i (nm:i (nm:nil))) (lvs:nil)))))
   (opt:none))
