; HOL Light's kernel as rule data: the admissions of holRules.
;
; Classification: derived.  Every line below the header is printed by Lean
; from Mettapedia.Logic.TierZero.Adequacy.HOL.holRules (lean/RenderWorlds.lean,
; block "presentation hol"); tools/make_worlds.sh adds only the send.  Do not
; edit: render again.
;
; Judgments: (hol.ty T), (hol.tm M T), (hol.thm G P), (hol.inst-pair E),
; (hol.type-pair E).  Rules: the formation of types and terms over bool, fun
; and =, and the ten primitive inferences.

!(t0:send-admission (admit-judgment hol.ty 1))
!(t0:send-admission (admit-judgment hol.tm 2))
!(t0:send-admission (admit-judgment hol.thm 2))
!(t0:send-admission (admit-judgment hol.inst-pair 1))
!(t0:send-admission (admit-judgment hol.type-pair 1))
!(t0:send-admission (admit-rule hol:ty.var ($x0) (prem (given $x0) (prem (atom-kind $x0 string) no-prem)) (hol.ty (hol:tyvar $x0))))
!(t0:send-admission (admit-rule hol:ty.bool () no-prem (hol.ty (hol:tyapp "bool"))))
!(t0:send-admission (admit-rule hol:ty.fun ($x0 $x1) (prem (hol.ty $x0) (prem (hol.ty $x1) no-prem)) (hol.ty (hol:tyapp "fun" $x0 $x1))))
!(t0:send-admission (admit-rule hol:tm.var ($x0 $x1) (prem (given $x0) (prem (atom-kind $x0 string) (prem (hol.ty $x1) no-prem))) (hol.tm (hol:var $x0 $x1) $x1)))
!(t0:send-admission (admit-rule hol:tm.comb ($x0 $x1 $x2 $x3) (prem (hol.tm $x0 (hol:tyapp "fun" $x2 $x3)) (prem (hol.tm $x1 $x2) no-prem)) (hol.tm (hol:comb $x0 $x1) $x3)))
!(t0:send-admission (admit-rule hol:tm.abs ($x0 $x1 $x2 $x3 $x4) (prem (hol.tm (hol:var $x0 $x1) $x1) (prem (hol.tm $x2 $x3) (prem (is $x4 (abstract (hol:var $x0 $x1) $x2)) no-prem))) (hol.tm (bind $x1 $x4) (hol:tyapp "fun" $x1 $x3))))
!(t0:send-admission (admit-rule hol:const.= ($x0) (prem (hol.ty $x0) no-prem) (hol.tm (hol:const "=" (hol:tyapp "fun" $x0 (hol:tyapp "fun" $x0 (hol:tyapp "bool")))) (hol:tyapp "fun" $x0 (hol:tyapp "fun" $x0 (hol:tyapp "bool"))))))
!(t0:send-admission (admit-rule hol:REFL ($x0 $x1) (prem (hol.tm $x0 $x1) no-prem) (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x0) $x0))))
!(t0:send-admission (admit-rule hol:TRANS ($x0 $x1 $x2 $x3 $x4 $x5 $x6) (prem (hol.thm $x0 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x2) $x3)) (prem (hol.thm $x4 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x3) $x5)) (prem (given $x6) (prem (union-of $x6 $x0 $x4) no-prem)))) (hol.thm $x6 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x2) $x5))))
!(t0:send-admission (admit-rule hol:MK_COMB ($x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7 $x8) (prem (hol.thm $x0 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" $x1 $x2) (hol:tyapp "fun" (hol:tyapp "fun" $x1 $x2) (hol:tyapp "bool")))) $x3) $x4)) (prem (hol.thm $x5 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x6) $x7)) (prem (given $x8) (prem (union-of $x8 $x0 $x5) no-prem)))) (hol.thm $x8 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x2 (hol:tyapp "fun" $x2 (hol:tyapp "bool")))) (hol:comb $x3 $x6)) (hol:comb $x4 $x7)))))
!(t0:send-admission (admit-rule hol:ABS ($x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7) (prem (hol.thm $x0 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x1 (hol:tyapp "fun" $x1 (hol:tyapp "bool")))) $x2) $x3)) (prem (hol.tm (hol:var $x4 $x5) $x5) (prem (absent-from (hol:var $x4 $x5) $x0) (prem (is $x6 (abstract (hol:var $x4 $x5) $x2)) (prem (is $x7 (abstract (hol:var $x4 $x5) $x3)) no-prem))))) (hol.thm $x0 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" $x5 $x1) (hol:tyapp "fun" (hol:tyapp "fun" $x5 $x1) (hol:tyapp "bool")))) (bind $x5 $x6)) (bind $x5 $x7)))))
!(t0:send-admission (admit-rule hol:BETA ($x0 $x1 $x2 $x3 $x4) (prem (hol.tm (hol:comb (bind $x0 $x1) (hol:var $x2 $x0)) $x3) (prem (is $x4 (open $x1 (hol:var $x2 $x0))) no-prem)) (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" $x3 (hol:tyapp "fun" $x3 (hol:tyapp "bool")))) (hol:comb (bind $x0 $x1) (hol:var $x2 $x0))) $x4))))
!(t0:send-admission (admit-rule hol:ASSUME ($x0 $x1) (prem (hol.tm $x0 (hol:tyapp "bool")) (prem (given $x1) (prem (singleton-of $x1 $x0) no-prem))) (hol.thm $x1 $x0)))
!(t0:send-admission (admit-rule hol:EQ_MP ($x0 $x1 $x2 $x3 $x4) (prem (hol.thm $x0 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) $x1) $x2)) (prem (hol.thm $x3 $x1) (prem (given $x4) (prem (union-of $x4 $x0 $x3) no-prem)))) (hol.thm $x4 $x2)))
!(t0:send-admission (admit-rule hol:DEDUCT_ANTISYM_RULE ($x0 $x1 $x2 $x3 $x4 $x5 $x6) (prem (hol.thm $x0 $x1) (prem (hol.thm $x2 $x3) (prem (given $x4) (prem (remove-of $x4 $x3 $x0) (prem (given $x5) (prem (remove-of $x5 $x1 $x2) (prem (given $x6) (prem (union-of $x6 $x4 $x5) no-prem)))))))) (hol.thm $x6 (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) $x1) $x3))))
!(t0:send-admission (admit-rule hol:INST ($x0 $x1 $x2 $x3 $x4 $x5) (prem (hol.thm $x0 $x1) (prem (given $x2) (prem (each $x5 $x2 (hol.inst-pair $x5)) (prem (given $x3) (prem (image-of $x3 $x2 $x0) (prem (is $x4 (subst $x2 $x1)) no-prem)))))) (hol.thm $x3 $x4)))
!(t0:send-admission (admit-rule hol:inst-pair ($x0 $x1 $x2) (prem (hol.tm (hol:var $x0 $x1) $x1) (prem (hol.tm $x2 $x1) no-prem)) (hol.inst-pair ((hol:var $x0 $x1) $x2))))
!(t0:send-admission (admit-rule hol:INST_TYPE ($x0 $x1 $x2 $x3 $x4 $x5) (prem (hol.thm $x0 $x1) (prem (given $x2) (prem (each $x5 $x2 (hol.type-pair $x5)) (prem (given $x3) (prem (image-of $x3 $x2 $x0) (prem (is $x4 (subst $x2 $x1)) no-prem)))))) (hol.thm $x3 $x4)))
!(t0:send-admission (admit-rule hol:type-pair ($x0 $x1) (prem (hol.ty (hol:tyvar $x0)) (prem (hol.ty $x1) no-prem)) (hol.type-pair ((hol:tyvar $x0) $x1))))
