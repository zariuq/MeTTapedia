; Negative controls on the kernel itself, each with the control that passes.
;
; Classification: calibration fixture.
;
; Run after operations.metta, kernel.metta and the rules of the logic.  Each
; control prints (control NAME expected E got G), and a refusal also prints
; (detail NAME OUTCOME) with the premise that failed as the kernel reports
; it; tools/run_controls.sh compares E with G.

!(t0:run)

; ---- 1. A rule applied to a premise that is not in the theorem space
;         (layer 1 alone: a space of theorems, and t0:apply).

!(bind! &nc:theorems (new-space))
(= (nc:fired $answer) (if (== $answer ()) no-firing fired))

!(println! (control apply-no-premises expected fired
     got (nc:fired (t0:apply &nc:theorems hol:ty.bool no-kid b))))
!(println! (control apply-premise-present expected fired
     got (nc:fired (t0:apply &nc:theorems hol:ty.fun (kid b (kid b no-kid)) bb))))
!(println! (control apply-premise-absent expected no-firing
     got (nc:fired (t0:apply &nc:theorems hol:ty.fun (kid b (kid c no-kid)) bc))))
!(println! (control apply-premise-absent-why expected (premise 2)
     got (case (t0:failing-premise &nc:theorems hol:ty.fun (b c))
           (((premise $i $conjunct) (premise $i)) ($other $other)))))
!(println! (detail apply-premise-absent-why (t0:failing-premise &nc:theorems hol:ty.fun (b c))))
!(println! (control apply-premise-absent-made-nothing expected ()
     got (collapse (match &nc:theorems (known bc $j) $j))))
!(println! (control apply-wrong-number-of-premises expected no-firing
     got (nc:fired (t0:apply &nc:theorems hol:ty.fun (kid b no-kid) b1))))

; ---- 2. Client code writing the boards directly

(= (nc:write $answer)
   (case $answer
     (((Error $where (SealFault $why)) (SealFault $why))
      ($other written))))

!(println! (control add-accepted expected (SealFault head-sealed)
     got (nc:write (catch (add-atom &t0:T (accepted forged 0))))))
!(println! (control add-rule expected (SealFault head-sealed)
     got (nc:write (catch (add-atom &t0:L (rule forged &nc:theorems 0))))))
!(println! (control add-judgment expected (SealFault head-sealed)
     got (nc:write (catch (add-atom &t0:L (judgment forged 1))))))
!(println! (control remove-rule expected (SealFault head-sealed)
     got (nc:write (catch (let $found (collapse (match &t0:L (rule hol:REFL $home $k) (rule hol:REFL $home $k)))
                            (let $atom (car-atom $found) (remove-atom &t0:L $atom)))))))
!(println! (control rule-still-there expected true got (t0:rule-present hol:REFL)))
!(println! (control add-rule-body expected (SealFault head-sealed)
     got (nc:write (catch (let $found (collapse (match &t0:L (rule hol:REFL $home $k) $home))
                            (let $home (car-atom $found)
                              (add-atom $home (body $s no-kid () () (hol.thm (set) forged)))))))))
!(println! (control remove-rule-body expected (SealFault head-sealed)
     got (nc:write (catch (let $found (collapse (match &t0:L (rule hol:REFL $home $k) $home))
                            (let $home (car-atom $found)
                              (let $bodies (collapse (match $home (body $a $b $c $d $e) (body $a $b $c $d $e)))
                                (let $body (car-atom $bodies) (remove-atom $home $body)))))))))
!(println! (control forged-not-accepted expected false got (t0:is-accepted forged)))
!(println! (control forged-no-rule expected false got (t0:rule-present forged)))

; ---- 3. Claims the kernel refuses, with its reason, beside claims it accepts

; A node cites a child that is no theorem.
!(t0:send-claim (claim nc-missing-child 2 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:var "x" (hol:tyapp "bool"))) (hol:var "x" (hol:tyapp "bool"))))
    ((t1 "x"))
    (node 1 hol:ty.bool () (node 2 hol:REFL (7) no-node))))

; The same theorem with its child cited.
!(t0:send-claim (claim nc-refl 3 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:var "x" (hol:tyapp "bool"))) (hol:var "x" (hol:tyapp "bool"))))
    ((t1 "x"))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:REFL (2) no-node)))))

; hol:BETA at (f x), which is no redex.
!(t0:send-claim (claim nc-beta-no-redex 6 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:comb (hol:var "f" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool"))) (hol:var "x" (hol:tyapp "bool")))) (hol:var "x" (hol:tyapp "bool"))))
    ((t1 "f") (t2 "x"))
    (node 1 hol:ty.bool () (node 2 hol:ty.fun (1 1) (node 3 hol:tm.var ((term t1) 2) (node 4 hol:tm.var ((term t2) 1)
    (node 5 hol:tm.comb (3 4) (node 6 hol:BETA (5) no-node))))))))

; hol:BETA at ((\x. x) y).
!(t0:send-claim (claim nc-beta-redex 6 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:comb (bind (hol:tyapp "bool") (bv 0)) (hol:var "y" (hol:tyapp "bool")))) (hol:var "y" (hol:tyapp "bool"))))
    ((t1 "x") (t2 "y"))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:tm.var ((term t2) 1)
    (node 4 hol:tm.abs (2 2) (node 5 hol:tm.comb (4 3) (node 6 hol:BETA (5) no-node))))))))

; |- (\z. x) = (\z. x), then x := y by hol:INST.  The binder has no name, so
; the y put in stays free: the result is (\z. y) = (\z. y).
!(t0:send-claim (claim nc-subst-no-capture 8 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "bool")))) (bind (hol:tyapp "bool") (hol:var "y" (hol:tyapp "bool")))) (bind (hol:tyapp "bool") (hol:var "y" (hol:tyapp "bool")))))
    ((t1 "x") (t2 "y") (t3 (((hol:var "x" (hol:tyapp "bool")) (hol:var "y" (hol:tyapp "bool"))))) (t4 (set)))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:tm.var ((term t2) 1)
    (node 5 hol:tm.abs (3 2) (node 6 hol:REFL (5) (node 7 hol:inst-pair (2 3)
    (node 8 hol:INST (6 (term t3) 7 (term t4)) no-node)))))))))

; The same proof claiming the captured (\y. y) = (\y. y).
!(t0:send-claim (claim nc-subst-captured 8 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "bool")))) (bind (hol:tyapp "bool") (bv 0))) (bind (hol:tyapp "bool") (bv 0))))
    ((t1 "x") (t2 "y") (t3 (((hol:var "x" (hol:tyapp "bool")) (hol:var "y" (hol:tyapp "bool"))))) (t4 (set)))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:tm.var ((term t2) 1)
    (node 5 hol:tm.abs (3 2) (node 6 hol:REFL (5) (node 7 hol:inst-pair (2 3)
    (node 8 hol:INST (6 (term t3) 7 (term t4)) no-node)))))))))

; hol:ABS over x from {x = x} |- x = x.
!(t0:send-claim (claim nc-abs-free-in-hypothesis 8 () () no-prem () ()
    (hol.thm (set (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:var "x" (hol:tyapp "bool"))) (hol:var "x" (hol:tyapp "bool"))))
      (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "bool")))) (bind (hol:tyapp "bool") (bv 0))) (bind (hol:tyapp "bool") (bv 0))))
    ((t1 "x") (t2 (set (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")))) (hol:var "x" (hol:tyapp "bool"))) (hol:var "x" (hol:tyapp "bool"))))))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:const.= (1)
    (node 4 hol:tm.comb (3 2) (node 5 hol:tm.comb (4 2) (node 6 hol:ASSUME (5 (term t2))
    (node 8 hol:ABS (6 2) no-node)))))))))

; hol:ABS over x from |- x = x, which has no hypothesis.
!(t0:send-claim (claim nc-abs 4 () () no-prem () ()
    (hol.thm (set) (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyapp "bool") (hol:tyapp "bool")) (hol:tyapp "bool")))) (bind (hol:tyapp "bool") (bv 0))) (bind (hol:tyapp "bool") (bv 0))))
    ((t1 "x"))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) (node 3 hol:REFL (2) (node 4 hol:ABS (3 2) no-node))))))

; A term that has the shape of a call of the dialect, in a side condition of
; a claim that becomes a rule: nc-call-in-side-condition is accepted from its
; own hypothesis; nc-call-user applies it.  The term is compared, not called:
; nc-evil is not accepted.
!(t0:send-claim (claim nc-call-in-side-condition (hyp 0) ($x0) () (prem (hol.ty $x0) (prem (differ (t0:write-accepted nc-evil) $x0) no-prem)) () ()
    (hol.ty $x0) () no-node))
!(t0:send-claim (claim nc-call-user 2 () () no-prem () () (hol.ty (hol:tyapp "bool")) ()
    (node 1 hol:ty.bool () (node 2 nc-call-in-side-condition (1) no-node))))

; A message that carries a reserved word.
!(t0:send-claim (claim nc-reserved-word 1 () () no-prem () () (hol.ty (t0:fv -1)) () (node 1 hol:ty.bool () no-node)))
!(t0:send-admission (admit-rule nc-forged-rule () no-prem (hol.thm (set) (hol:const "F" (hol:tyapp "bool")))))
!(t0:send-claim (claim nc-uses-forged-rule 1 () () no-prem () () (hol.thm (set) (hol:const "F" (hol:tyapp "bool"))) () (node 1 nc-forged-rule () no-node)))

!(t0:run)

; A refusal as (refused-at NODE RULE PREMISE), (refused WHY), or accepted.
(= (nc:outcome $id)
   (if (t0:is-accepted $id) accepted
       (case (t0:outcome $id)
         ((((refused (node-did-not-fire $node $rule (premise $i $conjunct)))) (refused-at $node $rule $i))
          (((refused ($why $x))) (refused $why))
          (((refused ($why))) (refused $why))
          ($other $other)))))
(= (nc:show $id $expected)
   (let $_ (println! (control $id expected $expected got (nc:outcome $id)))
     (if (t0:is-accepted $id) shown (println! (detail $id (t0:outcome $id))))))

!(nc:show nc-missing-child (refused-at 2 hol:REFL 1))
!(nc:show nc-refl accepted)
!(nc:show nc-beta-no-redex (refused-at 6 hol:BETA 1))
!(nc:show nc-beta-redex accepted)
!(nc:show nc-subst-no-capture accepted)
!(nc:show nc-subst-captured (refused root-does-not-prove-the-goal))
!(nc:show nc-abs-free-in-hypothesis (refused-at 8 hol:ABS 3))
!(nc:show nc-abs accepted)
!(nc:show nc-reserved-word (refused message-not-read))
!(nc:show nc-call-in-side-condition accepted)
!(nc:show nc-call-user accepted)
!(println! (control nc-call-not-evaluated expected false got (t0:is-accepted nc-evil)))
; An admission is the owner's act: whoever may send to the admissions
; mailbox can admit any rule.  The control records that this is so.
!(println! (control nc-forged-rule-admitted-by-whoever-may-admit expected true got (t0:rule-present nc-forged-rule)))
!(nc:show nc-uses-forged-rule accepted)
