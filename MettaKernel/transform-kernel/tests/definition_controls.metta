; Controls on the owner's definitions: each refused definition beside one
; that is admitted.
;
; Classification: calibration fixture.
;
; Run after operations.metta, kernel.metta, logic/hol_rules.metta and
; logic/opentheory_extensions.metta.  Each line prints
; (control NAME expected E got G); tools/run_controls.sh compares.

!(t0:run)
!(hol:declare-constant "c")
!(hol:declare-constant "c2")

; |- (hol.tm c bool), c an undefined constant, declared above.
!(t0:send-claim (claim dc-const-c 2 () () no-prem () ()
    (hol.tm (hol:const "c" (hol:tyapp "bool")) (hol:tyapp "bool"))
    ()
    (node 1 hol:ty.bool () (node 2 hol:const.c (1) no-node))))
!(t0:send-claim (claim dc-const-c2 2 () () no-prem () ()
    (hol.tm (hol:const "c2" (hol:tyapp "bool")) (hol:tyapp "bool"))
    ()
    (node 1 hol:ty.bool () (node 2 hol:const.c2 (1) no-node))))
; A constant no one declared is no term.
!(t0:send-claim (claim dc-const-undeclared 2 () () no-prem () ()
    (hol.tm (hol:const "nobody" (hol:tyapp "bool")) (hol:tyapp "bool"))
    ()
    (node 1 hol:ty.bool () (node 2 hol:const.nobody (1) no-node))))
; |- (hol.tm x bool), x a variable.
!(t0:send-claim (claim dc-variable 2 () () no-prem () ()
    (hol.tm (hol:var "x" (hol:tyapp "bool")) (hol:tyapp "bool"))
    ((t1 "x"))
    (node 1 hol:ty.bool () (node 2 hol:tm.var ((term t1) 1) no-node))))
; |- (hol.tm ((\x:A. x) = (\x:A. x)) bool): the type variable A is not in bool.
!(t0:send-claim (claim dc-type-variable 7 () () no-prem () ()
    (hol.tm (hol:comb (hol:comb (hol:const "=" (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyvar "A") (hol:tyvar "A")) (hol:tyapp "fun" (hol:tyapp "fun" (hol:tyvar "A") (hol:tyvar "A")) (hol:tyapp "bool")))) (bind (hol:tyvar "A") (bv 0))) (bind (hol:tyvar "A") (bv 0))) (hol:tyapp "bool"))
    ((t1 "A") (t2 "x"))
    (node 1 hol:ty.var ((term t1)) (node 2 hol:ty.fun (1 1) (node 3 hol:const.= (2) (node 4 hol:tm.var ((term t2) 1)
    (node 5 hol:tm.abs (4 4) (node 6 hol:tm.comb (3 5) (node 7 hol:tm.comb (6 5) no-node)))))))))
!(t0:run)

(= (dc:result $answer)
   (case $answer
     (((defined $rule $equation) (defined $rule))
      ((refused (name-has-a-status $name)) (not-replayable-here $name))
      ($other $other))))

!(println! (control undeclared-constant-is-no-term expected false got (t0:is-accepted dc-const-undeclared)))
!(println! (control declared-constant-is-a-term expected true got (t0:is-accepted dc-const-c)))
!(println! (control define-the-primitive-equality expected (not-replayable-here "=") got (dc:result (hol:define-const "=" dc-const-c))))
!(println! (control define-an-undefined-constant expected (not-replayable-here "c") got (dc:result (hol:define-const "c" dc-const-c2))))
!(println! (control define-open-term expected refused got (dc:result (hol:define-const "v" dc-variable))))
!(println! (control define-extra-type-variable expected refused got (dc:result (hol:define-const "e" dc-type-variable))))
!(println! (control define-unaccepted-claim expected refused got (dc:result (hol:define-const "u" dc-no-such-claim))))
!(println! (control define expected (defined hol:def.d) got (dc:result (hol:define-const "d" dc-const-c))))
!(println! (control defined-constant-has-its-formation-rule expected true got (t0:rule-present hol:const.d)))
; The same definition again is the rule already there; another definition of
; the name is not replayable here.
!(println! (control define-again-the-same expected (defined hol:def.d) got (dc:result (hol:define-const "d" dc-const-c))))
!(println! (control define-again-otherwise expected (not-replayable-here "d") got (dc:result (hol:define-const "d" dc-const-c2))))
!(println! (control rules-named-d expected 1 got (size-atom (collapse (match &t0:L (rule hol:def.d $home $k) $k)))))
