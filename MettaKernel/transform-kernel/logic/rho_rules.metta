; The rho calculus as rule data: the admissions of rhoRules.
;
; Classification: derived.  Every line below the header is printed by Lean
; from Mettapedia.Logic.TierZero.Adequacy.Rho.rhoRules (lean/RenderRho.lean,
; block "presentation rho"); tools/make_worlds.sh adds only the send.  Do not
; edit: render again.
;
; Judgments: (rho.sc P Q) structural congruence, (rho.ne X Y) name
; equivalence, (rho.subst Q A R) the COMM substitution of Q into the
; abstraction A = (bind rho:name B), (rho.step P P') one COMM in a parallel
; context, (rho.run P P') a run.  Processes: rho:nil, (rho:par P Q),
; (rho:send X P), (rho:recv X (bind rho:name B)) whose body calls the received
; name (bv 0), (rho:drop X); a name is (bv i) or (rho:quote P).  Rules: ten of
; structural congruence, five of name equivalence, the substitution (open the
; body at rho:hole, then run Q at each drop of it and hold (rho:quote Q) at
; each other occurrence), COMM in a context, and two of runs.

!(t0:send-admission (admit-judgment rho.sc 2))
!(t0:send-admission (admit-judgment rho.ne 2))
!(t0:send-admission (admit-judgment rho.subst 3))
!(t0:send-admission (admit-judgment rho.step 2))
!(t0:send-admission (admit-judgment rho.run 2))
!(t0:send-admission (admit-rule rho:sc.refl ($x0) (prem (given $x0) no-prem) (rho.sc $x0 $x0)))
!(t0:send-admission (admit-rule rho:sc.symm ($x0 $x1) (prem (rho.sc $x0 $x1) no-prem) (rho.sc $x1 $x0)))
!(t0:send-admission (admit-rule rho:sc.trans ($x0 $x1 $x2) (prem (rho.sc $x0 $x1) (prem (rho.sc $x1 $x2) no-prem)) (rho.sc $x0 $x2)))
!(t0:send-admission (admit-rule rho:sc.unit ($x0) (prem (given $x0) no-prem) (rho.sc (rho:par $x0 rho:nil) $x0)))
!(t0:send-admission (admit-rule rho:sc.swap ($x0 $x1) (prem (given $x0) (prem (given $x1) no-prem)) (rho.sc (rho:par $x0 $x1) (rho:par $x1 $x0))))
!(t0:send-admission (admit-rule rho:sc.assoc ($x0 $x1 $x2) (prem (given $x0) (prem (given $x1) (prem (given $x2) no-prem))) (rho.sc (rho:par (rho:par $x0 $x1) $x2) (rho:par $x0 (rho:par $x1 $x2)))))
!(t0:send-admission (admit-rule rho:sc.par ($x0 $x1 $x2 $x3) (prem (rho.sc $x0 $x1) (prem (rho.sc $x2 $x3) no-prem)) (rho.sc (rho:par $x0 $x2) (rho:par $x1 $x3))))
!(t0:send-admission (admit-rule rho:sc.send ($x0 $x1 $x2 $x3) (prem (rho.ne $x0 $x1) (prem (rho.sc $x2 $x3) no-prem)) (rho.sc (rho:send $x0 $x2) (rho:send $x1 $x3))))
!(t0:send-admission (admit-rule rho:sc.recv ($x0 $x1 $x2 $x3) (prem (rho.ne $x0 $x1) (prem (rho.sc $x2 $x3) no-prem)) (rho.sc (rho:recv $x0 (bind rho:name $x2)) (rho:recv $x1 (bind rho:name $x3)))))
!(t0:send-admission (admit-rule rho:sc.drop ($x0 $x1) (prem (rho.ne $x0 $x1) no-prem) (rho.sc (rho:drop $x0) (rho:drop $x1))))
!(t0:send-admission (admit-rule rho:ne.refl ($x0) (prem (given $x0) no-prem) (rho.ne $x0 $x0)))
!(t0:send-admission (admit-rule rho:ne.symm ($x0 $x1) (prem (rho.ne $x0 $x1) no-prem) (rho.ne $x1 $x0)))
!(t0:send-admission (admit-rule rho:ne.trans ($x0 $x1 $x2) (prem (rho.ne $x0 $x1) (prem (rho.ne $x1 $x2) no-prem)) (rho.ne $x0 $x2)))
!(t0:send-admission (admit-rule rho:ne.quote-drop ($x0) (prem (given $x0) no-prem) (rho.ne (rho:quote (rho:drop (rho:quote $x0))) (rho:quote $x0))))
!(t0:send-admission (admit-rule rho:ne.quote ($x0 $x1) (prem (rho.sc $x0 $x1) no-prem) (rho.ne (rho:quote $x0) (rho:quote $x1))))
!(t0:send-admission (admit-rule rho:subst ($x0 $x1 $x2 $x3) (prem (given $x0) (prem (given (bind rho:name $x1)) (prem (absent-from rho:hole $x1) (prem (is $x2 (open $x1 rho:hole)) (prem (is $x3 (subst (((rho:drop rho:hole) $x0) (rho:hole (rho:quote $x0))) $x2)) no-prem))))) (rho.subst $x0 (bind rho:name $x1) $x3)))
!(t0:send-admission (admit-rule rho:comm ($x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7) (prem (rho.sc $x0 (rho:par (rho:par (rho:send $x1 $x2) (rho:recv $x3 (bind rho:name $x4))) $x5)) (prem (rho.ne $x1 $x3) (prem (rho.subst $x2 (bind rho:name $x4) $x6) (prem (rho.sc (rho:par $x6 $x5) $x7) no-prem)))) (rho.step $x0 $x7)))
!(t0:send-admission (admit-rule rho:run.refl ($x0 $x1) (prem (rho.sc $x0 $x1) no-prem) (rho.run $x0 $x1)))
!(t0:send-admission (admit-rule rho:run.step ($x0 $x1 $x2) (prem (rho.step $x0 $x1) (prem (rho.run $x1 $x2) no-prem)) (rho.run $x0 $x2)))
