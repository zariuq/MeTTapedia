; Controls for the library: matching a fragment at a proof node, the savings and the decision, and
; the occurrences handed to Lean (Lemmas.lean states each lemma from them).  Each prints
; (control NAME ok/FAILED).
(= (ctl $c_name $c_got $c_want) (println! (control $c_name (if (== $c_got $c_want) ok (FAILED (got $c_got) (want $c_want))))))

; a fragment's holes take what stands there, in order; another head does not fit
!(ctl match-holes
      (lib:mt (pcite f ((hole term) (app c ()))) (pcite f ((app a ()) (app c ()))) 0 () (ma () () ()))
      (ma ((hv term (app a ()) () none)) () ()))
!(ctl match-other-head (lib:mt (pcite f ((hole term))) (pcite g ((app a ()))) 0 () (ma () () ())) Fail)
; a hole of a proof's kind does not take a term
!(ctl match-kind (lib:mt (pcite f ((hole proof))) (pcite f ((app a ()))) 0 () (ma () () ())) Fail)
; under a binder of the fragment, a hole keeps that binder (its value is a function of it)
!(ctl match-under-binder
      (lib:mt (plam _ (app Nat ()) (pcite f ((hole term)))) (plam x (app Nat ()) (pcite f ((dbv 0)))) 0 () (ma () () ()))
      (ma ((hv term (dbv 0) ((bd plam x (app Nat ()))) none)) () ()))
; a reference outside the fragment is a parameter: one value everywhere, never a binder of the fragment
!(ctl free-consistent
      (lib:mt (pcite f ((dbv 0) (dbv 0))) (pcite f ((app a ()) (app a ()))) 0 () (ma () () ()))
      (ma () ((fv 0 (app a ()))) ()))
!(ctl free-differs (lib:mt (pcite f ((dbv 0) (dbv 0))) (pcite f ((app a ()) (app b ()))) 0 () (ma () () ())) Fail)
!(ctl free-captures
      (lib:mt (plam _ (app Nat ()) (pcite f ((dbv 1)))) (plam x (app Nat ()) (pcite f ((dbv 0)))) 0 () (ma () () ()))
      Fail)

; exact savings: a citation's two nodes and a level argument per universe; a binder above a hole
; costs its abstraction
!(ctl saving-plain (lib:saving (pcite f ((app a ()) (app b ()) (hole term))) 5) 3)
!(ctl saving-binder (lib:saving (plam _ (sort (lvl l_u)) (hole proof)) 4) 0)

; the decision: a fragment with many expected uses becomes a lemma, one seen once does not
(LibPosterior 0.5 10)
(LibCandidate "1111111111aaaa" (pcite f1 ((app a ((app b ((app c ()))))) (hole term))) 7 30 1.0)
(LibCandidate "2222222222bbbb" (pcite f2 ((app a ((app b ((app c ()))))) (hole term))) 7 1 0.001)
!(let $x (lib:choose 100)
   (let $ns (collapse (match &self (LibLemma $n $t) $n))
     (ctl choose-by-utility (pr (term:member-of lemma_1111111111 $ns) (term:member-of lemma_2222222222 $ns)) (pr True False))))

; occurrences, for Lean: a node a chosen lemma's fragment matches, with the binders above it,
; innermost first; a node with another head is not one
(TransportProof ctl_o1 (plam v_x (app Nat ()) (plam v_y (app Nat ()) (pcite of ((phyp v_y ()) (app a ()))))))
(TransportProof ctl_o2 (plam v_x (app Nat ()) (pcite other ((phyp v_x ()) (app a ())))))
!(lib:add-lemma lemma_of (pcite of ((hole proof) (hole term))))
!(lib:occurrences (ctl_o1 ctl_o2))
!(ctl occurrence-with-binders (collapse (match &self (LibOccAt lemma_of ctl_o1 $e $t) ($e $t)))
      ((((bv v_y (app Nat ())) (bv v_x (app Nat ()))) (pcite of ((phyp v_y ()) (app a ()))))))
!(ctl occurrence-other-head (collapse (match &self (LibOccAt lemma_of ctl_o2 $e $t) $t)) ())
; a node under its binders, innermost first, as one closed proof
!(ctl wrap-binders (lib:wrap-binders ((bv v_y (app Nat ())) (bv v_x (app Nat ()))) (phyp v_y ()))
      (plam v_x (app Nat ()) (plam v_y (app Nat ()) (phyp v_y ()))))
