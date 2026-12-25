; One observer over the parity template: evidence with identities, withdrawal,
; a stale certificate after an edit, a question the old summary cannot answer,
; and two histories that the old summary cannot tell apart.
;
;   cetta --lang relay observer.metta
!(import! &self readout)
!(import-as! &self parity_data parity)

; even(s(s(z))): even_step at x = z, from even_zero
(= (obs:d-even2) (Derive even_step ((x z)) ((Derive even_zero () ()))))
(= (obs:q-even2) (Question (parity:program) Least (even (s (s z)))))
(= (obs:q-fire) (Question (parity:program) Least fire))
(= (obs:q-fire-all) (Question (parity:program) AllModels fire))
(= (obs:store)
   ((Report r1 (obs:q-even2) (obs:d-even2))
    (Report r2 (obs:q-even2) (obs:d-even2))
    (Report a1 (obs:q-fire) (parity:two-states))
    (Report a2 (obs:q-fire-all) (parity:two-states))))

!(Closed (readout:closed (parity:program) (parity:two-states)))
!(Even2 (readout:answer (obs:q-even2) (obs:store)))
; withdraw one of two equal reports: the other proof is reused
!(WithdrawR1 (readout:answer (obs:q-even2) (readout:withdraw r1 (obs:store))))
; withdraw both: no claim, not the opposite; the policy asks for evidence
!(WithdrawBoth (readout:answer (obs:q-even2) (readout:withdraw r2 (readout:withdraw r1 (obs:store)))))
!(PolicyBoth (readout:policy (obs:q-even2) (readout:withdraw r2 (readout:withdraw r1 (obs:store)))))
; fire: absent from the least model, not refuted over all models
!(Fire (readout:answer (obs:q-fire) (obs:store)))
!(FireAll (readout:answer (obs:q-fire-all) (obs:store)))
; the edit adds odd(z): the old certificate is not closed under the new program
(= (obs:q-fire2) (Question (parity:revised) Least fire))
!(Stale (readout:policy (obs:q-fire2) ((Report a3 (obs:q-fire2) (parity:two-states)))))
; the closed three-state automaton accepts fire: it cannot prove it; a derivation can
(= (obs:d-fire2) (Derive fire ((y z)) ((Derive even_zero () ()) (Derive odd_zero () ()))))
!(Fire2 (readout:policy (obs:q-fire2) ((Report a4 (obs:q-fire2) (parity:three-closed)) (Report d1 (obs:q-fire2) (obs:d-fire2)))))
; a question the old summary has no answer for: pair after the edit, from the retained program
(= (obs:d-pair1) (Derive pair_step ((x z) (y z)) ((Derive pair_zero () ((obs:d-fire2))))))
!(Pair11 (readout:answer (Question (parity:revised) Least (pair (s z) (s z))) ((Report d2 (Question (parity:revised) Least (pair (s z) (s z))) (obs:d-pair1)))))
; two histories, one old summary: the summary is a certificate for the first only
!(Histories (readout:closed (parity:program) (parity:two-states)) (readout:closed (parity:revised) (parity:two-states)))
; after the edit, the old derivation of even(s(s(z))) is checked again and still holds
!(Reuse (readout:answer (Question (parity:revised) Least (even (s (s z)))) ((Report r3 (Question (parity:revised) Least (even (s (s z)))) (obs:d-even2)))))
; the refined memory refutes even(s(z)) in the revision
!(Refined (readout:answer (Question (parity:revised) Least (even (s z))) ((Report a5 (Question (parity:revised) Least (even (s z))) (parity:three-closed)))))
; a forged derivation: the wrong clause for the head
!(Forged (readout:answer (obs:q-even2) ((Report f1 (obs:q-even2) (Derive odd_step ((x z)) ((Derive even_zero () ())))))))
