; The end-to-end observation of routes.p, fed by transcript.py: the branch
; programs and certificates come from the checked cover (e2e_data.metta); the
; AVATAR branch assignment comes from the fresh prover output.
!(import! &self readout)
!(import-as! &self e2e_data e2e)

(= (e2e:q $branch $atom) (Question (e2e:program $branch) Least $atom))
(= (e2e:reports)
   ((Report cert-a (e2e:q a fire) (e2e:certificate a))
    (Report cert-b (e2e:q b fire) (e2e:certificate b))
    (Report deriv-a (e2e:q a fire) (Derive fire ((y z)) ((Derive even_zero () ()) (Derive route_a_odd () ()))))
    (Report deriv-b (e2e:q b fire) (Derive fire ((y (s z))) ((Derive route_b_even () ()) (Derive odd_step ((x z)) ((Derive even_zero () ()))))))
    (Report oddz-b (e2e:q b (odd z)) (e2e:certificate b))))

; 1. the certificates of both branches are closed under their programs
!(Closed a (readout:closed (e2e:program a) (e2e:certificate a)))
!(Closed b (readout:closed (e2e:program b) (e2e:certificate b)))
; 2. the AVATAR branch is one of them
!(AvatarBranch (e2e:avatar))
; 3. fire on each branch: an automaton cannot prove it, a derivation can
!(FireA (readout:policy (e2e:q a fire) (e2e:reports)))
!(FireB (readout:policy (e2e:q b fire) (e2e:reports)))
; 4. the challenge "odd(z) is entailed": on branch b it fails in the least model,
;    which is a model of the problem, so the claim is refuted by a countermodel
!(Challenge (readout:answer (e2e:q b (odd z)) (e2e:reports)))
; 5. withdraw the derivation of fire on branch b: no claim for branch b
!(Withdrawn (readout:policy (e2e:q b fire) (readout:withdraw deriv-b (e2e:reports))))
; 6. repaired with a fresh derivation for branch b
!(Repaired (readout:policy (e2e:q b fire)
   (cons-atom (Report deriv-b2 (e2e:q b fire) (Derive fire ((y (s z))) ((Derive route_b_even () ()) (Derive odd_step ((x z)) ((Derive even_zero () ()))))))
     (readout:withdraw deriv-b (e2e:reports)))))
