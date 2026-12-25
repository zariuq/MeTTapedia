; Designated models of E runs read by Relay's own common model reader (the module observe), not by the
; readout library: the roots are the 25 positive unit equations of E's final set (cat001_obs_data.metta,
; written by to_observe.py), the model is that of their normal forms under a unit-weight KBO.
!(import! &self observe)
!(import! &self clauses (eq))
!(import-as! &self cat001_obs_data cat001-obs)
(= (cat001-obs:ask $literal)
   (observe:ask revision1 (cat001-obs:sig) (cat001-obs:roots) () (Normal UnitKBO) $literal))
!(bind! &neq (cat001-obs:ask (quote (Neg (eq h g)))))
!(bind! &ev (observe:reduce &neq 40))
; h and g are distinct in the model: the negated conjecture holds, so the conjecture is not entailed
!(observe:replay &neq &ev 0)
; the same evidence offered for the opposite question is stale
!(observe:replay (cat001-obs:ask (quote (Pos (eq h g)))) &ev 0)
; a hypothesis of the problem holds in the model: compose(a,h) = compose(a,g)
!(bind! &hyp (cat001-obs:ask (quote (Pos (eq (compose a h) (compose a g))))))
!(observe:replay &hyp (observe:reduce &hyp 40) 0)
; CAT002-2 in the same way: 35 positive unit equations
!(import-as! &self cat002_obs_data cat002-obs)
(= (cat002-obs:ask $literal)
   (observe:ask revision1 (cat002-obs:sig) (cat002-obs:roots) () (Normal UnitKBO) $literal))
!(bind! &neq2 (cat002-obs:ask (quote (Neg (eq h g)))))
; 40 rounds of the reader's completion do not finish: undetermined, which is neither a refusal nor an answer
!(case (observe:reduce &neq2 40) (((Undetermined $x) (Cat002 Undetermined 40)) ($other (Cat002 Other 40))))
!(observe:replay &neq2 (observe:reduce &neq2 150) 0)
; evidence for CAT001-2 is not evidence for CAT002-2
!(observe:replay &neq2 &ev 0)
