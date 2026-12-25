; The designated model of a finished E run on CAT001-2 (TPTP), as an observer
; sees it: equalities by normal forms; the model-hood of the rules for the
; input is a premise report from negsel.py, cited by identity.
;
;   cetta --lang relay external.metta
!(import! &self readout)
!(import-as! &self cat001_data cat001)

!(HG (readout:equal (cat001:rules) h g 1000))
!(Compose (readout:equal (cat001:rules) (compose a h) (compose a g) 1000))
!(Domains (readout:equal (cat001:rules) (domain h) (codomain a) 1000))
; with the premise report m1 (every input clause holds in this model), h = g is not entailed
!(WithPremise (readout:model-reading (cat001:rules) h g 1000 ((ModelOf CAT001-2)) CAT001-2))
; withdrawn: only the reading in the named model is left, not the opposite
!(Withdrawn (readout:model-reading (cat001:rules) h g 1000 () CAT001-2))
; too little fuel is reported as such
!(Fuel (readout:equal (cat001:rules) (domain (domain (domain h))) (domain b) 1))
