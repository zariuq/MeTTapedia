; The outer shape also matches a stored equation before its operand runs.
(= (port-leaf) cooked)
(= (port-choose (port-leaf)) pattern-clause)
(= (port-choose cooked) literal-clause)
!(collapse (port-choose (port-leaf)))
; With no nested redex in the subject, this distinguishes equation-head semantics.
!(collapse (port-choose cooked))
; A held operand must not be reduced just because it has an address.
(: port-held (-> Atom Atom))
(= (port-held $x) held)
!(port-held (port-leaf))
!(quote (port-leaf))
