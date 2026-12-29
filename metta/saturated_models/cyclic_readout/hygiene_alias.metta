; Hygiene test: import-as. exposes only the requested alias prefix,
; preserving identity while leaving the default prefix unreduced.
!(import-as! &self cyclic-mu cm)
!(Aliased (cm:mem 1 (1 2)))
!(DefaultUnbound (cyclic-mu:mem 1 (1 2)))
!(AliasedAlpha (cm:alpha-eq (quote (mu (fn x (or (obs ok) (dia step x))))) (quote (mu (fn y (or (obs ok) (dia step y)))))))
