; Hygiene test: a caller defining an equation under a sealed library name
; must fail with ModuleOwnsName before any call can be answered twice.
!(import! &self cyclic-mu)
(= (cyclic-mu:mem $x $xs) Clash)
!(MuMem (cyclic-mu:mem 1 (1 2)))
