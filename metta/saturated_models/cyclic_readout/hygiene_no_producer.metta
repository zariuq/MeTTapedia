; Hygiene & Producer-Absent Replay test:
; Imports only cyclic-mu (never cyclic-producer).
; Independently verifies serialized proof-graph, progress-measure, and disproof-strategy
; objects with cyclic-producer completely absent from the environment.
!(import! &self cyclic-mu)

(= (lts-loop) (LTS (s0) (step) ((Edge s0 step s0))))
(= (obs-none) (fn lab (fn s False)))
(= (phi-mu) (quote (mu (fn x (or (obs ok) (dia step x))))))
(= (phi-nu) (quote (nu (fn x (dia step x)))))

(= (serialized-nu-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 2 True) (Pos s0 1 True) (Pos s0 0 True))
     (((Pos s0 2 True) (Pos s0 0 True))
      ((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True)))
     ((BackLink (Pos s0 2 True) (Pos s0 0 True)))
     ()))

(= (serialized-nu-strat)
   (Strategy MaxEven
     ((Pos s0 2 True) (Pos s0 1 True) (Pos s0 0 True))
     (((Pos s0 2 True) (Pos s0 0 True))
      ((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True)))))

(= (serialized-mu-disproof)
   (Strategy MaxEven
     ((Pos s0 4 False) (Pos s0 3 False) (Pos s0 2 False) (Pos s0 1 False) (Pos s0 0 False))
     (((Pos s0 4 False) (Pos s0 0 False))
      ((Pos s0 0 False) (Pos s0 1 False))
      ((Pos s0 2 False) (Pos s0 2 False)))))

!(ProducerAbsent (cyclic-producer:synthesize-parity (lts-loop) (obs-none) (phi-nu) s0))
!(ReplayNuPG (cyclic-mu:verify-proof-graph (lts-loop) (obs-none) (phi-nu) s0 (serialized-nu-pg)))
!(ReplayNuMeasure (cyclic-mu:verify-measure (lts-loop) (obs-none) (phi-nu) s0 (serialized-nu-strat) (Measure ())))
!(ReplayMuDisproof (cyclic-mu:verify-disproof-strategy (lts-loop) (obs-none) (phi-mu) s0 (serialized-mu-disproof)))
