; Hygiene test: importing only cyclic-mu exposes cyclic-mu: and NOTHING else
; (cyclic-horn:, cyclic-transfer:, cyclic-consumer:, cyclic-producer: remain unreduced).
!(import! &self cyclic-mu)
!(MuMem (cyclic-mu:mem 1 (1 2)))
!(NoHorn (cyclic-horn:mem 1 (1 2)))
!(NoTransfer (cyclic-transfer:mem 1 (1 2)))
!(NoConsumer (cyclic-consumer:default-policy (VerifiedSuccess Ok)))
!(NoProducer (cyclic-producer:add-uniq 1 (2)))
