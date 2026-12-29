; Hygiene test: importing cyclic-consumer exposes only cyclic-consumer:
; and does not leak cyclic-mu:, cyclic-horn:, cyclic-transfer:, or cyclic-producer:.
!(import! &self cyclic-consumer)
!(ConsumerOk (cyclic-consumer:default-policy (VerifiedSuccess Ok)))
!(NoMu (cyclic-mu:mem 1 (1 2)))
!(NoHorn (cyclic-horn:mem 1 (1 2)))
!(NoTransfer (cyclic-transfer:mem 1 (1 2)))
!(NoProducer (cyclic-producer:add-uniq 1 (2)))
