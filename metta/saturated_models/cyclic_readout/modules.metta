; Higher-order, receiver-checked cyclic proof, Horn readout, modal mu-calculus,
; and semantic transfer library for Relay.
;
; Default `!(import! &self X)` exposes only `X:`.
; `!(import-as! &self X alias)` exposes only `alias:`.
; Producer (`cyclic-producer`) is strictly separate and never imported by receivers.
(module cyclic-mu cyclic_mu)
(module cyclic-horn cyclic_horn)
(module cyclic-transfer cyclic_transfer)
(module cyclic-consumer cyclic_consumer)
(module dynamic-behaviour dynamic_behaviour)
(module revisable-memory revisable_memory)
(module agency-service agency_service (exports start ask tell act end Answer yes no undecided))
(module cyclic-producer cyclic_producer)
