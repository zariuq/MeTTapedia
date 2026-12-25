; A client that imports only readout: adapter and ev: names are not defined.
!(import! &self readout)
!(SelfTest (readout:self-test))
!(Adapter (readout-ev:support q ()))
!(Evidence (ev:holds (Given r1) (r1)))
!(Memory (memory:states m))
