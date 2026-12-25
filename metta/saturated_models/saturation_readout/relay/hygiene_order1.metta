; readout, then an unrelated library
!(import! &self readout)
!(import! &self memory)
!(import-as! &self parity_data parity)
!(Order (readout:closed (parity:program) (parity:two-states)) (readout:self-test))
