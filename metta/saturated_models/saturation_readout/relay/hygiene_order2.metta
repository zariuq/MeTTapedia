; an unrelated library, then readout
!(import! &self memory)
!(import! &self readout)
!(import-as! &self parity_data parity)
!(Order (readout:closed (parity:program) (parity:two-states)) (readout:self-test))
