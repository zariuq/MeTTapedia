; The cover judgement inside Relay: questions with named binders, articles handed over, a revised report.
!(import! &self readout-cover)
!(import! &self theory)

!(bind! &fire (quote (entailed (fn b (At b Fire)))))
!(bind! &odd (quote (entailed (fn b (At b (Odd Z))))))
!(bind! &either (quote (entailed (fn b (At b (Or (Odd Z) (Even (S Z))))))))

!(Fire (readout-cover:check current &fire 20000))
!(Odd (readout-cover:check current &odd 20000))
!(Either (readout-cover:check current &either 20000))
!(Carried (readout-cover:check current (quote (transported (fn b (At b Fire)) (fn c (At c (Or (Odd Z) Fire))))) 20000))
!(Escape (readout-cover:check current (quote (implies (fn b (At RouteA Fire)) (fn b (At b Fire)))) 20000))

; one derivation, checked at the receiver's question
!(bind! &p (theory:article (readout-cover:derive current &fire 20000)))
!(bind! &q (theory:article (readout-cover:derive current &either 20000)))
!(Renamed (readout-cover:replay current (quote (entailed (fn c (At c Fire)))) &p 20000))
!(Another (readout-cover:replay current &odd &p 20000))

; a sender whose theory trusts every report
!(bind! &t (theory:article (readout-cover:derive trusting &odd 20000)))
!(Sender (readout-cover:replay trusting &odd &t 20000))
!(Receiver (readout-cover:receive current &odd &t 20000))

; a new report in which route b no longer gives fire
!(AfterFire (readout-cover:receive revised &fire &p 20000))
!(AfterEither (readout-cover:receive revised &either &q 20000))
!(Rebuilt (readout-cover:receive revised &either &p 20000))

; unfinished and malformed questions are not refusals
!(NoBudget (readout-cover:check current &fire 0))
!(SmallBudget (readout-cover:check current &fire 2))
!(Open (readout-cover:check current (quote (entailed (fn b (At b $x)))) 20000))
!(Unknown (readout-cover:check current (quote (certain (fn b (At b Fire)))) 20000))
!(NoReport (readout-cover:check lost &fire 20000))
!(NoReportReceive (readout-cover:receive lost &fire &p 20000))
!(NotAnArticle (readout-cover:replay current &fire fire 20000))
!(BrokenArticle (readout-cover:replay current &fire (derivation 0) 20000))
