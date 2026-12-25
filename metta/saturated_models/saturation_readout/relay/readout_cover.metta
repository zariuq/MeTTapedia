; Relay's own reader of Transform theories, used for the cover judgement of Cover.module.
;
;   !(import! &self readout-cover)
;   !(readout-cover:check current (quote (entailed (fn b (At b Fire)))) 20000)
;
; A question is an ordinary Relay expression with named binders. the theory module resolves the binders, runs the
; judgement and replays an article at the question given here, whoever produced it. The answers are its own:
; (Checked REPORT), (NotDerived REPORT), (Rejected article), (Pending WHY), (Outside WHY); none of the last four
; is a proof of the opposite. theory:request serves only the theories installed with Relay; readout-cover:request
; makes the same checks (a known name, budget, closed input, a declared judgement) for the programs of the client,
; who lists their names in (readout-cover:reports).
!(import! &self theory)

(= (readout-cover:known $report)
   (foldl-atom (readout-cover:reports) False $ok $name (or $ok (== $name $report))))
(= (readout-cover:request $report $claim $budget $action)
   (if (not (readout-cover:known $report)) (Outside report)
     (if (not (theory:budget $budget)) (Outside budget)
       (if (== $budget 0) (Pending budget)
         (if (not (and (theory:closed $claim) (theory:closed $action))) (Outside open)
           (if (theory:question (theory:records (readout-cover:rules $report)) $claim False)
               (theory:dispatch $report $claim $budget $action (readout-cover:rules $report) (theory:goal $claim))
               (Outside judgment)))))))

(= (readout-cover:check $report $claim $budget) (readout-cover:request $report $claim $budget Check))
(= (readout-cover:derive $report $claim $budget)
   (theory:result $report $claim (readout-cover:request $report $claim $budget Discover)))
(= (readout-cover:replay $report $claim $article $budget)
   (readout-cover:request $report $claim $budget (quote (Replay $article))))

; An article that was handed over: reuse it if it replays at the receiver's question under the receiver's report;
; otherwise look for a derivation of one's own and replay that; without one, make no claim and keep both reasons.
(= (readout-cover:receive $report $claim $article $budget)
   (case (readout-cover:replay $report $claim $article $budget)
     (((Checked $r) (Reused $r))
      ($why (case (readout-cover:check $report $claim $budget)
              (((Checked $r) (Rebuilt $r $why))
               ($none (NoClaim $none $why))))))))
