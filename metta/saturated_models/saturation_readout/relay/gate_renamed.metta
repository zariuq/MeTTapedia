; The shared clocked gate in Relay: 27 observations, budgets 0..4, the revision
; 2 -> 1 -> 3 -> 2 with reuse by replay, a forged result for a changed problem,
; alpha invariance, and the digest of the fixture. Lines start with a tag that
; test_gate_relay.py reads.
;
;   cetta --lang relay --relay-input gate clocked-gate-v1.json gate.metta
!(import! &self readout)
!(import-as! &self gate_data_renamed gate)

(= (gate:rules-at $t) (gate:find-rules $t (gate:rules)))
(= (gate:find-rules $t $rs)
   (if (== $rs ()) None
     (let ($k $list) (car-atom $rs) (if (== $k $t) $list (gate:find-rules $t (cdr-atom $rs))))))
(= (gate:observe $t $i $budget)
   (readout:observe (gate:rules-at $t) (gate:outputs) (index-atom (gate:roots) $i) $budget))
(= (gate:labels $t $budget)
   (map-atom (0 1 2 3 4 5 6 7 8) $i
     (let (Observation $result $checked $reading) (gate:observe $t $i $budget) (readout:label-of $checked))))
(= (gate:budget-label $t $i $b)
   (let (Observation $res $c $r) (gate:observe $t $i $b) ($b (readout:label-of $c))))
(= (gate:result $t $i $b) (let (Observation $res $c $r) (gate:observe $t $i $b) $res))

; the data were read from the fixture given to this session
!(let (Document $digest $size) (document:info &gate) (Source (== $digest (gate:source)) $size))
; 3 x 9 observations
!(Labels 2 (gate:labels 2 100))
!(Labels 1 (gate:labels 1 100))
!(Labels 3 (gate:labels 3 100))
; readings in the clocked theory at reset 2
!(Readings 2 (map-atom (0 1 2 3 4 5 6 7 8) $i (let (Observation $res $c $reading) (gate:observe 2 $i 100) $reading)))
; B(2,6) needs four steps at reset 2
!(Budgets 2 0 (map-atom (0 1 2 3 4) $b (gate:budget-label 2 0 $b)))
; B(2,4) still reaches 8 at reset 1, after one step
!(Budgets 1 2 (map-atom (0 1 2) $b (gate:budget-label 1 2 $b)))
; a budget stop resumes from its state and is replayed from the root
!(let $stop (gate:result 2 0 2)
   (Resumed (readout:label-of (readout:replay (gate:rules-at 2) (gate:outputs) (index-atom (gate:roots) 0)
                                (readout:resume (gate:rules-at 2) (gate:outputs) $stop 5)))))
; revision 2 -> 1 -> 3 -> 2: each old result is replayed under the new rules;
; only what survives is reused, the rest is computed again
(= (gate:revise $from $to $i)
   (case (readout:reuse (gate:rules-at $to) (gate:outputs) (index-atom (gate:roots) $i) (gate:result $from $i 100))
     (((Reused $c) (Reused (readout:label-of $c)))
      ((Recompute $why) (Recomputed (readout:label-of (let (Observation $r $c $x) (gate:observe $to $i 100) $c)))))))
!(Revise 2 1 (map-atom (0 1 2 3 4 5 6 7 8) $i (gate:revise 2 1 $i)))
!(Revise 1 3 (map-atom (0 1 2 3 4 5 6 7 8) $i (gate:revise 1 3 $i)))
!(Revise 3 2 (map-atom (0 1 2 3 4 5 6 7 8) $i (gate:revise 3 2 $i)))
; a result for reset 2 offered as evidence at reset 1
!(Forged (readout:replay (gate:rules-at 1) (gate:outputs) (index-atom (gate:roots) 0) (gate:result 2 0 100)))
; a changed label in a valid path
!(Forged (let (Reached $l $n $p) (gate:result 2 0 100)
           (readout:replay (gate:rules-at 2) (gate:outputs) (index-atom (gate:roots) 0) (Reached one $n $p))))
; a path that starts somewhere else
!(Forged (readout:replay (gate:rules-at 2) (gate:outputs) (index-atom (gate:roots) 1) (gate:result 2 0 100)))
