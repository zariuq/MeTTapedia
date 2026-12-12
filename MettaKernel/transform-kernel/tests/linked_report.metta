; After a run of several articles in one session: what the published claims
; rest on.
;
; Classification: calibration fixture (a report).
;
; Run as the last program of the session.  Every published claim is in the
; reader's record (exported GOAL CLAIM AXIOMS); AXIOMS are the hypotheses of
; the claim, each an assumption no earlier article of the run exported.

(= (report:flatten $lists)
   (case $lists
     ((() ())
      ($_ (let ($head $tail) (decons-atom $lists)
            (op:append $head (report:flatten $tail)))))))

(= (report:print-each $items)
   (case $items
     ((() done)
      ($_ (let ($head $tail) (decons-atom $items)
            (let $_ (println! (assumption $head)) (report:print-each $tail)))))))

!(let $all (collapse (match &ot:X (exported $goal $claim $axioms) $axioms))
   (let $distinct (unique-atom (report:flatten $all))
     (let $_ (println! (linked (published-claims (size-atom $all))
                (without-hypotheses (size-atom (collapse (match &ot:X (exported $goal2 $claim2 ()) $claim2))))
                (distinct-assumptions (size-atom $distinct))))
       (report:print-each $distinct))))
!(println! (boards (accepted (size-atom (t0:accepted))) (rules (size-atom (t0:rules)))))
