; The derivation graph of one claim: its atoms, and how much they share.
;
; Classification: calibration fixture (a report; it decides nothing).
;
; Run after a session that kept derivations ((t0:keep-derivations true)).
; (graph:report CLAIM) prints, for the claim named CLAIM:
;
;   the theorem atoms (theorem CLAIM KEY JUDGMENT) and the distinct judgments;
;   the derivation atoms (derivation CLAIM KEY RULE KIDS), one a firing;
;   the citations of derived theorems by later firings, the distinct
;   theorems cited, how many are cited more than once, and the most
;   citations of one; the same for cited terms and hypotheses;
;   the firings of each rule.

(= (graph:kids $chain)
   (case $chain
     ((no-kid ())
      ((kid $k $rest) (let $more (graph:kids $rest) (cons-atom $k $more))))))

(= (graph:all-kids $chains)
   (case $chains
     ((() ())
      ($_ (let ($chain $rest) (decons-atom $chains)
            (op:append (graph:kids $chain) (graph:all-kids $rest)))))))

; A child is a node (a number), (hyp I) or (term I).
(= (graph:kind $k) (if (== (op:sort $k) number) node (car-atom $k)))

(= (graph:select $kind $kids)
   (case $kids
     ((() ())
      ($_ (let ($k $rest) (decons-atom $kids)
            (let $more (graph:select $kind $rest)
              (if (== (graph:kind $k) $kind) (cons-atom $k $more) $more)))))))

(= (graph:count $x $list)
   (case $list
     ((() 0)
      ($_ (let ($head $tail) (decons-atom $list)
            (let $n (graph:count $x $tail) (if (== $x $head) (+ $n 1) $n)))))))

(= (graph:counts $distinct $all)
   (case $distinct
     ((() ())
      ($_ (let ($x $rest) (decons-atom $distinct)
            (let $n (graph:count $x $all)
              (let $more (graph:counts $rest $all) (cons-atom $n $more))))))))

(= (graph:more-than-once $counts)
   (case $counts
     ((() 0)
      ($_ (let ($n $rest) (decons-atom $counts)
            (let $more (graph:more-than-once $rest) (if (> $n 1) (+ $more 1) $more)))))))

(= (graph:largest $counts)
   (case $counts
     ((() 0)
      ($_ (let ($n $rest) (decons-atom $counts)
            (let $best (graph:largest $rest) (if (> $n $best) $n $best)))))))

(= (graph:sharing $kind $all)
   (let $cited (graph:select $kind $all)
     (let $distinct (unique-atom $cited)
       (let $counts (graph:counts $distinct $cited)
         (citations $kind (size-atom $cited) (distinct (size-atom $distinct))
           (cited-more-than-once (graph:more-than-once $counts))
           (most-citations-of-one (graph:largest $counts)))))))

(= (graph:by-rule $distinct $rules)
   (case $distinct
     ((() ())
      ($_ (let ($rule $rest) (decons-atom $distinct)
            (let $n (graph:count $rule $rules)
              (let $more (graph:by-rule $rest $rules)
                (let $entry (op:list2 $rule $n) (cons-atom $entry $more)))))))))

(= (graph:report $claim)
   (let $judgments (collapse (match &t0:D (theorem $claim $key $j) $j))
     (let $chains (collapse (match &t0:D (derivation $claim $key2 $rule2 $kids) $kids))
       (let $rules (collapse (match &t0:D (derivation $claim $key3 $rule3 $kids3) $rule3))
         (let $all (graph:all-kids $chains)
           (let $_ (println! (claim $claim (accepted (t0:is-accepted $claim))))
             (let $_ (println! (theorem-atoms (size-atom $judgments)))
               (let $_ (println! (distinct-judgments (size-atom (unique-atom $judgments))))
                 (let $_ (println! (derivation-atoms (size-atom $chains)))
                   (let $_ (println! (graph:sharing node $all))
                     (let $_ (println! (graph:sharing term $all))
                       (let $_ (println! (graph:sharing hyp $all))
                         (println! (firings-by-rule (graph:by-rule (unique-atom $rules) $rules)))))))))))))))
