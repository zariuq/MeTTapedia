; Relay can add evidence to the same space after it has settled.
; Follow only a unique response. For one revision with an inert reply,
; N slots allow one update and at most N - 1 exchanges.
(= (follow $rules $state $steps $limit)
   (case (transform:step $rules "" $state)
     ((($profile (stepped (successors 0) (finished true)))
       (if (== $steps 0) (NoRevision $state) (Settled $steps $state)))
      (($profile $next (stepped (successors 1) (finished true)))
       (if (< $steps $limit)
           (follow $rules (cdr-atom $next) (+ $steps 1) $limit)
           (LimitReached $steps $state)))
      ($report (Unresolved $report)))))

(= (disturb $rules $event)
   (case (transform:outcomes $rules "")
     ((($profile $result (explored (states $n) (work $w) (finished true) (cycle false)))
       (let* (($state (cdr-atom $result))
              ($space (index-atom $event 1))
              ($slots (foldl-atom $state 0 $count $row
                       (case $row (((at $name $i $item)
                                    (if (== $space $name) (+ $count 1) $count))
                                   ($other $count))))))
         (follow $rules (cons-atom $event $state) 0 $slots)))
      ($report (Unresolved $report)))))

!(disturb (document:text &ranking)
   (quote (revise watch (goal water) 9 (old. (@ (changed (goal water) old))))))
