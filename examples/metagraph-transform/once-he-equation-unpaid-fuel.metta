(= (keep-running) (keep-running))
(= (limited-choice) (let $effect (println! (ran winning)) kept))
(= (limited-choice) (let $effect (println! (ran unpaid)) (keep-running)))
!(collapse (once (limited-choice)))
