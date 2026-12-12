(= (keep-running) (keep-running))
(= (limited-choice) (let $effect (println! (ran provisional)) (/ 3 0)))
(= (limited-choice) (let $effect (println! (ran interrupted)) (keep-running)))
!(collapse (once (limited-choice)))
