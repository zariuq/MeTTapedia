(= (select-after-error) (let $effect (println! (ran error-prefix)) (/ 1 0)))
(= (select-after-error) (let $effect (println! (ran success)) recovered))
(= (select-after-error) (let $effect (println! (ran unused)) not-kept))
!(collapse (once (select-after-error)))

; In an all-error call the first error is returned only after exhaustion.
(= (select-without-success) (let $effect (println! (ran first-error)) (/ 17 0)))
(= (select-without-success) (let $effect (println! (ran later-error)) (/ 23 0)))
!(collapse (once (select-without-success)))
