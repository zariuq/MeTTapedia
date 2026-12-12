(= (select-probe) (let $effect (println! (ran first)) kept))
(= (select-probe) (let $effect (println! (ran unused)) not-kept))
!(collapse (once (select-probe)))
