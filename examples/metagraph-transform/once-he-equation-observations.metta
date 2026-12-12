; The inner call is under full demand; the outer choice is not.
(= (inner-prefix)
   (let $effect (println! (ran inner-left)) left))
(= (inner-prefix)
   (let $effect (println! (ran inner-right)) right))
(= (outer-prefix)
   (let $answers (collapse (inner-prefix))
     (let $effect (println! (ran outer-first $answers)) $answers)))
(= (outer-prefix)
   (let $effect (println! (ran outer-unused)) never))
!(collapse (once (outer-prefix)))

; Keep the actual caller binding from the selected occurrence.
(= (open-prefix left)
   (let $effect (println! (ran open-left)) reported))
(= (open-prefix right)
   (let $effect (println! (ran open-right)) reported))
!(collapse (let $value (once (open-prefix $side)) (received $side $value)))

; An answerless occurrence has already paid for its effect.
(= (blank-prefix)
   (let $effect (println! (ran blank)) (superpose ())))
(= (blank-prefix)
   (let $effect (println! (ran after-blank)) recovered))
(= (blank-prefix)
   (let $effect (println! (ran blank-unused)) never))
!(collapse (once (blank-prefix)))

; Actual state is observed independently of the returned value.
!(bind! &prefix-state (new-state idle))
(= (write-prefix) (let $effect (change-state! &prefix-state reached) same-answer))
(= (write-prefix) (let $effect (change-state! &prefix-state unused) same-answer))
!(collapse (once (write-prefix)))
!(get-state &prefix-state)
