!(import! &self part)
!(bind! &contents (new-space))
!(add-atom &contents (scene (bag (slot right) (slot left) (slot right)) (spare intact)))

(= (first-token $s)
   (match $s (scene $members $sibling)
      (let (slot $name) (part:at $members (1)) $name)))
(= (invoke-first $s) (let $name (first-token $s) (enter-slot $name)))
(= (put-left-first)
   (transform &contents
      (take (part:match (bag (slot right) (slot left) $last)))
      (bag (slot left) (slot right) $last)))
(= (put-right-first)
   (transform &contents
      (take (part:match (bag (slot left) (slot right) $last)))
      (bag (slot right) (slot left) $last)))

(= (enter-slot right)
   (let $change (collapse (put-left-first))
      (let $effect (println! (ran first-right)) first-right)))
(= (enter-slot right)
   (let $current (first-token &contents)
      (let $effect (println! (ran second-right $current)) (second-right $current))))
(= (enter-slot left)
   (let $effect (println! (ran fresh-left)) fresh-left))

; The pending right alternative keeps the call's original argument but
; its body can read the reached first token after the edit.
!(collapse (invoke-first &contents))
!(collapse (get-atoms &contents))
!(collapse (invoke-first &contents))

; Repeat with a consumer that stops after the first answer.
!(collapse (put-right-first))
!(collapse (once (invoke-first &contents)))
!(collapse (get-atoms &contents))
!(collapse (invoke-first &contents))
