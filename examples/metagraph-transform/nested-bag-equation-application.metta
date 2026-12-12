!(import! &self part)
!(bind! &contents (new-space))
!(bind! &clauses (new-space))
!(add-atom &contents (scene (bag (slot left) (slot right) (slot right)) (spare intact)))

!(add-atom &clauses (= (enter-slot left) (let $ignored (println! (entered left)) left-answer)))
!(add-atom &clauses (= (enter-slot right) (let $ignored (println! (entered right)) right-answer)))
!(add-atom &clauses (= (enter-slot right) (let $ignored (println! (entered right)) right-answer)))
(= (enter-first $s)
   (match $s (scene $members $sibling)
      (let (slot $name) (part:at $members (1)) (eval (enter-slot $name) &clauses))))
(= (exchange-front $s)
   (transform $s
      (take (part:match (bag (slot left) (slot right) $last)))
      (bag (slot right) (slot left) $last)))

!(collapse (enter-first &contents))
!(collapse (transform &contents (read (part:match (slot right) $at)) $at))
!(collapse (exchange-front &contents))
!(collapse (enter-first &contents))
!(collapse (transform &contents (read (part:match (slot right) $at)) $at))
; The old arrangement no longer matches even though the same members exist.
!(collapse (exchange-front &contents))
!(collapse (get-atoms &contents))

; Write the obsolete slot literally. The original left slot is now at (1 2).
!(collapse (transform &contents
   (take (part:match (bag (slot right) $moved $last)))
   (bag (slot replaced) $moved $last)))
!(collapse (transform &contents (read (part:match (slot left) $at)) $at))

; A permutation of equal values has no visible evidence of its lineage.
!(bind! &copies (new-space))
!(add-atom &copies (scene (bag (slot same) (slot same)) (spare intact)))
!(collapse (transform &copies
   (take (part:match (bag $first $second)))
   (bag $second $first)))
!(collapse (transform &copies (read (part:match (slot same) $at)) $at))
