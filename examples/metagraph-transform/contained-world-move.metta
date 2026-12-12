!(import! &self part)
!(bind! &dock (new-space))
!(add-atom &dock
   (enclosing (bag (named-world a (bag message))
                   (named-world b (bag)) (named-world b (bag))
                   (named-world a (bag spare)))
              (named-world b (bag))))
; A specialized instance of the compound move. Match the whole
; collection once, carry the selected value, and rebuild it once.
(= (enter-dock $space)
   (transform $space
      (take (part:match (bag (named-world a $cargo)
                            (named-world b (bag)) $same $later)))
      (bag (named-world b (bag (named-world a $cargo))) $same $later)))
!(collapse (enter-dock &dock))
!(collapse (get-atoms &dock))

; Move the selected world out of its receiver into the old front
; position. The second entry starts from the actual returned store.
!(collapse
   (transform &dock
      (take (part:match (bag (named-world b (bag (named-world a $cargo))) $same $later)))
      (bag (named-world a $cargo) (named-world b (bag)) $same $later)))
!(collapse (get-atoms &dock))
!(collapse (enter-dock &dock))
!(collapse (get-atoms &dock))
; Dropping that world consumes its whole occurrence in the receiver.
!(collapse
   (transform &dock (take (part:match (bag (named-world a (bag message))))) (bag)))
!(collapse (get-atoms &dock))

; Two independent puts at an ancestor and its descendant are not the
; compound operation; there is no state with only one change applied.
!(bind! &overlap (new-space))
!(add-atom &overlap (enclosing (bag (mover (parcel)) (receiver (slots)))))
!(collapse (transform &overlap
   (, (take (part:match (bag (mover $cargo) (receiver (slots)))))
      (take (part:match (receiver (slots)))))
   (, (bag (receiver (slots (mover $cargo)))) (receiver (slots (mover $cargo))))))
!(collapse (get-atoms &overlap))
