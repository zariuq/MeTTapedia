; Only alpha-counts and literal removal are used. A failed search of
; two names does not certify absence. The third probe resumes after both.
(: objects (AbtSignatures
   (AbtNames (SymbolPrefix "?"))
   (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body)))))
!(bind! &proofs (new-space))
(= (uses) (count (reify (match &proofs (P (Abs ?i ?i)) hit))))
(= (try-two)
   (let $before (uses)
     (if (== $before 0) absent
       (let* (($_ (remove-atom &proofs (P (Abs ?x ?x))))
              ($after (uses)))
         (if (< $after $before) found-x
           (let* (($_ (remove-atom &proofs (P (Abs ?y ?y))))
                  ($last (uses)))
             (if (< $last $after) found-y pending)))))))
!(try-two)
!(add-atom &proofs (P (Abs ?x ?x)))
!(add-atom &proofs (P (Abs ?y ?y)))
!(uses)
!(try-two)
!(uses)
!(try-two)
!(uses)
!(add-atom &proofs (P (Abs ?z ?z)))
!(try-two)
!(uses)
!(remove-atom &proofs (P (Abs ?z ?z)))
!(uses)
