;; One owner serializes publication. Inputs are finite tuples of ground string
;; message IDs. The allowed addition is one message; the rest of the live
;; context must be retained in order, including repeated messages.
!(import! &self (library megalodon))
!(import! &self (library list))
!(import! &self (library system))

(= (ctx:endomorphism) (Tp.arr (Tp.prop) (Tp.prop)))

;; Each distinct message in this check has a distinct bound function.
;; Empty is variable 0; applying an identifier to the tail prepends it.
(= (ctx:index $ids $id $n)
   (if (== (car-atom $ids) $id) $n (ctx:index (cdr-atom $ids) $id (+ $n 1))))
(= (ctx:word $ids $words $tail)
   (if (== $words ()) $tail
     (let ($head $rest) (decons-atom $words)
       (Tm.app (Tm.db (ctx:index $ids $head 1)) (ctx:word $ids $rest $tail)))))
(= (ctx:abstract $n $claim $proof)
   (if (== $n 0) (Obligation $claim $proof)
     (ctx:abstract (- $n 1) (Tm.all (ctx:endomorphism) $claim)
                             (Pf.termLam (ctx:endomorphism) $proof))))

;; The host derives both sides from the actual live state and the submitted
;; data. The proposal supplies neither the statement nor a theorem handle.
(= (ctx:certify $live $hint $proposed)
   (let* (($ids (list:unique (list:append $live (cons-atom $hint $proposed))))
          ($n (size-atom $ids))
          ($observer (Tm.db (+ $n 1)))
          ($added (Tm.app (Tm.db (ctx:index $ids $hint 1)) (Tm.db 0)))
          ($old-plus-hint (Tm.app $observer (ctx:word $ids $live $added)))
          ($new (Tm.app $observer (ctx:word $ids $proposed (Tm.db 0))))
          ((Obligation $statement $witness)
             (ctx:abstract (+ $n 1) (Tm.all (Tp.prop) (Tm.imp $old-plus-hint $new))
               (Pf.termLam (Tp.prop) (Pf.proofLam $old-plus-hint (Pf.hyp 0)))))
          ($theory (index-atom (mg:new-theory custom) 1)))
     (case (mg:try-prove $theory "context-append" $statement $witness)
       (((Error $op $reason) False)
        ($theorem (mg:is-valid $theorem))))))

(= (ctx:string-ids $words)
   (if (== (get-metatype $words) Expression)
     (if (== $words ()) True
       (let ($head $tail) (decons-atom $words)
         (if (== (get-type $head) String) (ctx:string-ids $tail) False)))
     False))

(= (ctx:submit $store $seen $hint $proposed)
   (let (Context $now $live) (get-state $store)
     (if (== $seen $now)
       (if (and (== (get-type $hint) String) (ctx:string-ids $proposed))
         (if (ctx:certify $live $hint $proposed)
           (let $_ (change-state! $store (Context (+ $now 1) $proposed)) Published)
           ProofRefused)
         Malformed)
       Stale)))

(= (ctx:expect $label $actual $expected)
   (if (== $actual $expected) (println! (Pass $label))
       (let $_ (println! (Fail $label $actual $expected)) (system:exit 1))))

!(bind! &inbox (new-state (Context 0 ("goal" "evidence" "evidence"))))
!(ctx:expect malformed-record (ctx:submit &inbox 0 "index" broken) Malformed)
!(ctx:expect malformed-id (ctx:submit &inbox 0 "index" ("goal" 42 "index")) Malformed)
!(ctx:expect truncated (ctx:submit &inbox 0 "index" ("goal" "evidence" "index")) ProofRefused)
!(ctx:expect reordered (ctx:submit &inbox 0 "index" ("evidence" "goal" "evidence" "index")) ProofRefused)
!(ctx:expect wrong-hint (ctx:submit &inbox 0 "index" ("goal" "evidence" "evidence" "other")) ProofRefused)
!(ctx:expect unchanged (get-state &inbox) (Context 0 ("goal" "evidence" "evidence")))
!(ctx:expect appended (ctx:submit &inbox 0 "index" ("goal" "evidence" "evidence" "index")) Published)
!(ctx:expect stale (ctx:submit &inbox 0 "second" ("goal" "evidence" "evidence" "index" "second")) Stale)
!(ctx:expect foreground-context (get-state &inbox) (Context 1 ("goal" "evidence" "evidence" "index")))
!(ctx:expect refreshed (ctx:submit &inbox 1 "second" ("goal" "evidence" "evidence" "index" "second")) Published)
!(ctx:expect final-context (get-state &inbox) (Context 2 ("goal" "evidence" "evidence" "index" "second")))

!(bind! &empty-inbox (new-state (Context 0 ())))
!(ctx:expect empty-prefix (ctx:submit &empty-inbox 0 "λ" ("λ")) Published)
!(ctx:expect repeated-unicode (ctx:submit &empty-inbox 1 "λ" ("λ" "λ")) Published)
