;; ============================================================================
;; Binding store Megalodon modules: verification runner
;;
;; Run from the MeTTapedia repository root:
;;   cetta --lang petta megalodon/protocols/bindings/verify_bindings.metta
;;
;; Checks each module against the standard Egal preamble with CeTTa's native
;; Megalodon kernel and audits every verdict: all theorems verified, zero
;; document axioms, zero admitted, zero aby, zero dependent, zero unfinished,
;; zero out of budget. Negative controls claim the earlier narrowing rule kept
;; every reference in the store, and kept the references to a group alike; both
;; must be rejected.
;; ============================================================================

!(import! &self (library megalodon))
!(import! &self (library system))

(= (bindings-verify:preamble) ("megalodon/ramsey36/preamble.mgs"))

(= (bindings-verify:fail $msg)
   (let $_ (println! (BindingsVerifyFailed $msg)) (system:exit 1)))

(= (bindings-verify:check-mg $path $expected_count)
   (let $doc (mg:check-document (bindings-verify:preamble) $path ())
     (case $doc
       (((Megalodon.document $theory $authority verified
            (summary (theorems $nt) (checked $nc) (verified $nv)
                     (admitted 0) (aby 0) (dependent 0)
                     (unfinished 0) (out-of-budget 0)
                     (document-axioms 0) (aby-steps-tried 0) (aby-steps-proved 0))
            $entries)
         (if (and (== $nt $nc) (and (== $nt $nv) (== $nt $expected_count)))
             (let $_ (println! (MegalodonVerified $path (theorems $nv) (document-axioms 0) (admitted 0) (aby 0)))
               $nv)
             (bindings-verify:fail (CountMismatch $path $expected_count $nt $nc $nv))))
        ($other (bindings-verify:fail (DocumentNotVerified $path $other)))))))

;; A document that must not verify.
(= (bindings-verify:rejected $path)
   (case (mg:check-document (bindings-verify:preamble) $path ())
     (((Megalodon.document $theory $authority verified $summary $entries)
       (bindings-verify:fail (NegativeControlVerified $path)))
      ($other (let $_ (println! (NegativeControlRejected $path)) True)))))

!(let* (($n1 (bindings-verify:check-mg "megalodon/protocols/bindings/01_retain_groups.mg" 4))
        ($n2 (bindings-verify:check-mg "megalodon/protocols/bindings/02_removed_groups.mg" 5))
        ($_ (bindings-verify:rejected "megalodon/protocols/bindings/controls/01_old_rule_keeps_the_store.mg"))
        ($_ (bindings-verify:rejected "megalodon/protocols/bindings/controls/02_old_rule_keeps_groups_whole.mg")))
   (println! (BindingsVerificationSuitePass (modules 2) (theorems (+ $n1 $n2)) (document-axioms 0) (admitted 0) (aby 0))))
