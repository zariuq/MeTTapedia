;; ============================================================================
;; Prompt layout Megalodon modules: verification runner
;;
;; Run from the MeTTapedia repository root:
;;   cetta --lang petta megalodon/protocols/prompt/verify_prompt.metta
;;
;; Checks each module against the standard Egal preamble with CeTTa's native
;; Megalodon kernel and audits every verdict: all theorems verified, zero
;; document axioms, zero admitted, zero aby, zero dependent, zero unfinished,
;; zero out of budget. A negative control claims the earlier layout keeps the
;; message after the transcript when a transcript chunk completes, and must be
;; rejected.
;; ============================================================================

!(import! &self (library megalodon))
!(import! &self (library system))

(= (prompt-verify:preamble) ("megalodon/ramsey36/preamble.mgs"))

(= (prompt-verify:fail $msg)
   (let $_ (println! (PromptVerifyFailed $msg)) (system:exit 1)))

(= (prompt-verify:check-mg $path $expected_count)
   (let $doc (mg:check-document (prompt-verify:preamble) $path ())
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
             (prompt-verify:fail (CountMismatch $path $expected_count $nt $nc $nv))))
        ($other (prompt-verify:fail (DocumentNotVerified $path $other)))))))

;; A document that must not verify.
(= (prompt-verify:rejected $path)
   (case (mg:check-document (prompt-verify:preamble) $path ())
     (((Megalodon.document $theory $authority verified $summary $entries)
       (prompt-verify:fail (NegativeControlVerified $path)))
      ($other (let $_ (println! (NegativeControlRejected $path)) True)))))

!(let* (($n1 (prompt-verify:check-mg "megalodon/protocols/prompt/01_index_split.mg" 47))
        ($_ (prompt-verify:rejected "megalodon/protocols/prompt/controls/01_old_layout_appends.mg")))
   (println! (PromptVerificationSuitePass (modules 1) (theorems $n1) (document-axioms 0) (admitted 0) (aby 0))))
