; revisable-memory: Opt-in higher-order revisable memory service for Relay.
;
; Reuses `cyclic-mu`, `cyclic-horn`, `cyclic-transfer`, `cyclic-consumer`, and
; `dynamic-behaviour` directly (private imports only; zero `cyclic-producer` imports;
; `&self` untouched; all exported symbols prefixed `revisable-memory:`).
;
; What it offers:
;   1. A service that keeps a rule system, its quotient and evidence for answers. Asked about
;      a question it says whether to Keep the answer, Reread, Resume, Rederive or Decline.
;      Keep means: the evidence was checked just now, for this question. The identifier only
;      says where to look.
;   2. Acts on a question go through act-on-question, which asks the receiver's own service.
;      A verdict that is handed over as a term is a claim and starts nothing.
;   3. Edits: add / remove / restore / replace rules, with cold cross-checks in the tests;
;      withdrawal of access, which can be undone, and erasure, which cannot.
;   4. A packed base-3 code for coarsening side tags, and exact recovery from retained bits
;      and an archive that is asked entry by entry. If the values are not equally likely: a best
;      prefix-free code for their weights, the check of somebody else's code, and exact recovery
;      from tags or first values that were kept and words of different lengths in the archive.
;   5. Evidence packets, written as plain data and checked where they arrive.
;
; What a policy decides: PolicyErasureRequired decides what is kept. The other policies keep
; the same (rules, quotient, evidence) and only decide what to do about a question without a
; valid entry. Choosing what to retain by cost is not implemented here.

!(import! &self pattern)
!(import! &self cyclic-mu)
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)
!(import! &self dynamic-behaviour)

; ------------------------------------------------------------------ list helpers

(= (revisable-memory:mem $x $xs)
   (if (== $xs ()) False
     (if (== (car-atom $xs) $x) True
       (revisable-memory:mem $x (cdr-atom $xs)))))

(= (revisable-memory:remove-one $x $xs)
   (if (== $xs ()) ()
     (if (== (car-atom $xs) $x)
       (cdr-atom $xs)
       (cons-atom (car-atom $xs) (revisable-memory:remove-one $x (cdr-atom $xs))))))

(= (revisable-memory:add-uniq $x $xs)
   (if (revisable-memory:mem $x $xs) $xs (cons-atom $x $xs)))

(= (revisable-memory:replace-item $old $new $xs)
   (if (== $xs ()) ()
     (if (== (car-atom $xs) $old)
       (cons-atom $new (cdr-atom $xs))
       (cons-atom (car-atom $xs) (revisable-memory:replace-item $old $new (cdr-atom $xs))))))

; Entry number $idx, counted from zero: (Some $entry), or None outside the list.
(= (revisable-memory:nth $idx $xs)
   (if (not (and (dynamic-behaviour:natural $idx) (revisable-memory:is-list $xs))) None
     (if (< $idx (size-atom $xs)) (Some (index-atom $xs $idx)) None)))

; The entries of $xs, the last one first, and then $ys.
(= (revisable-memory:reverse-onto $xs $ys)
   (if (== $xs ()) $ys
     (revisable-memory:reverse-onto (cdr-atom $xs) (cons-atom (car-atom $xs) $ys))))

; In what follows the end of the list is asked for first, and by itself: a comparison with
; something that is no number has no answer, and a recursion must not wait for one.
(= (revisable-memory:set-nth $idx $val $xs)
   (if (== $xs ()) ()
     (if (== $idx 0)
       (cons-atom $val (cdr-atom $xs))
       (cons-atom (car-atom $xs) (revisable-memory:set-nth (- $idx 1) $val (cdr-atom $xs))))))

(= (revisable-memory:is-list $xs) (== (get-metatype $xs) Expression))

; ------------------------------------------------------------ describing a verdict

; Say what a verdict claims, whoever wrote it. Nothing is checked here, and nothing may be
; done on the strength of the answer. Told apart are, among others:
;   EpistemicFalse         false in the one system that was evaluated
;   EpistemicNotEntailed   some model of the theory does not satisfy the query; others may
;   EpistemicIndependent   some model satisfies the query and some model does not
;   EpistemicIncomplete, EpistemicMissingSupport, EpistemicOutsideScope, EpistemicInconsistent
(= (revisable-memory:classify-verdict $v)
   (if (not (pattern:closed $v))
     (EpistemicRefused (if (== (get-metatype $v) Variable) VerdictIsAVariable $v))
     (case $v
       (((VerifiedSuccess $tag $a $b)        (EpistemicCertified $tag $a $b))
        ((VerifiedSuccess $tag $a $b $c)     (EpistemicCertified $tag $a $b $c))
        ((EvalAnswer True $q)                (EpistemicTrueOnQuotient $q))
        ((EvalAnswer False $q)               (EpistemicFalse $q))
        ((CheckedDisproof $tag $q $n)        (EpistemicFalse $tag $q))
        ((CheckedCountermodel QueryNotEntailed $q $a $b) (EpistemicNotEntailed QueryNotEntailed $q))
        ((CheckedCountermodel $tag $q $a $b) (EpistemicFalse $tag $q))
        ((Split $tag $q $a $b $c)            (EpistemicIndependent $tag $q))
        ((Split $tag $q $a)                  (EpistemicIndependent $tag $q))
        ((PartialGraph $hs $rt $ns)          (EpistemicIncomplete $hs $rt $ns))
        ((InconsistentAssumptions $tag $q $n) (EpistemicInconsistent $tag $q $n))
        ((VacuousAssumptions NoBranchShownRealized $q) (EpistemicIncomplete NoBranchShownRealized $q))
        ((VacuousAssumptions $tag $q)        (EpistemicOutsideScope $tag $q))
        ((Refused OutsideRepresentedDomain $s $k) (EpistemicOutsideScope OutsideRepresentedDomain $s $k))
        ((Refused UnobservedLabel $l)        (EpistemicOutsideScope UnobservedLabel $l))
        ((Refused UnknownAction $l)          (EpistemicOutsideScope UnknownAction $l))
        ((Refused HigherOrderPredicateSplitsClass $q $p1 $p2)
           (EpistemicOutsideScope HigherOrderPredicateSplitsClass $q $p1 $p2))
        ((Refused DepthBoundExceeded $s $b)  (EpistemicIncomplete DepthBoundExceeded $s $b))
        ((Refused LossyQuotientCannotSplitSourceAbsent $w)
           (EpistemicMissingSupport SourceAbsent $w))
        ((Refused LossyQuotientCannotExtendSourceAbsent)
           (EpistemicMissingSupport SourceAbsent Extend))
        ((Refused LossyQuotientCannotReviseRulesSourceAbsent)
           (EpistemicMissingSupport SourceAbsent ReviseRules))
        ((Refused ProofAbsentOrInvalidated $qid)
           (EpistemicMissingSupport ProofInvalidated $qid))
        ((Refused IncompleteDTASignature $w $d)
           (EpistemicIncomplete IncompleteDTASignature $w $d))
        ((ProvisionalEstimate $vec $t)
           (EpistemicProvisionalNotProof $vec $t))
        ($other (EpistemicRefused $other))))))

; A verdict that is handed over licenses nothing: not a provisional estimate, not a tag that
; somebody wrote, and not the copy of a checked answer either. See act-on-question.
(= (revisable-memory:certify-safety-action $ev)
   (case (revisable-memory:classify-verdict $ev)
     (((EpistemicCertified $tag $a $b) (Decline ClaimIsNotEvidence $tag $a $b))
      ((EpistemicCertified $tag $a $b $c) (Decline ClaimIsNotEvidence $tag $a $b $c))
      ((EpistemicProvisionalNotProof $vec $t)
         (Decline RefusedProvisionalCannotCertify $vec $t))
      ($other (Decline NotCertified $other)))))

; ---------------------------------- first-class replacement policies & service state

; A policy name may be written as NAME or (NAME). Anything else is refused: a mistyped erasure
; policy must not become a service that keeps everything.
(= (revisable-memory:read-policy $p)
   (if (not (pattern:closed $p)) (Refused UnknownPolicy NotClosed)
     (case $p
       ((PolicyAlwaysRetain (Policy PolicyAlwaysRetain))
        ((PolicyAlwaysRetain) (Policy PolicyAlwaysRetain))
        (PolicyColdRecompute (Policy PolicyColdRecompute))
        ((PolicyColdRecompute) (Policy PolicyColdRecompute))
        (PolicyErasureRequired (Policy PolicyErasureRequired))
        ((PolicyErasureRequired) (Policy PolicyErasureRequired))
        ((PolicyOnlineRentBuy $B)
          (if (dynamic-behaviour:natural $B) (Policy (PolicyOnlineRentBuy $B))
            (Refused UnknownPolicy (PolicyOnlineRentBuy $B))))
        ($other (Refused UnknownPolicy $other))))))

; ServiceState:
;   (RevService $policy $handle $source-access $archive-rules $withdrawals $stats)
;     $policy        : PolicyAlwaysRetain | PolicyColdRecompute | (PolicyOnlineRentBuy $B)
;                    | PolicyErasureRequired
;     $handle        : dynamic-behaviour ModelHandle
;     $source-access : SourceAvailable | SourceRevoked | SourceErasedByPolicy
;     $archive-rules : the rules, also while access is revoked; () once they were erased
;     $withdrawals   : count of withdrawals processed so far (for online rent-or-buy!)
;     $stats         : (CostStats $classes $source-reads $edits $checks $invalidated $reused)
;                      counts, not bits and not time: the most classes a quotient of this
;                      service has had; how often the rules were read; rule edits; proof
;                      graphs checked by certification and edits; entries dropped and entries
;                      carried over by edits. Checks on use are not counted, for
;                      choose-consumer-action returns no new service.

(= (revisable-memory:make-service $policy $rules $seeds $bound $obs-env $labels)
   (case (revisable-memory:read-policy $policy)
     (((Policy $p)
        (case (dynamic-behaviour:make-rules-handle $rules $seeds $bound $obs-env $labels)
          (((OkHandle $h $n)
             (let $svc (RevService $p $h SourceAvailable $rules 0 (CostStats $n 1 0 0 0 0))
               (OkService
                 (if (== $p PolicyErasureRequired) (revisable-memory:erase-private-source $svc) $svc)
                 $n)))
           ($bad $bad))))
      ($bad $bad))))

(= (revisable-memory:service-handle (RevService $p $h $sa $ar $w $st)) $h)
(= (revisable-memory:service-policy (RevService $p $h $sa $ar $w $st)) $p)
(= (revisable-memory:service-access (RevService $p $h $sa $ar $w $st)) $sa)
(= (revisable-memory:service-stats  (RevService $p $h $sa $ar $w $st)) $st)

; How many leaves the term of a service has. This is the size of what is held in this
; representation; it is neither a number of bits nor a lower bound for any other one.
(= (revisable-memory:leaves $cut)
   (case (scope:view $cut)
     (((Children $parts) (foldl-atom $parts 0 $n $part (+ $n (revisable-memory:leaves $part))))
      ($leaf 1))))
(= (revisable-memory:held-atoms $svc) (revisable-memory:leaves (Contextual 0 $svc)))

; Erase the source for good. What stays is what dynamic-behaviour:erase-source leaves: labels,
; seeds with the words of their runs, and finished answers about seeds. The rules, the
; observers and the history of the counters go. Two rule systems that show the same to the
; declared labels on the declared seeds leave equal services.
; This concerns the service that is returned. Older values of the service, packets that were
; exported, and what a client keeps are copies elsewhere, and nothing is said about them, or
; about the memory cells of this machine.
(= (revisable-memory:erase-private-source (RevService $p $h $sa $ar $w $st))
   (let $h1 (dynamic-behaviour:erase-source $h)
     (RevService PolicyErasureRequired $h1 SourceErasedByPolicy () 0
       (CostStats (dynamic-behaviour:quotient-size $h1) 0 0 0 0 0))))

; Temporary permission revocation & restoration (refused if physically erased by policy!).
; A revoked service still holds the rules, in $archive-rules, and does not read them.
(= (revisable-memory:revoke-source (RevService $p $h $sa $ar $w $st))
   (if (== $sa SourceErasedByPolicy)
     (RevService $p $h $sa $ar $w $st)
     (RevService $p (dynamic-behaviour:drop-source $h) SourceRevoked $ar $w $st)))

; Access is back. The service starts from the rules again; answers have to be found anew.
(= (revisable-memory:restore-source
     (RevService $p $h $sa $ar $w (CostStats $cl $rd $up $ck $inv $reu)) $seeds $bound $obs-env $labels)
   (if (== $sa SourceErasedByPolicy)
     (Refused CannotRestoreErasedPrivateSource)
     (case (dynamic-behaviour:make-rules-handle $ar $seeds $bound $obs-env $labels)
       (((OkHandle $h2 $n2)
          (OkService
            (RevService $p $h2 SourceAvailable $ar $w
              (CostStats (if (> $n2 $cl) $n2 $cl) (+ $rd 1) $up $ck $inv $reu))
            $n2))
        ($bad $bad)))))

; ---------------------------------------- asking the service about a question

; What to do about a question that has no valid entry.
(= (revisable-memory:on-miss $pol $w $qid $why)
   (case $pol
     ((PolicyColdRecompute (Choose Reread $qid PolicyColdRecompute))
      ((PolicyOnlineRentBuy $B)
        (if (< $w $B)
          (Choose Reread $qid (OnlineRentStep $w $B))
          (Choose Rederive $qid (OnlineBuyStep $w $B))))
      ($other (Choose Rederive $qid $why)))))

; Policy-driven consumer decision for the question ($phi, $start), looked up under $qid:
;   (Choose Keep $qid $verdict $basis)   checked just now. $basis is CurrentSource, or
;                                        RetainedSummary if the source cannot be read: then
;                                        the answer is for the source as it was last read
;   (Choose Resume $qid $partial)        a graph for this question, with holes
;   (Choose Reread ...), (Choose Rederive ...)   there is a source to go back to
;   (Choose Decline ...)                 there is none
; An entry about another question is no entry for this one.
(= (revisable-memory:choose-consumer-action
     (RevService $pol $h $sa $ar $w $st) $qid $phi $start)
   (if (not (dynamic-behaviour:state-covered $h $start))
     (if (== $sa SourceAvailable)
       (Choose Reread $start OutsideRepresentedDomain)
       (Choose Decline (EpistemicOutsideScope OutsideRepresentedDomain $start $sa)))
     (case (dynamic-behaviour:settle $h $qid $phi $start)
       (((Settled $v $basis) (Choose Keep $qid $v $basis))
        ((Unfinished $v) (Choose Resume $qid $v))
        ((Unsettled $why $detail)
          (if (== $sa SourceAvailable)
            (case $why
              ((NoEntry (revisable-memory:on-miss $pol $w $qid CacheMiss))
               (OtherQuestion (revisable-memory:on-miss $pol $w $qid OtherQuestionStored))
               ($broken (Choose Rederive $qid $broken))))
            (Choose Decline (EpistemicMissingSupport
              (case $why
                ((NoEntry ProofInvalidated)
                 (OtherQuestion OtherQuestionStored)
                 ($broken $broken)))
              $qid))))))))

; Act on a question. The receiver gives its own service, the question it has in mind, and the
; act as a function of the question. The function is applied only if the evidence passes now,
; for this question and everything it needs, on a source that can be read now. So nobody has
; to be believed: not an identifier, not a verdict, not a packet.
; A proved premise is not a permission. Whoever owns the act decides who may pass it here.
(= (revisable-memory:act-on-question (RevService $pol $h $sa $ar $w $st) $qid $phi $start $act)
   (case (dynamic-behaviour:settle $h $qid $phi $start)
     (((Settled $v $basis)
        (if (and (== $sa SourceAvailable) (== $basis CurrentSource))
          (let $question (Question $phi $start)
            (Acted $question (App $act $question)))
          (Decline SourceCannotBeRead $sa $v)))
      ((Unfinished $v) (Decline NotCertified (revisable-memory:classify-verdict $v)))
      ((Unsettled $why $detail) (Decline NotCertified (EpistemicMissingSupport $why $qid))))))

(= (revisable-memory:certify-on-service
     (RevService $pol $h $sa $ar $w (CostStats $cl $rd $up $ck $inv $reu))
     $qid $phi $start $pgraph $deps)
   (case (dynamic-behaviour:certify-query $h $qid $phi $start $pgraph $deps)
     (((QueryResult $v $h2)
        (ServiceQueryResult $v
          (RevService $pol $h2 $sa $ar $w
            (CostStats $cl (if (== $sa SourceAvailable) (+ $rd 1) $rd) $up (+ $ck 1) $inv $reu))))
      ($bad $bad))))

; Go on with a suspended graph, if it is a graph for this question and still fits the source.
(= (revisable-memory:resume-on-service
     (RevService $pol $h $sa $ar $w (CostStats $cl $rd $up $ck $inv $reu))
     $qid $phi $start $hpos $add-act $add-ch $add-bl $new-holes)
   (case (dynamic-behaviour:settle $h $qid $phi $start)
     (((Unfinished $v)
        (case (dynamic-behaviour:resume-budget $h $qid $hpos $add-act $add-ch $add-bl $new-holes)
          (((BudgetResumed $id $v1 $h1)
             (ServiceQueryResult $v1
               (RevService $pol $h1 $sa $ar $w (CostStats $cl $rd $up (+ $ck 1) $inv $reu))))
           ($bad $bad))))
      ((Settled $v $basis) (Refused CannotResumeNonPartialQuery $qid))
      ((Unsettled $why $detail) (Refused $why $detail)))))

; ------------------------------------- incremental rule edits (add/remove/restore/replace)

(= (revisable-memory:apply-rule-edit
     (RevService $pol $h $sa $ar $w (CostStats $cl $rd $up $ck $inv $reu))
     $new-rules $is-withdrawal)
   (if (not (== $sa SourceAvailable))
     (Refused CannotEditWithoutSourceAccess $sa)
     (case (dynamic-behaviour:change-rules $h $new-rules)
       (((HandleUpdated $kind ($n0 -> $n1) (Reused $rids) (Invalidated $iids) $spl $h2)
          (let* (($w2 (if $is-withdrawal (+ $w 1) $w))
                 ($dropped (size-atom $iids))
                 ($carried (size-atom $rids))
                 ($st2 (CostStats (if (> $n1 $cl) $n1 $cl) (+ $rd 1) (+ $up 1)
                         (+ $ck (+ $carried $dropped)) (+ $inv $dropped) (+ $reu $carried))))
            (ServiceUpdated $kind ($n0 -> $n1) (Reused $rids) (Invalidated $iids)
              (RevService $pol $h2 SourceAvailable $new-rules $w2 $st2))))
        ($bad $bad)))))

; The first rule that matches fires, so the order of the rules counts. A rule that is added or
; restored comes first, also if it stood elsewhere before it was removed.
(= (revisable-memory:add-rule $svc $rule)
   (case $svc
     (((RevService $pol $h $sa $ar $w $st)
        (revisable-memory:apply-rule-edit $svc (revisable-memory:add-uniq $rule $ar) False)))))

; To withdraw a rule that is not there is a mistake of the caller, not a withdrawal.
(= (revisable-memory:edit-present-rule $svc $rule $new-rules)
   (case $svc
     (((RevService $pol $h $sa $ar $w $st)
        (if (or (not (== $sa SourceAvailable)) (revisable-memory:mem $rule $ar))
          (revisable-memory:apply-rule-edit $svc $new-rules True)
          (Refused NoSuchRule $rule))))))

(= (revisable-memory:remove-rule $svc $rule)
   (case $svc
     (((RevService $pol $h $sa $ar $w $st)
        (revisable-memory:edit-present-rule $svc $rule (revisable-memory:remove-one $rule $ar))))))

(= (revisable-memory:restore-rule $svc $rule)
   (revisable-memory:add-rule $svc $rule))

(= (revisable-memory:replace-rule $svc $old $new)
   (case $svc
     (((RevService $pol $h $sa $ar $w $st)
        (revisable-memory:edit-present-rule $svc $old (revisable-memory:replace-item $old $new $ar))))))

; ---------------------- mutually supporting Horn cycle losing its only base (cascade)

; Retract a named base clause from a cyclic Horn program and report surviving clauses
; vs reusable proof vertices vs invalidated vertices (for mutually supporting cycles,
; dropping the only base clause invalidates ALL cycle vertices transitively!).
(= (revisable-memory:horn-cascade-retract $dta $old-prog $clause $cert)
   (let $new-prog (cyclic-consumer:retract-clause $old-prog $clause)
     (cyclic-consumer:revalidate-horn-local $dta $old-prog $new-prog $cert)))

; ---------------------------- B1: packed base-3 side-tag coder (13 bits vs 16 bits)

; A list of n trits, lowest first, as one number in [0, 3^n). For n = 8 there are 6561 lists,
; so a fixed-length code needs 13 bits, and two bits for each trit need 16. This compares
; numbers of codes. How much memory this runtime takes for a number or a list is another
; matter: a number takes a whole word even if 13 bits would do.
; Every function refuses what is no trit and no code: 3 + 3*1 would be the code of (0 2) too.
(= (revisable-memory:is-trit $t) (or (== $t 0) (or (== $t 1) (== $t 2))))

; Costs n multiplications by 3 and n additions, on numbers of up to 1.6 n bits.
(= (revisable-memory:pack-trits $trits)
   (if (== $trits ()) 0
     (if (not (revisable-memory:is-list $trits)) (Refused NotATritList $trits)
       (let $t (car-atom $trits)
         (if (not (revisable-memory:is-trit $t)) (Refused NotATrit $t)
           (case (revisable-memory:pack-trits (cdr-atom $trits))
             (((Refused $why $what) (Refused $why $what))
              ($rest (+ $t (* 3 $rest))))))))))

; Costs one power and n divisions by 3 with remainder, on numbers of up to 1.6 n bits.
(= (revisable-memory:unpack-trits $n $code)
   (if (not (and (dynamic-behaviour:natural $n) (dynamic-behaviour:natural $code)))
     (Refused NotAPackedCode $n $code)
     (if (>= $code (revisable-memory:pow3 $n))
       (Refused CodeTooLarge $n $code)
       (revisable-memory:trits-of $n $code))))

(= (revisable-memory:trits-of $n $code)
   (if (== $n 0) ()
     (cons-atom (% $code 3) (revisable-memory:trits-of (- $n 1) (// $code 3)))))

; 3^k by repeated squaring: at most 2 log2(k) + 2 multiplications.
(= (revisable-memory:pow3 $k)
   (if (not (dynamic-behaviour:natural $k)) (Refused NotANatural $k)
     (if (== $k 0) 1
       (let $half (revisable-memory:pow3 (// $k 2))
         (if (== (% $k 2) 0) (* $half $half) (* 3 (* $half $half)))))))

; Change the trit at position $idx from $old-t to $new-t without unpacking. The trit that is
; there is read first and has to be $old-t. Costs a power, two divisions, a multiplication
; and an addition, on numbers of up to 1.6 n bits: fewer operations than unpacking and packing
; (n divisions and n multiplications), but not a constant number of bit operations.
(= (revisable-memory:update-packed-trit $code $idx $old-t $new-t)
   (if (not (and (dynamic-behaviour:natural $code) (dynamic-behaviour:natural $idx)))
     (Refused NotAPackedCode $idx $code)
     (if (not (revisable-memory:is-trit $new-t)) (Refused NotATrit $new-t)
       (let* (($p (revisable-memory:pow3 $idx))
              ($now (% (// $code $p) 3)))
         (if (== $now $old-t)
           (+ $code (* (- $new-t $old-t) $p))
           (Refused OldTritDiffers $idx (Claimed $old-t) (Stored $now)))))))

; ------------------------------------ B2: (b, r) withdrawal-frontier executable engine

; Retain first $b bits of fallback vector $x (discarding the rest from retained state!).
(= (revisable-memory:take-bits $b $xs)
   (if (== $xs ()) ()
     (if (> $b 0)
       (cons-atom (car-atom $xs) (revisable-memory:take-bits (- $b 1) (cdr-atom $xs)))
       ())))

(= (revisable-memory:drop-bits $b $xs)
   (if (== $xs ()) ()
     (if (> $b 0)
       (revisable-memory:drop-bits (- $b 1) (cdr-atom $xs))
       $xs)))

(= (revisable-memory:append-bits $xs $ys)
   (if (== $xs ()) $ys
     (cons-atom (car-atom $xs) (revisable-memory:append-bits (cdr-atom $xs) $ys))))

(= (revisable-memory:is-bit $b) (or (== $b True) (== $b False)))

; (Bits $xs) if $xs is a list of exactly $n Booleans, or a refusal naming $what.
(= (revisable-memory:read-bits $what $n $xs)
   (if (not (revisable-memory:is-list $xs)) (Refused NotAList $what)
     (if (not (== (size-atom $xs) $n))
       (Refused WrongLength $what (Expected $n) (Found (size-atom $xs)))
       (revisable-memory:all-bits $what 0 $xs $xs))))

(= (revisable-memory:all-bits $what $i $rest $xs)
   (if (== $rest ()) (Bits $xs)
     (if (revisable-memory:is-bit (car-atom $rest))
       (revisable-memory:all-bits $what (+ $i 1) (cdr-atom $rest) $xs)
       (Refused NotABit $what $i))))

; An archive that can still be asked is (Archive $name $edition $entries), and what was kept
; of one is (Retained $name $edition $n $bits): its first entries, and how many there are.
; After an edit an archive has another edition. Bits of one edition say nothing about another.
; Name and edition are only words, so the side of the archive also confirms the bits
; themselves: Confirmed, or a refusal. If nothing went wrong with the retained part the reply
; is always Confirmed. Then it tells a reader nothing, and it is not counted as a reply.
(= (revisable-memory:confirm $archive (Retained $name $edition $n $bits))
   (case $archive
     (((Archive $name1 $edition1 $entries)
        (if (not (and (== $name1 $name) (== $edition1 $edition)))
          (Refused OtherArchive (Retained $name $edition) (Archive $name1 $edition1))
          (if (not (and (revisable-memory:is-list $entries) (== (size-atom $entries) $n)))
            (Refused WrongLength Archive (Expected $n))
            (if (== (revisable-memory:take-bits (size-atom $bits) $entries) $bits) Confirmed
              (Refused RetainedPartDiffersFromArchive)))))
      ($other (Refused MalformedArchive $other)))))
(= (revisable-memory:retain-from $archive $b)
   (case $archive
     (((Archive $name $edition $entries)
        (if (not (and (dynamic-behaviour:natural $b) (revisable-memory:is-list $entries)))
          (Refused MalformedArchive $name)
          (let $bits (revisable-memory:take-bits $b $entries)
            (case (revisable-memory:read-bits Retained (size-atom $bits) $bits)
              (((Bits $xs) (Retained $name $edition (size-atom $entries) $xs))
               ($bad $bad))))))
      ($other (Refused MalformedArchive $other)))))

; A reader is a policy for asking an archive. It never sees the archive, only the replies:
;   (Ask $i $next)   ask for entry $i; $next is a function from the reply to a reader
;   (Give $answer)   done
; run-reader gives the replies, writes down every entry that was asked, again if it is asked
; again, and stops the reader when the budget is spent. The budget is a natural number: a word
; would be a budget that never ends.
(= (revisable-memory:run-reader $archive $budget $reader $asked)
   (revisable-memory:run-metered $archive $budget $reader (revisable-memory:reverse-onto $asked ())))
; Here the last entry stands first in $asked, so that no reply has to go through the whole log.
(= (revisable-memory:run-metered $archive $budget $reader $asked)
   (case $reader
     (((Give $answer) (ReadDone $answer (Asked (revisable-memory:reverse-onto $asked ()))))
      ((Ask $i $next)
        (if (dynamic-behaviour:natural $budget)
          (if (== $budget 0) (Refused ReadBudgetSpent (Asked (revisable-memory:reverse-onto $asked ())))
            (case $archive
              (((Archive $name $edition $entries)
                 (if (not (dynamic-behaviour:natural $i)) (Refused NoSuchEntry $i)
                   (case (revisable-memory:nth $i $entries)
                     (((Some $reply)
                        (if (revisable-memory:is-bit $reply)
                          (revisable-memory:run-metered $archive (- $budget 1) (App $next $reply)
                            (cons-atom $i $asked))
                          (Refused NotABit Archive $i)))
                      (None (Refused NoSuchEntry $i))))))
               ($other (Refused MalformedArchive $other)))))
          (Refused BudgetIsNoNatural $budget)))
      ($other (Refused MalformedReader $other)))))

; The reader that asks for the entries $i, ..., $n - 1 and gives them after $got.
(= (revisable-memory:rest-reader $i $n $got)
   (if (>= $i $n) (Give $got)
     (Ask $i (fn reply
       (revisable-memory:rest-reader (+ $i 1) $n
         (revisable-memory:append-bits $got (cons-atom reply ())))))))

; Exact recovery of all entries from what was retained and at most $r replies. Exact means:
; equal to this edition of this archive. If everything was retained there may be NoArchive;
; then the answer is as good as the retained part, for nobody else can confirm it.
(= (revisable-memory:recover-exact $retained $archive $r)
   (case $retained
     (((Retained $name $edition $n $bits)
        (if (not (and (dynamic-behaviour:natural $n)
                      (and (dynamic-behaviour:natural $r) (revisable-memory:is-list $bits))))
          (Refused MalformedRecovery (Sizes $n $r))
          (let $b (size-atom $bits)
            (if (> $b $n) (Refused WrongLength Retained (Expected $n) (Found $b))
              (case (revisable-memory:read-bits Retained $b $bits)
                (((Bits $kept)
                   (if (< (+ $b $r) $n) (Refused InsufficientBitsForExactRecovery $n $b $r)
                     (if (and (== $b $n) (== $archive NoArchive)) (ExactRecovered $kept (BitsUsed $b 0))
                       (case (revisable-memory:confirm $archive $retained)
                         ((Confirmed
                            (case (revisable-memory:run-reader $archive $r
                                    (revisable-memory:rest-reader $b $n $kept) ())
                              (((ReadDone $all (Asked $asked))
                                 (ExactRecovered $all (BitsUsed $b (size-atom $asked))))
                               ($bad $bad))))
                          ($bad $bad))))))
                 ($bad $bad)))))))
      ($other (Refused MalformedRetainedPart $other)))))

; The same for a bare vector $archive-x, of which the first $b entries were retained; the empty
; list stands for an archive that is gone (refuses honestly if b + r < n!).
(= (revisable-memory:withdrawal-recover-exact $n $b $r $retained-prefix $archive-x)
   (if (not (and (dynamic-behaviour:natural $n)
                 (and (dynamic-behaviour:natural $b) (dynamic-behaviour:natural $r))))
     (Refused MalformedRecovery (Sizes $n $b $r))
     (if (< (+ $b $r) $n)
       (Refused InsufficientBitsForExactRecovery $n $b $r)
       (case (revisable-memory:read-bits Retained (if (< $b $n) $b $n) $retained-prefix)
         (((Bits $kept)
            (revisable-memory:recover-exact (Retained Unnamed Unnumbered $n $kept)
              (if (and (>= $b $n) (== $archive-x ())) NoArchive (Archive Unnamed Unnumbered $archive-x)) $r))
          ($bad $bad))))))

; Provisional 1-bit majority approximation for n = 3 (at most t = 1 Hamming error;
; explicitly tagged ProvisionalEstimate so it can NEVER certify a path proof!).
(= (revisable-memory:maj3-bool $a $b $c)
   (or (and $a $b) (or (and $a $c) (and $b $c))))

(= (revisable-memory:withdrawal-approx-n3-maj $b0 $b1 $b2)
   (if (not (and (revisable-memory:is-bit $b0)
                 (and (revisable-memory:is-bit $b1) (revisable-memory:is-bit $b2))))
     (Refused NotABit Majority)
     (let $m (revisable-memory:maj3-bool $b0 $b1 $b2)
       (ProvisionalEstimate (cons-atom $m (cons-atom $m (cons-atom $m ()))) 1))))

; ------------------------------------------------------------ replies of variable length

; If some values come more often than others, words of different lengths save bits. Nobody marks
; the end of a word in an archive, so it has to be known from the word itself. Whoever reads bit
; by bit and stops alone is a binary tree:
;   (Fork $t0 $t1)   one more bit: after False go on with $t0, after True with $t1
;   (Leaf $value)    done
; The bits on the way to a value are its word, and their number is what it costs to read it. No
; word is the beginning of another one: the code is prefix-free. So words stand one after the
; other without marks. Values are data, and only their place makes them values: in
; (Leaf (Leaf x)) the value is (Leaf x).
;
; Weights are given as ((VALUE WEIGHT) ...). A weight says how often a value comes. It is a whole
; number above zero, so that sums are exact; for fractions take a common denominator.

(= (revisable-memory:positive $w) (if (dynamic-behaviour:natural $w) (> $w 0) False))

; (Weighed $forest): one tree (Weighs $weight (Leaf $value)) for each value, the least first.
(= (revisable-memory:read-weights $weights)
   (if (not (pattern:closed $weights)) (Refused NotClosed Weights)
     (if (not (revisable-memory:is-list $weights)) (Refused NotAList Weights)
       (if (== $weights ()) (Refused NoValues Weights)
         (revisable-memory:read-weight $weights () ())))))

(= (revisable-memory:read-weight $rest $values $forest)
   (if (== $rest ()) (Weighed $forest)
     (case (car-atom $rest)
       ((($value $weight)
          (if (not (revisable-memory:positive $weight)) (Refused WeightIsNotPositive $value $weight)
            (if (revisable-memory:mem $value $values) (Refused ValueTwice Weights $value)
              (revisable-memory:read-weight (cdr-atom $rest) (cons-atom $value $values)
                (revisable-memory:insert-weighed (Weighs $weight (Leaf $value)) $forest)))))
        ($other (Refused MalformedWeight $other))))))

(= (revisable-memory:insert-weighed $new $forest)
   (if (== $forest ()) (cons-atom $new ())
     (if (<= (index-atom $new 1) (index-atom (car-atom $forest) 1)) (cons-atom $new $forest)
       (cons-atom (car-atom $forest) (revisable-memory:insert-weighed $new (cdr-atom $forest))))))

; Huffman's rule: join the two least weights on one fork, which weighs as much as both, and go on
; until $k trees are left. A fork is one more bit for everything below it, so the joined weights
; add up to the cost: the bits of each value times its weight. No other $k trees cost less.
(= (revisable-memory:join-least $k $forest $cost)
   (if (<= (size-atom $forest) $k) (Joined $cost $forest)
     (let* (((Weighs $a $s) (car-atom $forest))
            ($others (cdr-atom $forest))
            ((Weighs $b $t) (car-atom $others))
            ($sum (+ $a $b)))
       (revisable-memory:join-least $k
         (revisable-memory:insert-weighed (Weighs $sum (Fork $s $t)) (cdr-atom $others))
         (+ $cost $sum)))))

; A best tree for these weights.
(= (revisable-memory:code $weights)
   (case (revisable-memory:read-weights $weights)
     (((Weighed $forest)
        (let (Joined $cost ((Weighs $sum $tree))) (revisable-memory:join-least 1 $forest 0) $tree))
      ($bad $bad))))

; Often something about each value is kept, a tag, and only the rest is read. Then every tag has
; a tree of its own. Together they are a code with tags: a tree whose values are trees, and whose
; words are the tags. (Leaf $tree) is the case of a single tag, which takes no bits.
; Here the values are divided among at most $s tags so that the least is left to read: Huffman's
; rule stops when $s trees are left. The tags get a best code for the weights of these trees.
(= (revisable-memory:tagged-code $s $weights)
   (if (not (revisable-memory:positive $s)) (Refused NoTags $s)
     (case (revisable-memory:read-weights $weights)
       (((Weighed $forest)
          (let (Joined $cost $trees) (revisable-memory:join-least $s $forest 0)
            (revisable-memory:code
              (map-atom $trees (Weighs $w $tree) (dynamic-behaviour:pair $tree $w)))))
        ($bad $bad)))))

; Go through a tree from right to left. At every leaf $at-leaf is applied to the value, to its
; word, and to what was found so far; it says (Found $more) or refuses.
(= (revisable-memory:walk-code $tree $word $found $at-leaf)
   (case $tree
     (((Fork $t0 $t1)
        (case (revisable-memory:walk-code $t1 (revisable-memory:append-bits $word (cons-atom True ())) $found $at-leaf)
          (((Found $more)
             (revisable-memory:walk-code $t0 (revisable-memory:append-bits $word (cons-atom False ())) $more $at-leaf))
           ($bad $bad))))
      ((Leaf $value) (App (App (App $at-leaf $value) $word) $found))
      ($other (Refused MalformedCode $other)))))

; Read a code with tags, which may come from anybody: (Found (Words $words $k)), with
; (Word $value $tag $rest) for every value, its tag and what is left to read, and with the number
; of tags. Refused are other forms, variables, and a value that stands in two places.
(= (revisable-memory:read-code $tags)
   (if (not (pattern:closed $tags)) (Refused NotClosed Code)
     (revisable-memory:walk-code $tags () (Words () 0)
       (fn tree (fn tag (fn found (revisable-memory:add-tree tree tag found)))))))
(= (revisable-memory:add-tree $tree $tag (Words $words $k))
   (case (revisable-memory:walk-code $tree () $words
           (fn value (fn rest (fn found (revisable-memory:add-word (Word value $tag rest) found)))))
     (((Found $more) (Found (Words $more (+ $k 1))))
      ($bad $bad))))
(= (revisable-memory:add-word (Word $value $tag $rest) $words)
   (if (== (revisable-memory:find-word $value $words) None)
     (Found (cons-atom (Word $value $tag $rest) $words))
     (Refused ValueTwice Code $value)))

(= (revisable-memory:find-word $value $words)
   (if (== $words ()) None
     (if (== (index-atom (car-atom $words) 1) $value) (Some (car-atom $words))
       (revisable-memory:find-word $value (cdr-atom $words)))))

; Is somebody's tree a code for these values, and is it a best one? The least cost is computed
; again from the weights alone, by the rule above. The tree is only read.
;   (BestCode $cost)       every value has its place, and no tree costs less
;   (Code $cost $least)    every value has its place, but there are trees that cost $least
;   (Refused ...)          a value is missing, foreign or there twice, or the form is wrong
(= (revisable-memory:check-code $weights $tree)
   (revisable-memory:check-tagged-code $weights (Leaf $tree)))

; For a code with tags only what is left to read counts. It is compared with the least for as
; many tags.
(= (revisable-memory:check-tagged-code $weights $tags)
   (case (revisable-memory:read-weights $weights)
     (((Weighed $forest)
        (case (revisable-memory:read-code $tags)
          (((Found (Words $words $k))
             (case (revisable-memory:price-words $weights $words 0)
               (((Costs $cost)
                  (let (Joined $least $trees) (revisable-memory:join-least $k $forest 0)
                    (if (== $cost $least) (BestCode $cost) (Code $cost $least))))
                ($bad $bad))))
           ($bad $bad))))
      ($bad $bad))))

(= (revisable-memory:price-words $weights $words $cost)
   (if (== $weights ())
     (if (== $words ()) (Costs $cost) (Refused ForeignValue (index-atom (car-atom $words) 1)))
     (let ($value $weight) (car-atom $weights)
       (case (revisable-memory:find-word $value $words)
         (((Some (Word $same $tag $rest))
             (revisable-memory:price-words (cdr-atom $weights)
               (revisable-memory:remove-one (Word $same $tag $rest) $words)
               (+ $cost (* $weight (size-atom $rest)))))
          ($none (Refused ValueMissing $value)))))))

; The words of a list of values, one after the other: (Bits $bits).
(= (revisable-memory:encode $tree $values)
   (case (revisable-memory:write-values (Leaf $tree) $values)
     (((Written $tags $rests) (Bits $rests))
      ($bad $bad))))

; In a code with tags: (Written $tags $rests), the tags of all values and then the rests.
(= (revisable-memory:write-values $tags $values)
   (case (revisable-memory:read-code $tags)
     (((Found (Words $words $k))
        (if (not (pattern:closed $values)) (Refused NotClosed Values)
          (if (not (revisable-memory:is-list $values)) (Refused NotAList Values)
            (revisable-memory:write-each $values $words))))
      ($bad $bad))))
(= (revisable-memory:write-each $values $words)
   (if (== $values ()) (Written () ())
     (case (revisable-memory:find-word (car-atom $values) $words)
       (((Some (Word $value $tag $rest))
          (case (revisable-memory:write-each (cdr-atom $values) $words)
            (((Written $tags $rests)
               (Written (revisable-memory:append-bits $tag $tags) (revisable-memory:append-bits $rest $rests)))
             ($bad $bad))))
        ($none (Refused ForeignValue (car-atom $values)))))))

; A tree is a reader for run-reader: a fork asks for the next entry. After the value, $next is
; applied to it and to the number of the entry where the next word begins.
(= (revisable-memory:read-one $tree $at $next)
   (case $tree
     (((Fork $t0 $t1)
        (Ask $at (fn reply (revisable-memory:read-one (if reply $t1 $t0) (+ $at 1) $next))))
      ((Leaf $value) (App (App $next $value) $at))
      ($other (Refused MalformedCode $other)))))

; Read $n values, one after the other: number $i with the tree that $tree-of gives for $i. $got
; holds the values so far, the last one first.
(= (revisable-memory:read-values $i $n $tree-of $at $got $next)
   (if (== $i $n) (App (App $next (revisable-memory:reverse-onto $got ())) $at)
     (revisable-memory:read-one (App $tree-of $i) $at
       (fn value (fn end
         (revisable-memory:read-values (+ $i 1) $n $tree-of end (cons-atom value $got) $next))))))

; The reader that asks for $n values in the code $tree, from entry $at on, and gives their list.
; It asks for as many entries as their words have bits, and run-reader counts them.
(= (revisable-memory:coded-reader $tree $n) (revisable-memory:coded-reader $tree $n 0))
(= (revisable-memory:coded-reader $tree $n $at)
   (if (not (and (dynamic-behaviour:natural $n) (dynamic-behaviour:natural $at)))
     (Refused MalformedReading (Sizes $n $at))
     (case (revisable-memory:read-code (Leaf $tree))
       (((Found $words)
          (revisable-memory:read-values 0 $n (fn i $tree) $at () (fn values (fn end (Give values)))))
        ($bad $bad)))))

; The reader for a code with tags that has been read: the tags of $n values, and then the first
; $m of the values, each with the tree for its tag.
(= (revisable-memory:tagged-reader $tags $n $m)
   (revisable-memory:read-values 0 $n (fn i $tags) 0 ()
     (fn trees (fn at
       (revisable-memory:read-values 0 $m (fn i (index-atom trees i)) at ()
         (fn values (fn end (Give values))))))))

; An archive of $n coded values is an archive of bits: first the tags of all values, and then the
; rests. Its name is (Coded $name $tags $n), for bits say nothing without their code, and in
; another code they would stand for other values.
(= (revisable-memory:coded-archive $name $edition $tags $values)
   (if (not (pattern:closed (Names $name $edition))) (Refused NotClosed Name)
     (case (revisable-memory:write-values $tags $values)
       (((Written $tag-bits $rest-bits)
          (Archive (Coded $name $tags (size-atom $values)) $edition
            (revisable-memory:append-bits $tag-bits $rest-bits)))
        ($bad $bad)))))

; What is kept of it is (RetainedCoded $name $edition $bits): its first bits, here the tags of
; all values and the whole words of the first $m. The name with the code and the number of values
; is the same whatever the values are, and it is not counted. The number of bits in the archive
; is not the same for all values, so it would have to be counted, and it is not kept.
(= (revisable-memory:retain-coded $archive $m)
   (case $archive
     (((Archive (Coded $name $tags $n) $edition $entries)
        (if (not (and (dynamic-behaviour:natural $n)
                      (and (dynamic-behaviour:natural $m) (revisable-memory:is-list $entries))))
          (Refused MalformedRecovery (Sizes $n $m))
          (if (> $m $n) (Refused WrongLength Retained (Expected $n) (Found $m))
            (case (revisable-memory:read-code $tags)
              (((Found $words)
                 (case (revisable-memory:run-reader $archive (size-atom $entries)
                         (revisable-memory:tagged-reader $tags $n $m) ())
                   (((ReadDone $values (Asked $asked))
                       (RetainedCoded (Coded $name $tags $n) $edition
                         (revisable-memory:take-bits (size-atom $asked) $entries)))
                    ($bad $bad))))
               ($bad $bad))))))
      ($other (Refused MalformedArchive $other)))))

; The side of the archive confirms name, code, edition and the bits that were kept.
(= (revisable-memory:confirm $archive (RetainedCoded $name $edition $bits))
   (case $archive
     (((Archive $name1 $edition1 $entries)
        (if (not (and (== $name1 $name) (== $edition1 $edition)))
          (Refused OtherArchive (Retained $name $edition) (Archive $name1 $edition1))
          (if (not (revisable-memory:is-list $entries)) (Refused MalformedArchive $entries)
            (if (== (revisable-memory:take-bits (size-atom $bits) $entries) $bits) Confirmed
              (Refused RetainedPartDiffersFromArchive)))))
      ($other (Refused MalformedArchive $other)))))

; The reader after the first replies are known: (After $reader $left), where $left of them were
; not needed.
(= (revisable-memory:reader-after $reader $bits)
   (if (== $bits ()) (After $reader 0)
     (case $reader
       (((Ask $i $next)
          (revisable-memory:reader-after (App $next (car-atom $bits)) (cdr-atom $bits)))
        ($done (After $done (size-atom $bits)))))))

; Exact recovery of all values from the bits that were kept and at most $r replies. Exact means:
; these values, written in this code, are this edition of this archive, bit for bit. So no bit
; may be left over, and again it is the side of the archive that says so. If all was kept there
; may be NoArchive.
(= (revisable-memory:recover-coded $retained $archive $r)
   (if (not (pattern:closed $retained)) (Refused NotClosed Retained)
     (case $retained
       (((RetainedCoded (Coded $name $tags $n) $edition $bits)
          (if (not (and (dynamic-behaviour:natural $n)
                        (and (dynamic-behaviour:natural $r) (revisable-memory:is-list $bits))))
            (Refused MalformedRecovery (Sizes $n $r))
            (case (revisable-memory:read-bits Retained (size-atom $bits) $bits)
              (((Bits $kept)
                 (case (revisable-memory:read-code $tags)
                   (((Found $words)
                      (case (if (== $archive NoArchive) Confirmed (revisable-memory:confirm $archive $retained))
                        ((Confirmed (revisable-memory:read-rest $archive $r $kept
                                      (revisable-memory:tagged-reader $tags $n $n)))
                         ($bad $bad))))
                    ($bad $bad))))
               ($bad $bad)))))
        ($other (Refused MalformedRetainedPart $other))))))

(= (revisable-memory:read-rest $archive $r $kept $reader)
   (let* (((After $rest $unused) (revisable-memory:reader-after $reader $kept))
          ($b (size-atom $kept)))
     (if (> $unused 0) (Refused BitsLeftOver Retained $unused)
       (case (revisable-memory:run-reader $archive $r $rest ())
         (((ReadDone $values (Asked $asked))
             (let $left (revisable-memory:entries-after (+ $b (size-atom $asked)) $archive)
               (if (== $left 0) (ExactRecovered $values (BitsUsed $b (size-atom $asked)))
                 (Refused BitsLeftOver Archive $left))))
          ($bad $bad))))))
(= (revisable-memory:entries-after $i $archive)
   (case $archive
     (((Archive $name $edition $entries) (- (size-atom $entries) $i))
      ($none 0))))

; ------------------------------------------------------------ numbers within bounds

; A number that is known within bounds is (Between $lo $hi), and may be either of them. After an
; edit that adds $d, or something within (Between $a $b), it is within the bounds that are added
; to the old ones. Bounds only ever get wider that way.
(= (revisable-memory:shift-bounds $bounds $d)
   (case (Both (revisable-memory:read-bounds $bounds) (revisable-memory:read-bounds $d))
     (((Both (Between $lo $hi) (Between $a $b)) (let* (($low (+ $lo $a)) ($high (+ $hi $b))) (Between $low $high)))
      ((Both (Between $lo $hi) $bad) $bad)
      ((Both $bad $other) $bad))))
(= (revisable-memory:integer $x)
   (if (dynamic-behaviour:natural $x) True
     (if (== (get-type $x) (Typed Number)) (dynamic-behaviour:natural (- 0 $x)) False)))
(= (revisable-memory:read-bounds $x)
   (if (not (pattern:closed $x)) (Refused NotClosed Bounds)
     (if (revisable-memory:integer $x) (Between $x $x)
       (case $x
         (((Between $lo $hi)
            (if (and (revisable-memory:integer $lo) (revisable-memory:integer $hi))
              (if (<= $lo $hi) (Between $lo $hi) (Refused BoundsCross $lo $hi)) (Refused MalformedBounds $x)))
          ($other (if (revisable-memory:refusal $x) $x (Refused MalformedBounds $x))))))))
(= (revisable-memory:refusal $x) (if (revisable-memory:is-list $x) (if (== $x ()) False (== (car-atom $x) Refused)) False))

; Is the number at least $t? It is said only if the bounds settle it, and never by guessing.
(= (revisable-memory:decide $t $bounds)
   (if (not (revisable-memory:integer $t)) (Refused MalformedThreshold $t)
     (case (revisable-memory:read-bounds $bounds)
       (((Between $lo $hi) (if (<= $t $lo) AtLeast (if (< $hi $t) Less (Unsure (Between $lo $hi)))))
        ($bad $bad)))))

; (Follower $n $e) follows a number below $n with an error of at most $e, through edits that say
; exactly what is added. What it keeps is one number below $n - 2 * $e, the lower one of its
; bounds, and no smaller memory could do it (or 0, if every answer is near enough).
(= (revisable-memory:follower $n $e)
   (if (and (revisable-memory:positive $n) (dynamic-behaviour:natural $e)) (Follower $n $e) (Refused NoFollower $n $e)))
(= (revisable-memory:follow-start (Follower $n $e) $x)
   (if (if (dynamic-behaviour:natural $x) (< $x $n) False) (revisable-memory:near (Follower $n $e) (- $x $e)) (Refused OutOfRange $x)))
; An edit that leads out of the numbers below $n, whichever of the possible ones it was, and one
; that is no whole number, are refused. A refusal is passed on, and is no state.
(= (revisable-memory:follow-edit (Follower $n $e) $state $d)
   (case (revisable-memory:follow-answer (Follower $n $e) $state)
     (((Between $lo $hi)
        (if (not (revisable-memory:integer $d)) (Refused MalformedEdit $d)
          (if (if (> (+ $lo $d) (- $n 1)) True (< (+ $hi $d) 0)) (Refused OutOfRange $d)
            (revisable-memory:near (Follower $n $e) (+ $state $d)))))
      ($bad $bad))))
(= (revisable-memory:near (Follower $n $e) $low)
   (revisable-memory:greater 0 (revisable-memory:lesser $low (- $n (+ 1 (* 2 $e))))))
(= (revisable-memory:lesser $a $b) (if (<= $a $b) $a $b))
(= (revisable-memory:greater $a $b) (if (<= $a $b) $b $a))
(= (revisable-memory:follow-answer (Follower $n $e) $state)
   (if (revisable-memory:refusal $state) $state
     (if (not (if (dynamic-behaviour:natural $state) (== $state (revisable-memory:near (Follower $n $e) $state)) False)) (Refused MalformedState $state)
       (let $high (revisable-memory:lesser (- $n 1) (+ $state (* 2 $e))) (Between $state $high)))))

; The tag that is kept of a coded number says which numbers it can be: those in the tree of the
; tag. If the tags divide the numbers into neighbours, that is a pair of bounds.
(= (revisable-memory:kept-bounds $retained $i)
   (if (not (pattern:closed $retained)) (Refused NotClosed Retained)
     (case $retained
       (((RetainedCoded (Coded $name $tags $n) $edition $bits)
          (if (not (if (revisable-memory:is-list $bits) (foldl-atom $bits True $ok $b (if $ok (revisable-memory:is-bit $b) False)) False)) (Refused NotABit Retained)
          (if (not (if (dynamic-behaviour:natural $n) (if (dynamic-behaviour:natural $i) (< $i $n) False) False)) (Refused NoSuchValue $i)
            (case (revisable-memory:read-code $tags)
              (((Found $words)
                 (case (revisable-memory:reader-after
                         (revisable-memory:read-values 0 (+ $i 1) (fn k $tags) 0 () (fn trees (fn at (Give trees)))) $bits)
                   (((After (Give $trees) $left)
                       (case (revisable-memory:walk-code (index-atom $trees $i) () None
                               (fn value (fn word (fn found (revisable-memory:widen value found)))))
                         (((Found $bounds) $bounds) ($bad $bad))))
                    ($other (Refused WrongLength Retained)))))
               ($bad $bad))))))
        ($other (Refused MalformedRetainedPart $other))))))
(= (revisable-memory:widen $value $found)
   (if (not (revisable-memory:integer $value)) (Refused NotANumber $value)
     (case $found
       ((None (Found (Between $value $value)))
        ((Between $lo $hi) (let* (($low (revisable-memory:lesser $lo $value)) ($high (revisable-memory:greater $hi $value))) (Found (Between $low $high))))))))

; Is number $i of an archive at least $t by now, if edits have added $d to it since? What was
; kept decides if it can, and then nobody confirms it: whoever kept it answers for it. Only if it
; cannot, the archive is read, which confirms it, and at most $r bits of it:
; (Decided WORD (BitsUsed KEPT READ)), or (Unsure BOUNDS (BitsUsed KEPT READ)) if the edits leave
; the question open.
(= (revisable-memory:decide-kept $t $i $d $retained $archive $r)
   (case (revisable-memory:decide $t (revisable-memory:shift-bounds (revisable-memory:kept-bounds $retained $i) $d))
     (((Unsure $bounds)
         (case (revisable-memory:recover-coded $retained $archive $r)
           (((ExactRecovered $values $used)
               (case (revisable-memory:decide $t (revisable-memory:shift-bounds (index-atom $values $i) $d))
                 ((AtLeast (Decided AtLeast $used)) (Less (Decided Less $used)) ((Unsure $open) (Unsure $open $used)) ($bad $bad))))
            ($bad $bad))))
      (AtLeast (let $kept (size-atom (index-atom $retained 3)) (Decided AtLeast (BitsUsed $kept 0))))
      (Less (let $kept (size-atom (index-atom $retained 3)) (Decided Less (BitsUsed $kept 0))))
      ($bad $bad))))

; ---------------------- cross-process / post-restart pure EvidencePacket verification

(= (revisable-memory:captures $x) (dynamic-behaviour:captures $x))

; Export a self-contained pure-data EvidencePacket for cross-process / post-restart
; verification without the originating search. A formula whose predicate captured values is
; refused, for they could be the private source. A packet is a copy: what happens to the
; service later does not reach it.
(= (revisable-memory:export-evidence-packet $qlts $qobs-table $phi $qstart $pgraph)
   (if (revisable-memory:captures (EvidencePacket $qlts $qobs-table $phi $qstart $pgraph))
     (Refused PacketWouldCarryCapturedValues)
     (EvidencePacket $qlts $qobs-table $phi $qstart $pgraph)))

; The table of a packet must answer True or False to every label of the formula at every
; state. A missing answer is not False.
(= (revisable-memory:check-table $labels $states $table)
   (if (== $labels ()) Ok
     (case (revisable-memory:check-column (car-atom $labels) $states $table)
       ((Ok (revisable-memory:check-table (cdr-atom $labels) $states $table))
        ($bad $bad)))))
(= (revisable-memory:check-column $label $states $table)
   (if (== $states ()) Ok
     (case (dynamic-behaviour:assoc $label $table)
       (((Some $answers)
          (case (dynamic-behaviour:assoc (car-atom $states) $answers)
            (((Some $b)
               (if (revisable-memory:is-bit $b)
                 (revisable-memory:check-column $label (cdr-atom $states) $table)
                 (Refused IncompleteObservationTable $label (car-atom $states))))
             (None (Refused IncompleteObservationTable $label (car-atom $states))))))
        (None (Refused IncompleteObservationTable $label (car-atom $states)))))))

; Is a packet free of variables? (A predicate may use its own.)
(= (revisable-memory:closed-packet $packet)
   (if (== (get-metatype $packet) Variable) False
     (if (and (revisable-memory:is-list $packet) (== (size-atom $packet) 6))
       (and (pattern:closed (index-atom $packet 0))
         (and (pattern:closed (index-atom $packet 1))
           (and (pattern:closed (index-atom $packet 2))
             (and (dynamic-behaviour:closed-formula (index-atom $packet 3))
               (and (pattern:closed (index-atom $packet 4)) (pattern:closed (index-atom $packet 5)))))))
       (pattern:closed $packet))))

; Check an EvidencePacket by itself, in a fresh process with producer & search absent. A
; success says: in the system of the packet, at the start of the packet, the graph proves the
; formula of the packet. Whether that system is ours is not asked here; see adopt-packet.
(= (revisable-memory:verify-evidence-packet $packet)
   (if (not (revisable-memory:closed-packet $packet)) (Refused PacketNotClosed)
     (case $packet
       (((EvidencePacket (LTS $states $actions $edges) $table $phi $qstart $pgraph)
          (case (cyclic-mu:compile $phi)
            (((Compiled $nodes $md)
               (case (dynamic-behaviour:check-actions-known (cyclic-mu:nodes-actions $nodes ()) $actions)
                 ((OkActions
                    (case (revisable-memory:check-table (cyclic-mu:nodes-obs-labels $nodes ()) $states $table)
                      ((Ok (cyclic-mu:verify-proof-graph (LTS $states $actions $edges)
                             (dynamic-behaviour:qobs-fn $table) $phi $qstart $pgraph))
                       ($bad $bad))))
                  ($bad $bad))))
             ($err $err))))
        ($other (MalformedEvidence ExpectedEvidencePacket $other))))))

; Use the graph of a packet for a question of our own. The packet has to answer the question
; that we ask. Its system, its table and its start state are not used: the graph is checked on
; our own classes, at our own start, with our own observers, like any other graph.
(= (revisable-memory:adopt-packet $svc $qid $phi $start $packet $deps)
   (if (not (revisable-memory:closed-packet $packet)) (Refused PacketNotClosed)
     (case $packet
       (((EvidencePacket $qlts $table $phi1 $qstart $pgraph)
          (if (== $phi1 $phi)
            (revisable-memory:certify-on-service $svc $qid $phi $start $pgraph $deps)
            (Refused PacketAnswersOtherQuestion $phi1)))
        ($other (MalformedEvidence ExpectedEvidencePacket $other))))))
