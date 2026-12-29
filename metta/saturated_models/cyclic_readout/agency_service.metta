; agency-service: one service for questions about ways and about behaviour.
;
; Two memories stand behind it. `keep` answers whether a place can be reached on a map that
; somebody else may change, and keeps ways as hints. `revisable-memory` answers what a rule
; system can do, and keeps proof graphs that are checked on use. Nothing is decided here that
; is not decided there: an answer is the answer of one of the two, with its evidence.
;
; What is added is what they have in common: a licence to read the sources. While it is
; granted, questions are answered and acts are possible, each on evidence that is checked at
; that moment. When it ends, the map, all kept ways and the rules go, and nothing that remains
; tells which map and which rules there were, beyond the summary that was allowed. Nobody can
; act on what is left.
;
; A service is a value, (Service WAYS BEHAVIOUR LICENCE):
;   WAYS       (Ways POLICY KEEPER MAP START BUDGET), or None after the end
;   BEHAVIOUR  a service of revisable-memory
;   LICENCE    a function from a question, an event or an act's question to Granted or anything
;              else, which is asked each time; or the word Granted; or Ended
; The word is part of the value: it can be written down and read by another process, which then
; goes on with it, and whoever keeps a copy from before the end can go on as well. A function
; belongs to whoever gives the licence. When it says no, no copy can do anything any more.
; Every exported name begins with `agency-service:`.

!(import! &self keep)
!(import! &self minds)
!(import! &self pattern)
!(import! &self reach)
!(import! &self dynamic-behaviour)
!(import! &self revisable-memory)

(= (agency-service:start $ways $behaviour) (agency-service:start $ways $behaviour Granted))
(= (agency-service:start (Ways $policy $map $start $budget) $behaviour $licence)
   (let $keeper (keep:start $policy) (Service (Ways $policy $keeper $map $start $budget) $behaviour $licence)))
; What the service is now. Where the licence does not stand, it is what the end leaves of it.
(= (agency-service:now (Service $ways $behaviour $licence) $question)
   (if (if (== $licence Granted) True (== $licence Ended)) (Service $ways $behaviour $licence)
     (if (== ($licence $question) Granted) (Service $ways $behaviour $licence)
       (agency-service:end (Service $ways $behaviour $licence)))))

; A typed projection of one answer. A caller can reveal it, coarsen it or
; show nothing. Only its three values, not the history or the other answers,
; are inputs to the checked function.
(: agency-service:Answer (Inductive 0 (Sort 0)
    (Constructors (agency-service:yes agency-service:Answer)
                  (agency-service:no agency-service:Answer)
                  (agency-service:undecided agency-service:Answer))))

; A report of a play belongs to one question, not to the kept state.
(= (agency-service:account $play)
   (if (pattern:closed $play)
     (case $play
       (((Play $steps $views) (minds:account $play)) ($other (Malformed Play))))
     (Malformed Play)))
(= (agency-service:observe $q $observer $play)
   (case (agency-service:account $play)
     (((Account $cost (Answers $counts) $last)
        (if (minds:member $q (range-atom 0 (size-atom $counts)))
          (case (type:check $observer (Pi x agency-service:Answer agency-service:Answer))
            (((Checked $T)
               (let* (((Play $steps $views) $play)
                      ($glance (minds:glance (fn view
                         (agency-service:project $T $observer (index-atom view $q)))))
                      ($signals (minds:signals $glance $views)))
                 (if (minds:every $signals (fn x (minds:member x (True False Undecided))))
                   (Signals $signals) (Refused Observer))))
             ($bad (Refused Observer))))
          (Refused Question)))
      ($bad (Malformed Play)))))
(= (agency-service:project $T $observer $value)
   (let $a (case $value ((True agency-service:yes) (False agency-service:no) (Undecided agency-service:undecided)))
     (case (type:normal (App (Ann $T $observer) $a))
       (((Normal $type agency-service:yes) True)
        ((Normal $type agency-service:no) False)
        ((Normal $type agency-service:undecided) Undecided)
        ($bad Invalid)))))

; (Way GOAL)              can the place be reached now?  (Answer REPORT), a report of reach
; (Account PLAY)          changes and final consistency; not a proof of the agent's identity
; (Observe Q FUNCTION PLAY) only the signals released by FUNCTION at coordinate Q
; (Behaves ID PHI TERM)   does the term satisfy PHI?     (Choose ...), see revisable-memory
; The reply is (Reply ANSWER SERVICE).
(= (agency-service:ask $service $question) (agency-service:answer (agency-service:now $service $question) $question))
(= (agency-service:answer (Service $ways $behaviour $licence) $question)
   (case $question
     (((Account $play)
        (Reply (if (== $licence Ended) (Unknown LicenceEnded) (agency-service:account $play))
               (Service $ways $behaviour $licence)))
      ((Observe $q $observer $play)
        (Reply (if (== $licence Ended) (Unknown LicenceEnded)
                 (agency-service:observe $q $observer $play))
               (Service $ways $behaviour $licence)))
      ((Way $goal)
        (case $ways
          (((Ways $policy $keeper $map $start $budget)
             (let (Round $answer $held $next) (keep:round $policy $map $start $budget $keeper (Ask $goal))
               (Reply $answer (Service (Ways $policy $next $map $start $budget) $behaviour $licence))))
           ($none (Reply (Unknown LicenceEnded) (Service $ways $behaviour $licence))))))
      ((Behaves $id $phi $term)
        (let $choice (revisable-memory:choose-consumer-action $behaviour $id $phi $term)
          (Reply $choice (Service $ways $behaviour $licence))))
      ($other (Reply (Refused UnknownQuestion) (Service $ways $behaviour $licence))))))

; What happens outside:
;   (Map NEW)                       the map is another one now
;   (AddRule R), (RemoveRule R)     the rule system changes
;   (Proof ID PHI TERM GRAPH DEPS)  somebody offers a proof, which is checked
;   Quiet                           time passes
(= (agency-service:tell $service $event) (agency-service:hear (agency-service:now $service $event) $event))
(= (agency-service:hear (Service $ways $behaviour $licence) $event)
   (case $event
     (((Map $new)
        (case $ways
          (((Ways $policy $keeper $map $start $budget)
             (let (Round $reply $held $next) (keep:round $policy $new $start $budget $keeper (Edit $new))
               (Reply Noted (Service (Ways $policy $next $new $start $budget) $behaviour $licence))))
           ($none (Reply (Refused LicenceEnded) (Service $ways $behaviour $licence))))))
      (Quiet
        (case $ways
          (((Ways $policy $keeper $map $start $budget)
             (let (Round $reply $held $next) (keep:round $policy $map $start $budget $keeper Quiet)
               (Reply Noted (Service (Ways $policy $next $map $start $budget) $behaviour $licence))))
           ($none (Reply Noted (Service $ways $behaviour $licence))))))
      ((AddRule $rule) (agency-service:edited $ways $behaviour $licence (revisable-memory:add-rule $behaviour $rule)))
      ((RemoveRule $rule) (agency-service:edited $ways $behaviour $licence (revisable-memory:remove-rule $behaviour $rule)))
      ((Proof $id $phi $term $graph $deps)
        (case (revisable-memory:certify-on-service $behaviour $id $phi $term $graph $deps)
          (((ServiceQueryResult $verdict $next) (Reply $verdict (Service $ways $next $licence)))
           ($bad (Reply $bad (Service $ways $behaviour $licence))))))
      ($other (Reply (Refused UnknownEvent) (Service $ways $behaviour $licence))))))
(= (agency-service:edited $ways $behaviour $licence $result)
   (case $result
     (((ServiceUpdated $kind $sizes $reused $invalidated $next) (Reply (Updated $kind $reused $invalidated) (Service $ways $next $licence)))
      ($bad (Reply $bad (Service $ways $behaviour $licence))))))

; Do something on the strength of an answer. ACT is a function, of the way that was found or
; of the question that was settled. It is applied only if the licence stands, and only to what
; was checked just now: a way is walked again on the present map by the reader of its report,
; and a proof graph is checked against the present rules. An answer that somebody hands over,
; or that was right yesterday, starts nothing.
(= (agency-service:act $service $question $act) (agency-service:do (agency-service:now $service $question) $question $act))
(= (agency-service:do (Service $ways $behaviour $licence) $question $act)
   (if (== $licence Ended) (Decline LicenceEnded)
     (case $question
       (((Way $goal)
          (case (agency-service:answer (Service $ways $behaviour $licence) (Way $goal))
            (((Reply (Answer $report) $service)
               (let (Ways $policy $keeper $map $start $budget) $ways
                 (if (== (reach:check $map $start $goal $report) Reachable)
                   (let $way (cdr-atom $report) (Acted (Way $goal) (App $act $way)))
                   (Decline NotReached (reach:kind $report)))))
             ($other (Decline NoAnswer)))))
        ((Behaves $id $phi $term) (revisable-memory:act-on-question $behaviour $id $phi $term $act))
        ($other (Decline UnknownQuestion))))))

; The licence ends. What a service may still hold is what revisable-memory leaves after an
; erasure: finished answers about the seeds, for the declared labels. Two services that differ
; only in their maps, in what they were asked about ways, or in rules that show nothing to
; these labels on these seeds, are equal afterwards. A copy that somebody has kept is not
; erased by this. If the licence is a function that says no now, nobody can act on it either.
(= (agency-service:end (Service $ways $behaviour $licence))
   (let $rest (revisable-memory:erase-private-source $behaviour) (Service None $rest Ended)))
