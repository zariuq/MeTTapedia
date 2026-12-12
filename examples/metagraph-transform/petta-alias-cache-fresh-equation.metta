; PeTTa extended: the last call is fresh. It must see both written
; equations now reachable through its alias class.
(=e query-keeper query-peer)
(= (query-peer token) (quote old))
!(before (collapse (query-keeper token)))
!(add-atom &self (=e elsewhere-a elsewhere-b))
!(external-edit (collapse (query-keeper token)))
!(add-atom &self (=e query-peer no-rules-yet))
!(growth-without-rule (collapse (query-keeper token)))
!(add-atom &self (= (no-rules-yet token) (quote new)))
!(visible-new-rule (collapse (query-keeper token)))
!(written (collapse (match &self (= (no-rules-yet token) $body) $body)))
!(first-call-at-peer (collapse (no-rules-yet token)))
