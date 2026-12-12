; Changing a type declaration during an operand must not reselect the
; suspended demand for a sibling of that same call.
(= (grant-held $first $second) (quote (grant-result $first $second)))
(= (revoke-held $first $second) (quote (revoke-result $first $second)))
(: revoke-held (-> %Undefined% Atom %Undefined%))
(= (install-mode)
   (let $_ (add-atom &self (: grant-held (-> %Undefined% Atom %Undefined%)))
        (quote ready)))
(= (revoke-mode)
   (let $_ (remove-atom &self (: revoke-held (-> %Undefined% Atom %Undefined%)))
        (quote ready)))
(= (operand-effect $tag) (let $_ (println! (evaluated $tag)) $tag))
!(grant-held (install-mode) (operand-effect before-grant))
!(grant-held ready (operand-effect after-grant))
!(revoke-held (revoke-mode) (operand-effect before-revocation))
!(revoke-held ready (operand-effect after-revocation))

; A nested call in the next operand gets its own entry boundary. A
; whole-world snapshot at outer-probe would miss the new declaration.
(= (hold-inner $x) (quote (held $x)))
(= (outer-probe $first $second) (quote (observed $first $second)))
(= (install-inner)
   (let $_ (add-atom &self (: hold-inner (-> Atom %Undefined%))) (quote ready)))
!(outer-probe (install-inner) (hold-inner (operand-effect nested)))
!(hold-inner (operand-effect fresh-inner))
