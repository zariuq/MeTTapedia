; Whole alternatives, two uses of a schema, and an inert unmatched call.
(= (n2-choice) first)
(= (n2-choice) first)
(= (n2-choice) last)
!(collapse (n2-choice))
(= (n2-id $x) $x)
!(let $p (n2-id alpha) (let $q (n2-id beta) (pair $p $q)))
!(n2-not-installed a)
; A later call reads the edited space.
!(add-atom &self (= (n2-late a) ok))
!(n2-late a)
!(remove-atom &self (= (n2-late a) ok))
!(n2-late a)
; Checking an equation must not execute a held operand or replay a body effect.
!(bind! &events (new-space))
(= (n2-effect $x) (let $u (add-atom &events (saw $x)) $x))
(: n2-ignore (-> Atom Atom))
(= (n2-ignore $x) held)
!(n2-ignore (n2-effect forbidden))
!(collapse (match &events (saw $x) $x))
!(n2-effect once)
!(collapse (match &events (saw $x) $x))
; The first body removes the second definition from the live space;
; the pending alternatives of this call predate that removal.
(= (n2-branches) (let $u (remove-atom &self (= (n2-branches) old)) first))
(= (n2-branches) old)
!(collapse (n2-branches))
!(collapse (n2-branches))
