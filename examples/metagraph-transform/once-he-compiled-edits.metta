(= (hesel $x) schematic-first)
(= (hesel a) literal-second)
(= (hesel a) literal-third)
!(collapse (hesel a))
!(collapse (once (hesel a)))

(= (repeat-var $x $x) shared-first)
(= (repeat-var a a) literal-second)
(= (repeat-var $x $y) two)
!(collapse (repeat-var a a))
!(collapse (once (repeat-var a a)))

(= (plenty) (superpose ((item a) (item b) (item c))))
(= (choose-plenty) (let (item b) (plenty) reached-b))
(= (choose-plenty) late)
!(collapse (once (choose-plenty)))

(= (earliest-miss) (let wanted wrong skipped))
!(collapse (once (earliest-miss)))

(edge a old)
(= (live-read $x) (match &self (edge $x $y) $y))
!(collapse (once (live-read a)))
!(remove-atom &self (edge a old))
!(add-atom &self (edge a new))
!(collapse (once (live-read a)))

(= (edited-clause a) old-equation)
(= (edited-clause a) remaining-equation)
!(collapse (once (edited-clause a)))
!(remove-atom &self (= (edited-clause a) old-equation))
!(collapse (once (edited-clause a)))

(: typed-q (-> Number Number))
(= (typed-q $x) (+ $x 7))
(= (typed-q $x) (+ $x 8))
!(collapse (once (typed-q 5)))

; Compiled relative to the old declarations, then handed back to HE.
(= (late-type $x) (+ $x 7))
(= (late-type $x) (+ $x 8))
!(collapse (once (late-type 5)))
!(add-atom &self (: late-type (-> Number Number)))
!(collapse (once (late-type 5)))

; Removing data moves the last stored equation into its slot. First demand
; must reflect the owner's new order, not an earlier compiled order.
(changing a 41)
(= (moved-clause) (match &self (changing a $v) $v))
(= (moved-clause) alternate)
!(collapse (once (moved-clause)))
!(remove-atom &self (changing a 41))
!(add-atom &self (changing a 42))
!(collapse (match &self (changing a $v) $v))
!(collapse (once (moved-clause)))
