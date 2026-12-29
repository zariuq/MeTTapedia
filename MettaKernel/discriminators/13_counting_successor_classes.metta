;; The Counting Clerk
;; A finite graph can distinguish what is observable at a state from
;; what is observable after delivery. Both directions of the matching
;; condition use all the successor classes of that state.
!(import! &self ./oslf/observe.metta)

(= (how-many Nil) 0)
(= (how-many (Cons $x $xs)) (+ 1 (how-many $xs)))

(= (atoms-agree $view Nil $p $q) True)
(= (atoms-agree $view (Cons $a $more) $p $q)
   (if (== (sees $view $p $a) (sees $view $q $a))
       (atoms-agree $view $more $p $q) False))

(= (all-matched $view $obs $n Nil $qs) True)
(= (all-matched $view $obs $n (Cons $p $ps) $qs)
   (if (some-match $view $obs $n $p $qs)
       (all-matched $view $obs $n $ps $qs) False))
(= (some-match $view $obs $n $p Nil) False)
(= (some-match $view $obs $n $p (Cons $q $qs))
   (if (bisim-upto $view $obs $n $p $q) True
       (some-match $view $obs $n $p $qs)))

(= (bisim-upto $view $obs $n $p $q)
   (if (== $n 0) True
       (and (atoms-agree $view $obs $p $q)
            (and (all-matched $view $obs (- $n 1) (successors $view $p) (successors $view $q))
                 (all-matched $view $obs (- $n 1) (successors $view $q) (successors $view $p))))))

(= (sat $view Top $p) True)
(= (sat $view (Atom $a) $p) (sees $view $p $a))
(= (sat $view (And $f $g) $p) (and (sat $view $f $p) (sat $view $g $p)))
(= (sat $view (Not $f) $p) (not (sat $view $f $p)))
(= (sat $view (Dia $f) $p) (some-sat $view $f (successors $view $p)))
(= (some-sat $view $f Nil) False)
(= (some-sat $view $f (Cons $c $cs))
   (if (sat $view $f $c) True (some-sat $view $f $cs)))

!(println! "Three spellings of zero give one successor class")
!(test (same-class Delivery Singleton Empty) True)
!(test (same-class Delivery WithZeros Empty) True)
!(test (same-class Delivery Letter Renamed) True)
!(test (same-class Delivery Waiting WaitingAgain) True)
!(test (how-many (successors Delivery Letter)) 1)
!(test (how-many (successors Delivery Waiting)) 1)
!(test (== (step-keys Delivery Letter) (step-keys Delivery Waiting)) False)
!(println! (letter-successors (step-keys Delivery Letter)))
!(println! (waiting-successors (step-keys Delivery Waiting)))

!(println! "With no observations both successors are terminal. One has a waiting input.")
!(test (bisim-upto Delivery Nil 3 Letter Waiting) True)
!(test (bisim-upto Delivery (Cons PresentsInput Nil) 3 Letter Waiting) False)
!(test (bisim-upto Delivery Nil 3 Renamed WaitingAgain) True)
!(test (bisim-upto Delivery (Cons PresentsInput Nil) 3 Renamed WaitingAgain) False)
!(println! (without-observations (bisim-upto Delivery Nil 3 Letter Waiting)))
!(println! (observing-input (bisim-upto Delivery (Cons PresentsInput Nil) 3 Letter Waiting)))

;; Compare a generic graph query with the generated modal predicate.
(= (after $p) (sat Delivery (Dia (Atom PresentsInput)) $p))
!(test (after Letter) False)
!(test (after Waiting) True)
!(test (after Renamed) (sees Delivery Letter ReachesInput))
!(test (after WaitingAgain) (sees Delivery Waiting ReachesInput))
!(println! (can-reach-input (after Letter) (after Waiting)))
