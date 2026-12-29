!(import! &self bonds)
!(import! &self pattern)

; Finite, perfect-information games. Use total, deterministic, single-valued
; callbacks. The outside players may choose any of their legal actions.
; A charter supplies its floor as a set of states and uses curried functions
; for the observation, permitted disclosure, update and transition tests.
(= (sovereignty:serves (Charter $menu $floor $actual $allowed $observe $disclose $update) $s $d $t)
   (if (== ($actual $t) $d)
     (if (== (($allowed $s) $t) True)
       (== ($observe $t) (($update ($observe $s)) ($disclose $d))) False) False))

; An act depending on the demand, but independent of outside choices.
(= (sovereignty:can $arena $group $charter $region $s $d)
   (let $result (bonds:act-into $arena $group $s
         (fn t (if (bonds:member t $region) (sovereignty:serves $charter $s $d t) False)))
     (not (== $result None))))

(= (sovereignty:trim $arena $group $charter $region $start $round)
   (let* (($menu (index-atom $charter 1))
          ($keep (filter-atom $region $s
             (bonds:all $menu (fn d (sovereignty:can $arena $group $charter $region $s d))))))
     (if (== $region $keep) (Renewable $keep)
       (if (bonds:member $start $keep)
         (sovereignty:trim $arena $group $charter $keep $start (+ $round 1))
         (let $failed (filter-atom $menu $d
                (not (sovereignty:can $arena $group $charter $region $start $d)))
           (LostAt $round $failed))))))

; Empty action sets are not evidence of control. Check before searching.
(= (sovereignty:total $arena $states)
   (bonds:all $states (fn s
     (let $as (bonds:choices $arena s)
       (if (== $as ()) False
         (bonds:all $as (fn a
           (let $t (((index-atom $arena 4) s) a)
             (if (pattern:closed $t) (bonds:member $t $states) False)))))))))

(= (sovereignty:audit $arena $group $charter $start)
   (let* (((Arena $people $states $acts $next) $arena)
          ((Charter $menu $floor $actual $allowed $observe $disclose $update) $charter))
     (if (not (pattern:closed ($people $states $group $start $menu $floor))) (Outside Open)
       (if (not (bonds:member $start $states)) (Outside Start)
         (if (< (size-atom (bonds:different $menu)) 2) (Outside NoChoice)
           (if (not (sovereignty:total $arena $states)) (Outside Incomplete)
             (let $inside (filter-atom $states $s (bonds:member $s $floor))
               (if (bonds:member $start $inside)
                 (sovereignty:trim $arena $group $charter $inside $start 1)
                 (LostAt 0 OutsideFloor)))))))))
