; Two calls to the same relation through one retained computation.
; Edit its definition between answers, then compare a fresh call.
!(import! &self (library work))

(= (tag blue) first)
(= (tag blue) second)

(= (ask $i)
   (progn (println! (enter $i)) (tag blue)))

!(let $h (work-new (let $i (superpose (0 1)) (ask $i)))
   (let $before (work-take $h 1)
     (let $_ (progn (println! revise) (add-atom &self (= (tag blue) new)))
       (let $rest (work-take $h 10)
         (pair $before $rest)))))

!(collapse (tag blue))
