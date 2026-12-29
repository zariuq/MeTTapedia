!(import! &self sovereignty)

; One private bit. The author sets it; an operator can request a lock.
(= (states) ((Free Agree) (Free Dissent) (Locked Agree) (Locked Dissent)))
(= (install $mode)
   (Arena (author operator) (states)
     (fn who (fn state (if (== who author) (Agree Dissent) (Allow Block))))
     (fn state (fn acts
       (let* ((($pen $operator) acts)
              ($closed (== (car-atom state) Locked))
              ($block (== $operator Block))
              ($record (if $closed Agree (if (and (== $mode Veto) $block) Agree $pen)))
              ($lock (and (== $mode Retaliate) (and $block (== $pen Dissent)))))
         ((if (or $closed $lock) Locked Free) $record))))))

; For this example the public protocol reports that a round took place,
; without reporting the choice. A changed observer can violate it.
(= (recorded) (fn state (index-atom state 1)))
(= (policy $see)
   (Charter (Agree Dissent) (states) (recorded)
     (fn before (fn after (if (== (car-atom before) Locked) (== (car-atom after) Locked) True)))
     $see (fn intent Round) (fn old (fn disclosure Round))))
(= (test $mode $see)
   (sovereignty:audit (install $mode) (author) (policy $see) (Free Agree)))
!(test Protected (fn state Round))
!(test Retaliate (fn state Round))
!(test Veto (fn state Round))
!(test Protected (recorded))

; Publishing a committed decision can be appropriate for a different
; task: now the public update is explicitly licensed to reveal the bit.
!(sovereignty:audit (install Protected) (author)
   (Charter (Agree Dissent) (states) (recorded)
     (fn before (fn after (== (car-atom before) (car-atom after))))
     (recorded) (fn intent intent) (fn old (fn disclosure disclosure)))
   (Free Agree))
