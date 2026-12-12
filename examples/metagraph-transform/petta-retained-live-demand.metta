; Two equal pending declarations are two alternatives. The editor runs
; as a consumer of the first answer, before either pending body is entered.
(= (saved-choice $item) (quote edit))
(= (saved-choice $item)
   (let $_ (println! (entered-saved $item)) (live-operand $item)))
(= (saved-choice $item)
   (let $_ (println! (entered-saved $item)) (live-operand $item)))

(= (consume-saved $item)
   (let $result (saved-choice $item)
      (if (== $result edit)
          (let* (($_ (remove-atom &self (= (saved-choice $x)
                        (let $_ (println! (entered-saved $x)) (live-operand $x)))))
                 ($_ (add-atom &self (= (saved-choice $x) (quote (replacement $x)))))
                 ($_ (add-atom &self (= (live-operand $x) (active $x))))
                 ($_ (println! (edit-installed $item))))
              (quote edited))
          $result)))

!(stopped (once (consume-saved alpha)))
!(new-after-stop (collapse (saved-choice beta)))

; Restore the original two pending alternatives, not an older cursor.
!(let* (($_ (remove-atom &self (= (saved-choice $x) (quote (replacement $x)))))
        ($_ (remove-atom &self (= (live-operand $x) (active $x))))
        ($_ (add-atom &self (= (saved-choice $x)
                (let $_ (println! (entered-saved $x)) (live-operand $x)))))
        ($_ (add-atom &self (= (saved-choice $x)
                (let $_ (println! (entered-saved $x)) (live-operand $x))))))
    (quote reset))

!(resumed (collapse (consume-saved gamma)))
!(new-after-resume (collapse (saved-choice delta)))

; The next cut is a type read, independent of recognizing a callable head.
(= (type-choice $x) (quote edit))
(= (type-choice $x) (hold-at-resume (argument-effect $x)))
(= (hold-at-resume $x) (quote (kept $x)))
(= (argument-effect $x) (let $_ (println! (evaluated-argument $x)) $x))
!(typed-resume (collapse (let $result (type-choice epsilon)
    (if (== $result edit)
        (let $_ (add-atom &self (: hold-at-resume (-> Atom %Undefined%))) (quote typed))
        $result))))
!(new-typed (hold-at-resume (argument-effect zeta)))
