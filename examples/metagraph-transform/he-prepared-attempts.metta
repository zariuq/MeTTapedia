; The two literal miss heads serve as a reached mismatch and an indexed skip.
; A written empty branch can remain in the body in the standard HE space.
(= (attempt-order miss $right) (unexpected-first $right))
(= (attempt-order $left $right) (if (< $left $right) (kept $left $right) (empty)))
(= (attempt-order miss $right) (unexpected-next $right))
(= (attempt-order $left $right) (if (> $left $right) (empty) (other $right $left)))
(= (attempt-nested (Box $first) $second) (seen $first $second))
(= (attempt-repeat (Box $value) $value) (repeated $value))

!(collapse (attempt-order 2 7))
!(collapse (attempt-order 8 7))
!(collapse (attempt-order -9223372036854775808 9223372036854775807))
!(collapse (attempt-order 9007199254740992 9007199254740993))
!(collapse (attempt-nested (Box 3) 11))
!(collapse (attempt-nested (Other 3) 11))
!(collapse (attempt-repeat (Box 5) 5))
!(collapse (attempt-repeat (Box 5) 6))
