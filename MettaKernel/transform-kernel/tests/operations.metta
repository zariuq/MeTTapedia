; Positive and negative cases of every shared operation.
;
; Classification: calibration fixture.
;
; Run after operations.metta.  Each line prints (ok NAME) or
; (FAIL NAME (expected E) (got G)); the last line counts the failures.
; The cases named after a Lean theorem state what that theorem states
; (LogicalFramework.Syntax.Controls, LogicalFramework.Rules.Controls).

!(bind! &test:failures (new-state 0))
(= (expect $name $expected $got)
   (if (== $expected $got) (ok $name)
       (let $n (get-state &test:failures)
         (let $_ (change-state! &test:failures (+ $n 1))
           (FAIL $name (expected $expected) (got $got))))))

; occurrence
!(expect occurs_positive true (op:occurs a (f (g a))))
!(expect occurs_negative false (op:occurs b (f (g a))))
!(expect occurs_bound_negative false (op:occurs (idx 0) (bind T (idx 0))))
!(expect occurs_bound_positive true (op:occurs (idx 0) (bind T (idx 1))))
!(expect occurs-head-symbol true (op:occurs f (f a)))
!(expect occurs-compound true (op:occurs (g a) (f (bind T (g a)))))
!(expect occurs-compound-absent false (op:occurs (g b) (f (bind T (g a)))))
!(expect occurs-compound-plain-agrees true (op:occurs-plain (g a) 0 (f (bind T (g a)))))
!(expect occurs-name true (op:occurs (t0:fv -1) (f (t0:fv -2 (t0:fv -1)))))
!(expect occurs-number-not-in-name false (op:occurs 1 (f (t0:fv -1))))
!(expect absent-from true (op:absent-from b (f (g a))))
!(expect absent-from-negative false (op:absent-from a (f (g a))))

; open
!(expect abstract_open (some (f z y)) (op:open (f (idx 0) y) z))
!(expect open_under_binder (some (bind T (g z (idx 0)))) (op:open (bind T (g (idx 1) (idx 0))) z))
!(expect beta_ok (some (f c (bind a (g (idx 0) c)))) (op:open (f (idx 0) (bind a (g (idx 0) (idx 1)))) c))
!(expect beta_dangling none (op:open (f (idx 0)) (idx 0)))
!(expect open-body-too-open none (op:open (f (idx 1)) c))
!(expect open-head-variable (some (c c)) (op:open ((idx 0) (idx 0)) c))

; abstract
!(expect abstract-symbol (some (f (idx 0) y)) (op:abstract x (f x y)))
!(expect abstract-head-symbol (some ((idx 0) y)) (op:abstract f (f y)))
!(expect abstract-under-binder (some (f (idx 0) (bind a (g (idx 1) (idx 0))))) (op:abstract (v 1) (f (v 1) (bind a (g (v 1) (idx 0))))))
!(expect abstract-plain-agrees (f (idx 0) (bind a (g (idx 1) (idx 0)))) (op:abstract-plain (v 1) 0 (f (v 1) (bind a (g (v 1) (idx 0))))))
!(expect abstract-name (some (f (idx 0) (bind a (g (idx 1) (idx 0))))) (op:abstract (t0:fv -1) (f (t0:fv -1) (bind a (g (t0:fv -1) (idx 0))))))
!(expect abstract-dangling-term none (op:abstract (v 1) (f (v 1) (idx 0))))
!(expect abstract-dangling-key none (op:abstract (idx 0) (f a)))
!(expect abstract-typed-variable (some (c (idx 0) (bind T (c (idx 1) (idx 0) (hv "x" N))))) (op:abstract (hv "x" B) (c (hv "x" B) (bind T (c (hv "x" B) (idx 0) (hv "x" N))))))

; subst
!(expect subst_swaps (some (f y x)) (op:subst ((x y) (y x)) (f x y)))
!(expect subst-compound-swaps (some (f (v 2) (v 1) (bind T (g (v 2) (idx 0))))) (op:subst (((v 1) (v 2)) ((v 2) (v 1))) (f (v 1) (v 2) (bind T (g (v 1) (idx 0))))))
!(expect subst-first-pair-wins (some (f b)) (op:subst (((v 1) b) ((v 1) c)) (f (v 1))))
!(expect subst-outermost-first (some (f big (g 1))) (op:subst (((k 1) small) ((h (k 1)) big)) (f (h (k 1)) (g 1))))
!(expect subst-outermost-first-other-order (some (f big small)) (op:subst (((h (k 1)) big) ((k 1) small)) (f (h (k 1)) (k 1))))
!(expect subst-plain-agrees (f (v 2) (v 1) (bind T (g (v 2) (idx 0)))) (op:replace-plain (((v 1) (v 2)) ((v 2) (v 1))) (f (v 1) (v 2) (bind T (g (v 1) (idx 0))))))
!(expect subst-empty (some (f a)) (op:subst () (f a)))
!(expect subst-not-pairs none (op:subst (a b) (f a)))
!(expect subst-triple none (op:subst ((a b c)) (f a)))
!(expect subst-symbol none (op:subst s (f a)))
!(expect subst-open-term none (op:subst ((a b)) (f (idx 0))))
!(expect subst-open-value none (op:subst ((a (idx 0))) (f a)))
!(expect subst-name-is-no-pair none (op:subst ((t0:fv -1)) (f a)))

; local closedness
!(expect lc_example_open false (op:closed-at 0 (f (idx 0))))
!(expect lc_example_closed true (op:closed-at 1 (f (idx 0))))

; sets
!(expect union-ok true (op:union-of (set c a b) (set a) (set b c)))
!(expect union-dup true (op:union-of (set a b c a) (set a) (set b c)))
!(expect union-missing false (op:union-of (set a b) (set a) (set b c)))
!(expect union-extra false (op:union-of (set a b c d) (set a) (set b c)))
!(expect union-empty true (op:union-of (set) (set) (set)))
!(expect union-not-a-set false (op:union-of (a b c) (set a) (set b c)))
!(expect remove-ok true (op:remove-of (set c) b (set b c)))
!(expect remove-kept false (op:remove-of (set b c) b (set b c)))
!(expect remove-lost false (op:remove-of (set) b (set b c)))
!(expect remove-absent true (op:remove-of (set b c) d (set c b)))
!(expect sing-ok true (op:singleton-of (set a) a))
!(expect sing-dup true (op:singleton-of (set a a) a))
!(expect sing-two false (op:singleton-of (set a b) a))
!(expect sing-empty false (op:singleton-of (set) a))
!(expect image-ok true (op:image-of (set c (f c)) ((a c) (b c)) (set (f a) (f b) b)))
!(expect image-missing false (op:image-of (set (f c)) ((a c) (b c)) (set (f a) (f b) b)))
!(expect image-extra false (op:image-of (set c (f c) d) ((a c) (b c)) (set (f a) (f b) b)))

; atom kinds
!(expect kind-symbol true (op:atom-kind b symbol))
!(expect kind-symbol-number false (op:atom-kind 3 symbol))
!(expect kind-number true (op:atom-kind 3 number))
!(expect kind-number-string false (op:atom-kind "3" number))
!(expect kind-string true (op:atom-kind "x" string))
!(expect kind-string-symbol false (op:atom-kind x string))
!(expect kind-name true (op:atom-kind (t0:fv -1) name))
!(expect kind-name-over false (op:atom-kind (t0:fv -2 (t0:fv -1)) name))
!(expect kind-name-symbol false (op:atom-kind a name))
!(expect kind-symbol-name false (op:atom-kind (t0:fv -1) symbol))
!(expect kind-unknown false (op:atom-kind a thing))

; names and distinctness
!(expect fvs_example (-1 -3 -1) (op:names (f (t0:fv -1) (g (t0:fv -3) (t0:fv -1)))))
!(expect names-over (-4 -3) (op:names (t0:fv -4 (t0:fv -3))))
!(expect dv-declared true (op:dv (((t0:fv -1) (t0:fv -2))) (t0:fv -2) (f (t0:fv -1))))
!(expect dv-undeclared false (op:dv () (t0:fv -2) (t0:fv -1)))
!(expect dv-same false (op:dv (((t0:fv -1) (t0:fv -1))) (t0:fv -1) (t0:fv -1)))
!(expect dv-no-names true (op:dv () a (f b)))

; lists
!(expect elements (some (a b)) (op:elements (a b)))
!(expect elements-empty (some ()) (op:elements ()))
!(expect elements-symbol none (op:elements a))
!(expect elements-name none (op:elements (t0:fv -1)))

; subterms by head
!(expect headed (((v "x" (tv "A")) (v "y" B))) (let $found (op:headed v (c (v "x" (tv "A")) (bind T (v "y" B)))) (op:list1 $found)))
!(expect headed-nested ((tv "A") (tv "B")) (op:headed tv (c (v "x" (tv "A")) (bind (tv "B") (idx 0)))))
!(expect headed-none () (op:headed v (c a (bind T (idx 0)))))

!(failures (get-state &test:failures))
