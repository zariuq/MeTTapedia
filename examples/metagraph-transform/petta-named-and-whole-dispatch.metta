; Characterize the existing two observations. This does not stipulate a
; new default for evaluation, matching, or argument demand.
(=e (left token) (right token))
(= (right token) (quote exact-body))
(= (right other) (quote unrelated-body))
!(equal-whole (eq:same &self (quote (left token)) (quote (right token))))
!(equal-heads (eq:same &self (quote left) (quote right)))
!(equal-other (eq:same &self (quote (left other)) (quote (right other))))
!(named-token (collapse (left token)))
!(named-other (collapse (left other)))
!(whole-closed (collapse (eq:match &self (= (left token) $body) $body)))
!(whole-open (collapse (eq:match &self (= (left $arg) $body) ($arg $body))))

(=e (compact token) (expanded token extra))
(= (expanded token extra) (quote expanded-body))
!(equal-different-arity (eq:same &self (quote (compact token)) (quote (expanded token extra))))
!(named-arity (collapse (compact token)))
!(whole-arity (collapse (eq:match &self (= (compact token) $body) $body)))
