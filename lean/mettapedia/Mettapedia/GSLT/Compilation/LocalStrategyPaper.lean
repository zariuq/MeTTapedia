module

/-!
# Interpreting a declared constructor word on the scoped step

The theory supplies the word, the constructor's fields, and the value
judgment. The same rules execute a word, including its remaining
instructions, for every presentation. A field supplies its focus and
an abstraction that fills the original constructor context.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.LocalStrategyPaper

def rules : String := r#"
(mode strategy-run (in $mode $fuel $sort $subject) (out $value $history $left $status))
(mode run-word (in $mode $fuel $sort $subject $word) (out $value $history $left $status))
(mode field-run (in $mode $fuel $sort $view) (out $value $history $left $status))
(mode strategy-word (in $mode $sort $head) (out $word))
(mode strategy-ready (in $mode $subject))
(mode strategy-neutral (in $sort $term))
(mode constructor-head (in $subject) (out $head))
(mode local-field (in $port $subject) (out $focus $place))
(mode field-head (in $focus) (out $head))
(mode head-test (in $expected $actual) (out $holds))
(mode debit (in $fuel) (out $remaining))

(infer debit-unlimited --- (debit PcUnlimited PcUnlimited))
(infer debit-positive --- (debit (s $remaining) $remaining))
(infer free-head --- (constructor-head (PcFree $_name) PcNoHead))
(infer opened-head (check (kind $name name)) --- (constructor-head $name PcNoHead))

(infer start-word
  (constructor-head $subject $head)
  (strategy-word $mode $sort $head $word)
  (run-word $mode $fuel $sort $subject $word $value $history $left $status)
  --- (strategy-run $mode $fuel $sort $subject $value $history $left $status))
(infer neutral-value
  (strategy-neutral $sort $subject)
  --- (strategy-run $_mode $fuel $sort $subject $subject PcEnd $fuel PcDone))
(infer complete-word
  (strategy-ready $mode $subject)
  --- (run-word $mode $fuel $_sort $subject PcEnd $subject PcEnd $fuel PcDone))

(infer root-contraction
  (debit $fuel $remaining)
  (guest-step $subject $next $proof)
  (strategy-run $mode $remaining $sort $next $value $history $left $status)
  --- (run-word $mode $fuel $sort $subject (PcWord PcTryRoot $_rest)
        $value (PcRoot $proof $history) $left $status))
(infer root-cut
  (guest-step $subject $_next $_proof)
  --- (run-word $_mode 0 $_sort $subject (PcWord PcTryRoot $_rest)
        $subject PcEnd 0 PcPending))
(infer root-miss
  (absent (guest-step $subject))
  (run-word $mode $fuel $sort $subject $rest $value $history $left $status)
  --- (run-word $mode $fuel $sort $subject (PcWord PcTryRoot $rest)
        $value $history $left $status))

(infer visit-field
  (local-field $port $subject $focus $place)
  (field-run $sub $fuel $fieldSort $focus $field $earlier $remaining PcDone)
  (run-word $mode $remaining $sort (@apply $place $field) $rest $value $later $left $status)
  --- (run-word $mode $fuel $sort $subject (PcWord (PcVisitField $port $sub $fieldSort) $rest)
        $value (PcVisit $port $earlier $later) $left $status))
(infer field-cut
  (local-field $port $subject $focus $_place)
  (field-run $sub $fuel $fieldSort $focus $stopped $earlier $left PcPending)
  --- (run-word $_mode $fuel $_sort $subject (PcWord (PcVisitField $port $sub $fieldSort) $_rest)
        $stopped (PcVisit $port $earlier PcEnd) $left PcPending))
(infer unbound-field
  (strategy-run $mode $fuel $sort $subject $value $history $left $status)
  --- (field-run $mode $fuel $sort (PcField $subject) $value $history $left $status))
(infer binder-field
  (fresh $name
    (field-run $mode $fuel $sort (PcScopedField ($body $name))
      ($value $name) ($history $name) $left $status))
  --- (field-run $mode $fuel $sort (PcScopedField (x. ($body x)))
        (x. ($value x)) (x. ($history x)) $left $status))
(infer binder-body
  (constructor-head $subject $_head)
  (strategy-run $mode $fuel $sort $subject $value $history $left $status)
  --- (field-run $mode $fuel $sort (PcScopedField $subject) $value $history $left $status))

(infer guard-head-hit (check (= $expected $actual)) --- (head-test $expected $actual PcYes))
(infer guard-head-miss (check (/= $expected $actual)) --- (head-test $expected $actual PcNo))
(infer field-head-unbound (constructor-head $value $head) --- (field-head (PcField $value) $head))
(infer field-head-binder
  (fresh $name (field-head (PcScopedField ($body $name)) $head))
  --- (field-head (PcScopedField (x. ($body x))) $head))
(infer field-head-body (constructor-head $value $head) --- (field-head (PcScopedField $value) $head))
(infer guard-visit
  (local-field $probe $subject $focus $_place)
  (field-head $focus $head)
  (head-test $expected $head $holds)
  (run-word $mode $fuel $sort $subject (PcWord $visit $rest) $value $history $left $status)
  --- (run-word $mode $fuel $sort $subject (PcWord (PcGuardField $probe $expected $holds $visit) $rest)
        $value $history $left $status))
(infer guard-skip
  (local-field $probe $subject $focus $_place)
  (field-head $focus $head)
  (head-test $expected $head $holds)
  (check (/= $holds $wanted))
  (run-word $mode $fuel $sort $subject $rest $value $history $left $status)
  --- (run-word $mode $fuel $sort $subject (PcWord (PcGuardField $probe $expected $wanted $_visit) $rest)
        $value $history $left $status))
"#

end Mettapedia.GSLT.Compilation.LocalStrategyPaper
