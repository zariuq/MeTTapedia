!(import! &self (library lib_transform))

; A private space contains one instruction state. Transform consumes it
; before the next state is constructed. Instructions use exact arithmetic
; when the runner enables prefer-rationals.
(= (gslt:inference:run $code)
   (let $space (new-space)
     (gslt:inference:advance $space $code InferenceNil)))

(= (gslt:inference:advance $space $code $stack)
   (let $_ (add-atom $space (InferenceState $code $stack))
     (transform $space (take (InferenceState $remaining $current))
       (gslt:inference:execute $space $remaining $current))))

(= (gslt:inference:execute $space $code $stack)
   (case $code
     ((InferenceNil
       (case $stack
         (((InferenceCons $x InferenceNil) (InferenceValue $x))
          ($malformed InferenceMalformed))))
      ((InferenceCons (InferenceLiteral $numerator $denominator) $rest)
       (if (<= $denominator 0)
           InferenceMalformed
           (let $value (/ $numerator $denominator)
             (gslt:inference:advance $space $rest (InferenceCons $value $stack)))))
      ((InferenceCons (InferenceApply $op) $rest)
       (case $stack
         (((InferenceCons $right (InferenceCons $left $tail))
           (case (gslt:inference:arithmetic $op $left $right)
             (((InferenceValue $value)
               (gslt:inference:advance $space $rest (InferenceCons $value $tail)))
              (InferenceUndefined InferenceUndefined)
              ($malformed InferenceMalformed))))
          ($malformed InferenceMalformed))))
      ($malformed InferenceMalformed))))

(= (gslt:inference:arithmetic Add $left $right) (InferenceValue (+ $left $right)))
(= (gslt:inference:arithmetic Sub $left $right) (InferenceValue (- $left $right)))
(= (gslt:inference:arithmetic Mul $left $right) (InferenceValue (* $left $right)))
(= (gslt:inference:arithmetic Div $left $right)
   (if (== $right 0) InferenceUndefined (InferenceValue (/ $left $right))))
(= (gslt:inference:arithmetic Min $left $right)
   (InferenceValue (if (<= $left $right) $left $right)))
(= (gslt:inference:arithmetic Max $left $right)
   (InferenceValue (if (<= $left $right) $right $left)))

; Identified evidence. A replay returns the same ledger. An activity change
; is explicit and retains the inactive source's identity and payload.
(= (gslt:inference:lookup $id InferenceNil) InferenceMissing)
(= (gslt:inference:lookup $id (InferenceCons (Evidence $source $payload $active) $rest))
   (if (== $id $source) (InferenceFound $payload) (gslt:inference:lookup $id $rest)))

(= (gslt:inference:observe $ledger $id $payload)
   (case (gslt:inference:lookup $id $ledger)
     ((InferenceMissing
       (InferenceRecorded (InferenceCons (Evidence $id $payload True) $ledger)))
      ((InferenceFound $prior)
       (if (== $prior $payload) (InferenceReplay $ledger) (InferenceConflict $id))))))

(= (gslt:inference:set-active InferenceNil $id $active) (InferenceUnknown $id))
(= (gslt:inference:set-active (InferenceCons (Evidence $source $payload $active) $rest) $id $on)
   (if (== $id $source)
       (InferenceChanged (InferenceCons (Evidence $source $payload $on) $rest))
       (case (gslt:inference:set-active $rest $id $on)
         (((InferenceChanged $updated)
           (InferenceChanged (InferenceCons (Evidence $source $payload $active) $updated)))
          ((InferenceUnknown $missing) (InferenceUnknown $missing))))))

(= (gslt:inference:counts InferenceNil) (Counts 0 0))
(= (gslt:inference:counts (InferenceCons (Evidence $id (Counts $positive $negative) $active) $rest))
   (let (Counts $p $n) (gslt:inference:counts $rest)
     (if $active (Counts (+ $p $positive) (+ $n $negative)) (Counts $p $n))))

(= (gslt:inference:revise $ledger $request)
   (let $space (new-space)
     (let $_ (add-atom $space (InferenceRequest $ledger $request))
       (transform $space (take (InferenceRequest $state $operation))
         (gslt:inference:revision $state $operation)))))

(= (gslt:inference:revision $state (Observe $id $evidence))
   (gslt:inference:observe $state $id $evidence))
(= (gslt:inference:revision $state (SetActive $id $active))
   (gslt:inference:set-active $state $id $active))
