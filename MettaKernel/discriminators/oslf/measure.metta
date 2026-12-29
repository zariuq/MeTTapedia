; A finite observation table over closed examples. The native reader
; supplies the representative and the outgoing edges. The consumers
; compute with classes, while the number of proofs remains available.
!(import! &self fs)
!(import! &self json)
!(import! &self oslf)
!(import! &self str)
!(import! &self system)

(= (survey:stop $why)
   (let $_ (system:write stderr (format-args "Cannot publish observations for {}\n" ($why)))
     (system:exit 1)))
(= (survey:require $why $value)
   (if $value ok (survey:stop $why)))
(= (survey:pick $rows $key)
   (case $rows
     ((() (survey:stop (sample-unlisted $key)))
      ($_ (let ($name $source $_proofs $_targets $_tests) (car-atom $rows)
            (if (== $source $key) $name (survey:pick (cdr-atom $rows) $key)))))))

(= (survey:value $test $answer)
   (case $answer
     ((established True) (refuted False) ($_ (survey:stop (sample-unsettled $test $answer))))))
(= (survey:cons $xs)
   (if (== $xs ()) Nil (Cons (car-atom $xs) (survey:cons (cdr-atom $xs)))))

; Check every question as an object of the emitted predicate language.
(= (survey:formed $module $options $sort $tests)
   (let* (($vocabulary (oslf:predicates $module "" $options))
          ($question (format-args "(typed Pred{})" ($sort)))
          ($rows (map-atom $tests $pair (let ($_name $predicate) $pair ($question $predicate 0))))
          ($types (oslf:decide-many $vocabulary "" $rows 2 ())))
     (survey:require (sample-formation $sort $types)
       (== $types (map-atom $tests $_test established)))))

(= (survey:node $module $options $sort $tests $name $term)
   (let* (($evidence (json:parse (oslf:evidence $module "" "(dia top)" $term 4 $options)))
          (ok (survey:require (sample-sort $name) (== $sort (json:get $evidence "sort"))))
          ($seen (json:array-items (json:get $evidence "observations")))
          (ok (survey:require (sample-one-source $name) (== (size-atom $seen) 1)))
          ($row (car-atom $seen))
          (ok (survey:require (sample-complete $name)
                 (and (== (json:get $row "direction") "forward") (== (json:get $row "complete") True))))
          ($key (json:get $row "term"))
          ($edges (json:array-items (json:get $row "edges")))
          ($targets (json:array-items (json:get $row "targets")))
          (ok (survey:require (sample-paired $name) (== (size-atom $edges) (size-atom $targets))))
          ($asks (map-atom $tests $pair (let ($_id $query) $pair ($query $term 5))))
          ($answers (oslf:decide-many $module "" $asks 3 $options))
          (ok (survey:require (sample-count $name) (== (size-atom $answers) (size-atom $tests))))
          ($facts (foldl-atom $tests () $acc $pair
                    (let* ((($id $_text) $pair) ($v (survey:value $id (index-atom $answers (size-atom $acc)))))
                      (union-atom $acc (($id $v)))))))
     ($name $key (size-atom $edges) (unique-atom $targets) $facts)))

(= (survey:render $view $rows $row)
   (let* ((($subject $term $proofs $children $facts) $row)
          ($class (survey:pick $rows $term))
          ($key (parse $term))
          ($targets (survey:cons (map-atom $children $dest (survey:pick $rows $dest))))
          ($entry (repr (quote (= (oslf-class $view $subject) $class))))
          ($data (repr (quote (= (oslf-state $view $class) (State $key $proofs $targets)))))
          ($truths (map-atom $facts $p
            (let ($label $answer) $p (repr (quote (= (oslf-sees $view $class $label) $answer)))))))
     (union-atom ($entry $data) $truths)))

(= (survey:table $view $module $options $sort $tests $subjects)
   (let* ((ok (survey:formed $module $options $sort $tests))
          ($rows (map-atom $subjects $subject
                   (let ($tag $source) $subject
                     (survey:node $module $options $sort $tests $tag $source))))
          (ok (survey:require (sample-subjects $view)
               (and (> (size-atom $subjects) 0) (== (size-atom $rows) (size-atom $subjects)))))
          ($asked (unique-atom (map-atom $tests $t (car-atom $t))))
          (ok (survey:require (unique-tests $view) (== (size-atom $asked) (size-atom $tests))))
          ($ids (unique-atom (map-atom $rows $r (car-atom $r))))
          (ok (survey:require (sample-distinct $view) (== (size-atom $ids) (size-atom $subjects))))
          ($keys (unique-atom (map-atom $rows $r (index-atom $r 1))))
          ($states (unique-atom (map-atom $rows $r (cdr-atom $r))))
          (ok (survey:require (sample-class-consistency $view) (== (size-atom $keys) (size-atom $states))))
          ($questions (map-atom $tests $pair (let ($label $formula) $pair
                        (repr (quote (= (oslf-question $view $label) $formula))))))
          ($initial (map-atom $subjects $pair (let ($id $term) $pair
                      (repr (quote (= (oslf-input $view $id) $term))))))
          ($lines (foldl-atom $rows (union-atom $questions $initial) $out $r
                    (union-atom $out (survey:render $view $rows $r)))))
     (str:join "\n" (unique-atom $lines))))
