; Typing lemmas proved in Egal by hand.
;
;   cetta --lang petta splice.metta facts DIR OUT        writes (TypingProof Lean_X) for each DIR/Lean_X_In.mgproof
;                                                         and (LemmaProof Lean_X) for each DIR/Lean_X_proof.mgproof
;   cetta --lang petta splice.metta splice DIR FILE...   replaces each line "PROOF-FILE NAME" with DIR/NAME.mgproof
;
; The statements are generated from the functions' declared types, and from
; the statements of the theorems that Lean's proof terms cite; only the proofs
; are written by hand, in proofs/functions/.  A marker without its proof file
; is an error (exit status 1).

!(import! &self fs)
!(import! &self str)
!(import! &self system)

(= (append-lists $xs $ys) (if (== $xs ()) $ys (cons-atom (car-atom $xs) (append-lists (cdr-atom $xs) $ys))))

; The names of a directory's entries.
(= (entries $owner $acc)
   (case (fs:next-entry $owner)
     (((fs:entry $name $kind $i) (entries $owner (cons-atom $name $acc)))
      ($_ (let $closed (fs:close $owner) $acc)))))

; Names in byte order (insertion sort).
(= (insert-name $x $ys)
   (if (== $ys ()) ($x)
       (if (< (str:compare $x (car-atom $ys)) 0) (cons-atom $x $ys)
           (cons-atom (car-atom $ys) (insert-name $x (cdr-atom $ys))))))
(= (sort-names $xs) (if (== $xs ()) () (insert-name (car-atom $xs) (sort-names (cdr-atom $xs)))))

(= (proof-names $names)
   (if (== $names ()) ()
       (let* (($n (car-atom $names)) ($rest (proof-names (cdr-atom $names))))
         (if (str:ends-with $n "_In.mgproof")
             (cons-atom (str:byte-slice $n 0 (- (str:byte-length $n) 11)) $rest)
             $rest))))
(= (lemma-names $names)
   (if (== $names ()) ()
       (let* (($n (car-atom $names)) ($rest (lemma-names (cdr-atom $names))))
         (if (str:ends-with $n "_proof.mgproof")
             (cons-atom (str:byte-slice $n 0 (- (str:byte-length $n) 14)) $rest)
             $rest))))

(= (write-facts $dir $out)
   (let* (($all (entries (fs:open-directory $dir) ()))
          ($names (sort-names (proof-names $all))) ($lemmas (sort-names (lemma-names $all))))
     (fs:write $out (str:join "" (append-lists (fact-lines "TypingProof" $names)
                                   (append-lists (assumes-lines $dir $names) (fact-lines "LemmaProof" $lemmas)))))))
(= (fact-lines $kind $ns)
   (if (== $ns ()) ()
       (cons-atom (format-args "({} {})\n" ($kind (car-atom $ns))) (fact-lines $kind (cdr-atom $ns)))))
; The variables a typing proof introduces without assuming their membership: its opening
; steps (let x. or let x y., and assume H: x :e A. or assume H: nat_p u.) in order, each
; let's variables counted from 0; a variable no assume of the opening steps names is bare.
; The statement states no premise for a proof argument whose variable is bare.
(= (assumes-lines $dir $names)
   (if (== $names ()) ()
       (let* (($n (car-atom $names))
              ($words (str:split-whitespace (fs:read-text (format-args "{}/{}_In.mgproof" ($dir $n)))))
              ($intro (opening $words () ())))
         (append-lists (bare-lines $n (car-atom $intro) (car-atom (cdr-atom $intro)) 0) (assumes-lines $dir (cdr-atom $names))))))
; (LETS ASSUMED): the variables in order (last first) and the names assumed.
(= (opening $ws $lets $assumed)
   (if (== $ws ()) ($lets $assumed)
       (if (== (car-atom $ws) "let") (opening-let (cdr-atom $ws) $lets $assumed)
           (if (== (car-atom $ws) "assume") (opening-assume (cdr-atom $ws) $lets $assumed)
               ($lets $assumed)))))
(= (opening-let $ws $lets $assumed)
   (if (== $ws ()) ($lets $assumed)
       (let $w (car-atom $ws)
         (case (str:find $w ":")
           (((TextNotFound $_)
             (if (str:ends-with $w ".")
                 (opening (cdr-atom $ws) (cons-atom (str:byte-slice $w 0 (- (str:byte-length $w) 1)) $lets) $assumed)
                 (opening-let (cdr-atom $ws) (cons-atom $w $lets) $assumed)))
            ; a typed variable (let F:set -> set.): its name, its type to the full stop
            ($at (opening (claim-end $ws) (cons-atom (str:byte-slice $w 0 (typed-name-end $at)) $lets) $assumed)))))))
(= (typed-name-end $at) (case $at (((TextAt $i) $i) ($i $i))))
(= (opening-assume $ws $lets $assumed)
   (if (== $ws ()) ($lets $assumed)
       (let* (($t1 (cdr-atom $ws)) ($x (if (== $t1 ()) None (assumed-name $t1))))
         (opening (claim-end $ws) $lets (if (== $x None) $assumed (cons-atom $x $assumed))))))
; "x :e A" or "nat_p u": the variable the claim is about.
(= (assumed-name $t1)
   (if (== (car-atom $t1) "nat_p") (if (== (cdr-atom $t1) ()) None (strip-dot (car-atom (cdr-atom $t1))))
       (if (== (cdr-atom $t1) ()) None (if (== (car-atom (cdr-atom $t1)) ":e") (car-atom $t1) None))))
(= (strip-dot $w) (if (str:ends-with $w ".") (str:byte-slice $w 0 (- (str:byte-length $w) 1)) $w))
; The words after an assume's claim: past the word that ends it with a full stop.
(= (claim-end $ws)
   (if (== $ws ()) () (if (str:ends-with (car-atom $ws) ".") (cdr-atom $ws) (claim-end (cdr-atom $ws)))))
(= (bare-lines $n $lets $assumed $i)
   (bare-in $n (reverse-list $lets ()) $assumed 0))
(= (bare-in $n $vs $assumed $i)
   (if (== $vs ()) ()
       (let $rest (bare-in $n (cdr-atom $vs) $assumed (+ $i 1))
         (if (member-name (car-atom $vs) $assumed) $rest
             (cons-atom (format-args "(TypingProofUnassumed {} {})\n" ($n $i)) $rest)))))
(= (member-name $x $xs) (if (== $xs ()) False (if (== (car-atom $xs) $x) True (member-name $x (cdr-atom $xs)))))
(= (reverse-list $xs $acc) (if (== $xs ()) $acc (reverse-list (cdr-atom $xs) (cons-atom (car-atom $xs) $acc))))

; Each marker line is replaced by its proof, without its final newlines.
(= (strip-newlines $t)
   (if (str:ends-with $t "\n") (strip-newlines (str:byte-slice $t 0 (- (str:byte-length $t) 1))) $t))
(= (spliced $dir $lines)
   (if (== $lines ()) ()
       (let* (($l (car-atom $lines)) ($rest (spliced $dir (cdr-atom $lines))))
         (if (str:starts-with $l "PROOF-FILE ")
             (let* (($name (car-atom (cdr-atom (str:split-whitespace $l))))
                    ($path (format-args "{}/{}.mgproof" ($dir $name))))
               (if (fs:exists $path) (cons-atom (strip-newlines (fs:read-text $path)) $rest)
                   (let $_e (system:write stderr (format-args "splice: no proof file for {}\n" ($name))) (system:exit 1))))
             (cons-atom $l $rest)))))
(= (splice-file $dir $path)
   (fs:write $path (str:join "\n" (spliced $dir (str:split "\n" (fs:read-text $path))))))
(= (splice-all $dir $paths)
   (if (== $paths ()) () (let $done (splice-file $dir (car-atom $paths)) (splice-all $dir (cdr-atom $paths)))))

!(let* (($args (system:args)) ($mode (car-atom $args)) ($dir (car-atom (cdr-atom $args))) ($rest (cdr-atom (cdr-atom $args))))
   (if (== (format-args "{}" ($mode)) "facts") (write-facts $dir (car-atom $rest))
   (if (== (format-args "{}" ($mode)) "splice") (splice-all $dir $rest)
       (let $_e (system:write stderr "usage: splice.metta facts DIR OUT | splice DIR FILE...\n") (system:exit 1)))))
