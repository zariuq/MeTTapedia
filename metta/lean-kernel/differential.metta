; The MeTTa kernel's verdicts against Spec.Check's, declaration by declaration.
;
; LEAN is PreludeRun's TSV: Spec.Check over an imported environment, one row per kernel group,
;   columns  seq name kind class fuel ms size detail,  kind admitted / pending / refused, fuel the
;   rung of the ladder the verdict was reached at ("-" when none).
; METTA is the runner's TSV (lk:run-ladder, each line stamped with its wall time):
;   columns  ms_total ms seq kind name verdict fuel detail,  verdict ok / no / out / norule /
;   defect / waits / inblock.
; Lines starting with "#" are headers on both sides. Rows are joined by name; Lean writes a name
; component that is not an identifier between « and », which are dropped before the join.
;
; The kernel computes Spec.Check's value, fuel included. So a declaration both sides decide is
; decided the same way at the same fuel, and an `out` at the MeTTa ladder's fuel F agrees with a
; Lean verdict reached above F. The categories that agree:
;   agree-ok                ok at F, Lean admitted at F, records equal to the export's
;   agree-no                refused on both sides
;   agree-out               out at F, Lean pending, or decided above F
;   in-block                a quotient line after the first, admitted with the first
; Those the MeTTa side did not decide, whatever Lean's verdict:
;   waits                   a constant it mentions was not admitted on the MeTTa side
;   norule                  the module has no rule for some step: a part of Spec.Check not yet mirrored
; Those that disagree, in upper case:
;   OK-LEAN-NOT-ADMITTED    admitted here, not by Spec.Check
;   OK-AT-OTHER-FUEL        admitted at a different fuel
;   RECORDS-DIFFER          admitted, with records other than the export's
;   NO-LEAN-NOT-REFUSED     refused here, not by Spec.Check
;   OUT-DECIDED-WITHIN      out at F, Lean decided at or below F
;   LEAN-MISSING            no Lean row of that name
;   DEFECT                  the module answered what it should not (several answers, no records)
;
;   !(df:compare "LEAN.tsv" "METTA.tsv")

!(import! &self fs)
!(import! &self str)
!(import! &self json)

(= (df:text $path)
   (let $owner (fs:open-read $path)
     (let (fs:chunk $text $offset) (fs:read-chunk $owner 268435456)
       (let $closed (fs:close $owner) $text))))

(= (df:lines $path) (str:split "\n" (df:text $path)))

(= (df:header $l) (if (== $l "") True (str:starts-with $l "#")))

(= (df:plain $name) (str:join "" (str:split "»" (str:join "" (str:split "«" $name)))))

(= (df:fuel $s) (if (== $s "-") 0 (json:parse $s)))

(= (df:field $fs $i) (if (< $i (size-atom $fs)) (index-atom $fs $i) ""))

; ---- loading

(= (df:load $side $lines)
   (if (== $lines ()) done
       (let $l (car-atom $lines)
         (let $done (if (df:header $l) skip (df:row $side (str:split "\t" $l)))
           (df:load $side (cdr-atom $lines))))))

(= (df:row lean $fs)
   (if (== (df:field $fs 0) "seq") skip
       (let $name (df:plain (df:field $fs 1))
         (let $kind (df:field $fs 2)
           (let $cls (df:field $fs 3)
             (let $fuel (df:fuel (df:field $fs 4))
               (add-atom &self (df:lean $name $kind $cls $fuel))))))))

(= (df:row metta $fs)
   (if (== (df:field $fs 0) "ms_total") skip
       (let $name (df:field $fs 4)
         (let $verdict (df:field $fs 5)
           (let $fuel (df:fuel (df:field $fs 6))
             (let $detail (df:field $fs 7)
               (let $ms (json:parse (df:field $fs 1))
                 (add-atom &self (df:metta $name $verdict $fuel $detail $ms)))))))))

; ---- the categories

(= (df:category $v $mf $detail none $lf) LEAN-MISSING)
(= (df:category $v $mf $detail (lean $lk $lf2) $lf)
   (if (== $v "inblock") in-block
   (if (== $v "waits") waits
   (if (== $v "norule") norule
   (if (== $v "defect") DEFECT
   (if (== $v "ok")
       (if (== $lk "admitted")
           (if (== $mf $lf2) (if (== $detail "records-differ") RECORDS-DIFFER agree-ok) OK-AT-OTHER-FUEL)
           OK-LEAN-NOT-ADMITTED)
   (if (== $v "no")
       (if (== $lk "refused") agree-no NO-LEAN-NOT-REFUSED)
   (if (== $v "out")
       (if (== $lk "pending") agree-out (if (> $lf2 $mf) agree-out OUT-DECIDED-WITHIN))
       UNKNOWN-VERDICT))))))))

(= (df:lean-of $name)
   (let $rows (collapse (match &self (df:lean $name $k $c $f) (lean $k $f)))
     (if (== $rows ()) none (car-atom $rows))))

(= (df:classify-all $rows)
   (if (== $rows ()) done
       (let ($name $v $mf $detail) (car-atom $rows)
         (let $cat (df:category $v $mf $detail (df:lean-of $name) 0)
           (let $done (add-atom &self (df:cat $cat $name $v $mf))
             (df:classify-all (cdr-atom $rows)))))))

; ---- the report

(= (df:count $cat) (size-atom (collapse (match &self (df:cat $cat $n $v $f) $n))))

(= (df:sum $xs) (if (== $xs ()) 0 (+ (car-atom $xs) (df:sum (cdr-atom $xs)))))

(= (df:print-counts $cats)
   (if (== $cats ()) done
       (let $c (car-atom $cats)
         (let $done (println! (format-args "{}\t{}" ($c (df:count $c))))
           (df:print-counts (cdr-atom $cats))))))

(= (df:print-rows $cats)
   (if (== $cats ()) done
       (let $c (car-atom $cats)
         (let $rows (collapse (match &self (df:cat $c $n $v $f) ($n $v $f)))
           (let $done (df:print-each $c $rows) (df:print-rows (cdr-atom $cats)))))))

(= (df:print-each $c $rows)
   (if (== $rows ()) done
       (let ($n $v $f) (car-atom $rows)
         (let $lean (df:lean-of $n)
           (let $done (println! (format-args "{}\t{}\t{} at {}\tLean: {}" ($c $n $v $f $lean)))
             (df:print-each $c (cdr-atom $rows)))))))

(= (df:agreeing) (agree-ok agree-no agree-out in-block))
(= (df:undecided) (waits norule))
(= (df:disagreeing)
   (OK-LEAN-NOT-ADMITTED OK-AT-OTHER-FUEL RECORDS-DIFFER NO-LEAN-NOT-REFUSED OUT-DECIDED-WITHIN
    LEAN-MISSING DEFECT UNKNOWN-VERDICT))

(= (df:metta-rows) (collapse (match &self (df:metta $n $v $f $d $t) ($n $v $f $d))))
(= (df:metta-ms) (df:sum (collapse (match &self (df:metta $n $v $f $d $t) $t))))
(= (df:lean-count) (size-atom (collapse (match &self (df:lean $n $k $c $f) $n))))

(= (df:category-of $name) (collapse (match &self (df:cat $c $name $v $f) $c)))

; Load both files and put every MeTTa row in its category, as (df:cat CATEGORY NAME VERDICT FUEL).
(= (df:classify $lean $metta)
   (let $a (df:load lean (df:lines $lean))
     (let $b (df:load metta (df:lines $metta))
       (df:classify-all (df:metta-rows)))))

(= (df:compare $lean $metta)
   (let $c (df:classify $lean $metta)
     (let $p1 (println! (format-args "rows\tLean {}\tMeTTa {}\tMeTTa ms {}"
                          ((df:lean-count) (size-atom (df:metta-rows)) (df:metta-ms))))
       (let $p2 (df:print-counts (df:agreeing))
         (let $p3 (df:print-counts (df:undecided))
           (let $p4 (df:print-counts (df:disagreeing))
             (let $p5 (df:print-rows (df:disagreeing))
               (df:print-rows (norule)))))))))
