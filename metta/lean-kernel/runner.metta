; The Lean kernel module run over a lean4export file, declaration by declaration, in the
; file's order (the export writes every constant after those it mentions).
;
; The environment is the space's (lk:const NAME RECORD) atoms: a constant is added when its
; declaration is admitted. add-atom stores its argument as written, so every part is bound
; by let before it is stored. A declaration is checked by (lk:check DECL FUEL), which the kernel
; module's binding defines, giving (lk:verdict ok RECORDS), (lk:verdict no MESSAGE),
; (lk:verdict out) or (lk:verdict norule); the fuel climbs the ladder 16, 32, 64 as in
; PreludeRun, and the end of the fuel at 64 is reported apart, never as a refusal. "norule"
; is a query the module has no rule for: neither a refusal nor the end of the fuel.
; The quotient's four constants are one declaration, the first quot line; the others are
; reported "inblock". An admitted declaration whose records differ from the export's is
; reported with the detail "records-differ".
;
; An inductive block is checked as the others are (Spec's checkB); once admitted, its records are
; Spec's (the module's decl.infos), compared with the export's whatever their order.
;
; Every admitted declaration adds its equations (the module's decl.eqns), as PreludeRun's
; eqL := st.eqL ++ d.eqns, held by the host under their heads (binding.metta); what follows is
; checked with them. When the module gives no equations for a declaration, its
; detail says "eqns-unknown".
;
; Output, one line per declaration, tab-separated: SEQ KIND NAME VERDICT FUEL DETAIL, where
; VERDICT is ok, no, out, norule, defect (the module's answer is not one verdict), waits (a
; constant it mentions was not admitted) or inblock.

!(import! &self "reader.metta")

(= (lk:lookup $n) (match &self (lk:const $n $ci) $ci))
(= (lk:admitted $n) (not (== (collapse (lk:lookup $n)) ())))

(= (lk:admit-all $records)
   (if (== $records ()) done
       (let $r (car-atom $records)
         (let $n (lk:record-name $r)
           (let $stored (add-atom &self (lk:const $n $r))
             (lk:admit-all (cdr-atom $records)))))))

; The names the logic refers to by key, Spec's constants natName, quotName, ...: each found by
; its text among the export's names, before any declaration is checked. A name the export lacks
; gets a fresh id (past the export's largest name id, plus the key's position), so that, like
; Spec's total constants, it names no record.
(= (lk:key-texts)
   (((kn:nat) "Nat") ((kn:natZero) "Nat.zero") ((kn:natSucc) "Nat.succ")
    ((kn:bool) "Bool") ((kn:boolTrue) "Bool.true") ((kn:boolFalse) "Bool.false")
    ((kn:natAdd) "Nat.add") ((kn:natSub) "Nat.sub") ((kn:natMul) "Nat.mul") ((kn:natPow) "Nat.pow")
    ((kn:natShiftLeft) "Nat.shiftLeft") ((kn:natBeq) "Nat.beq") ((kn:natBle) "Nat.ble")
    ((kn:string) "String") ((kn:stringOfList) "String.ofList") ((kn:char) "Char")
    ((kn:charOfNat) "Char.ofNat") ((kn:list) "List") ((kn:listNil) "List.nil") ((kn:listCons) "List.cons")
    ((kn:eq) "Eq") ((kn:quot) "Quot") ((kn:quotMk) "Quot.mk") ((kn:quotLift) "Quot.lift")
    ((kn:quotInd) "Quot.ind")))

; The export id of the name whose string components are PARTS after the prefix PRE.
(= (lk:name-id-walk $pre $parts)
   (if (== $parts ()) (lk:some $pre)
       (let $s (car-atom $parts)
         (let $ids (collapse (match &self (lk:n $i $pre $s) $i))
           (if (== $ids ()) (lk:none) (lk:name-id-walk (car-atom $ids) (cdr-atom $parts)))))))
(= (lk:name-id-of $text) (lk:name-id-walk 0 (str:split "." $text)))

(= (lk:max-of $xs $m)
   (if (== $xs ()) $m (let $x (car-atom $xs) (lk:max-of (cdr-atom $xs) (if (> $x $m) $x $m)))))
(= (lk:max-name-id)
   (lk:max-of (collapse (superpose ((match &self (lk:n $i $p $s) $i) (match &self (lk:nn $j $q $k) $j)))) 0))

; The keys the module asks by (lk:lean-name KEY NAME), a fresh id for each the export lacks;
; (lk:fresh-base B) past all of them, for the host's fresh names; and the type annotations the
; reader consumes, (lk:annotation NAME ARITY), for those the export names.
(= (lk:install-keys)
   (let $fresh (+ 1 (lk:max-name-id))
     (let $keys (lk:install-keys-from (lk:key-texts) 0 $fresh)
       (let $base (+ $fresh (size-atom (lk:key-texts)))
         (let $b (add-atom &self (lk:fresh-base $base))
           (lk:install-annotations (lk:annotation-texts)))))))

(= (lk:annotation-texts) (("optParam" 2) ("autoParam" 2) ("outParam" 1) ("semiOutParam" 1)))
(= (lk:install-annotations $as)
   (if (== $as ()) done
       (let ($text $arity) (car-atom $as)
         (let $stored (case (lk:name-id-of $text)
                        (((lk:some $id) (let $n (lk:name $id) (add-atom &self (lk:annotation $n $arity))))
                         ((lk:none) absent)))
           (lk:install-annotations (cdr-atom $as))))))
(= (lk:install-keys-from $ks $i $fresh)
   (if (== $ks ()) done
       (let ($k $text) (car-atom $ks)
         (let $id (case (lk:name-id-of $text) (((lk:some $x) $x) ((lk:none) (+ $fresh $i))))
           (let $n (lk:name $id)
             (let $a (add-atom &self (lk:lean-name $k $n))
               (lk:install-keys-from (cdr-atom $ks) (+ $i 1) $fresh)))))))

(= (lk:record-name $r) (index-atom $r 1))

(= (lk:member $x $xs)
   (if (== $xs ()) False (if (== (car-atom $xs) $x) True (lk:member $x (cdr-atom $xs)))))

; The constants a term mentions that are not admitted, as a tuple of names, without repeats.
(= (lk:missing $e $acc)
   (case $e
     (((e:const $n $us) (if (or (lk:admitted $n) (lk:member $n $acc)) $acc (cons-atom $n $acc)))
      ((e:app $f $a) (lk:missing $a (lk:missing $f $acc)))
      ((e:lam $t $b) (lk:missing $b (lk:missing $t $acc)))
      ((e:pi $t $b) (lk:missing $b (lk:missing $t $acc)))
      ((e:let $t $v $b) (lk:missing $b (lk:missing $v (lk:missing $t $acc))))
      ((e:proj $n $k $s) (lk:missing $s $acc))
      ($other $acc))))

(= (lk:missing-of $kind $f)
   (if (== $kind "inductive") (lk:block-missing $f)
       (let $t (lk:missing (lk:type-of $f) ())
         (if (== (json:get $f "value") JsonNull) $t (lk:missing (lk:value-of $f) $t)))))

; The constants a block's type formers and constructors mention, other than the block's own.
(= (lk:block-missing $f)
   (let (JsonArray $ts) (json:get $f "types")
     (let (JsonArray $cs) (json:get $f "ctors")
       (let $own (collapse (superpose ((let $t (superpose $ts) (lk:name (json:get $t "name")))
                                       (let $c (superpose $cs) (lk:name (json:get $c "name"))))))
         (lk:without $own (lk:missing-all (union-atom $ts $cs) ()))))))
(= (lk:missing-all $rs $acc)
   (if (== $rs ()) $acc
       (let $r (car-atom $rs)
         (lk:missing-all (cdr-atom $rs) (lk:missing (lk:expr (lk:params $r) (json:get $r "type")) $acc)))))
(= (lk:without $own $ns)
   (if (== $ns ()) ()
       (let $n (car-atom $ns)
         (let $rest (lk:without $own (cdr-atom $ns))
           (if (lk:member $n $own) $rest (cons-atom $n $rest))))))

(= (lk:label $kind $f)
   (if (== $kind "inductive")
       (let (JsonArray $ts) (json:get $f "types") (lk:name-text (json:get (car-atom $ts) "name")))
       (lk:name-text (json:get $f "name"))))

(= (lk:climb $decl $fuels)
   (let $fuel (car-atom $fuels)
     (let $v (lk:check $decl $fuel)
       (case $v
         (((lk:verdict out)
           (if (== (cdr-atom $fuels) ()) (lk:result out $fuel "") (lk:climb $decl (cdr-atom $fuels))))
          ((lk:verdict ok $records) (lk:result ok $fuel $records))
          ((lk:verdict no $message) (lk:result no $fuel $message))
          ((lk:verdict norule) (lk:result norule $fuel ""))
          ((lk:verdict defect $message) (lk:result defect $fuel $message)))))))

(= (lk:line $seq $kind $label $verdict $fuel $detail)
   (println! (format-args "{}\t{}\t{}\t{}\t{}\t{}" ($seq $kind $label $verdict $fuel $detail))))

(= (lk:step $seq $kind $f $ladder)
   (let (lk:outcome $verdict $fuel $detail) (lk:decide $kind $f $ladder)
     (lk:line $seq $kind (lk:label $kind $f) $verdict $fuel $detail)))

; A quotient line after the first: the quotient's constants are admitted together.
(= (lk:quot-done $kind $f)
   (if (== $kind "quot") (lk:admitted (lk:name (json:get $f "name"))) False))

; A declaration line decided, and admitted when it is: (lk:outcome VERDICT FUEL DETAIL).
(= (lk:decide $kind $f $ladder)
   (let $missing (lk:missing-of $kind $f)
     (if (not (== $missing ()))
         (lk:outcome waits 0 (size-atom $missing))
         (if (lk:quot-done $kind $f)
             (lk:outcome inblock 0 "")
             (let $decl (lk:decl $kind $f)
               (case (lk:climb $decl $ladder)
                 (((lk:result ok $fuel $records)
                   (let $done (lk:admit-all $records)
                     (let $eqns (lk:install-eqns $decl)
                       (lk:outcome ok $fuel (lk:detail (lk:compare $kind $f $records) $eqns)))))
                  ((lk:result $verdict $fuel $detail) (lk:outcome $verdict $fuel $detail)))))))))

; An admission's detail: the records' comparison, and "eqns-unknown" when the module could not
; give the declaration's equations (what follows is then checked without them).
(= (lk:detail $compare $eqns)
   (if (== $eqns installed) $compare
       (if (== $compare "") "eqns-unknown" (format-args "{} eqns-unknown" ($compare)))))

; The admitted records against the export's; the quotient's four records stand for four lines.
(= (lk:compare $kind $f $records)
   (if (== $kind "quot") ""
       (let $exported (lk:records $kind $f)
         (if (lk:same-records $records $exported) "" "records-differ"))))
(= (lk:same-records $a $b)
   (and (== (size-atom $a) (size-atom $b)) (lk:all-in $a $b)))
(= (lk:all-in $a $b)
   (if (== $a ()) True (and (lk:member (car-atom $a) $b) (lk:all-in (cdr-atom $a) $b))))

(= (lk:run-decls $ds $ladder)
   (if (== $ds ()) done
       (let (lk:d $s $k $f) (car-atom $ds)
         (let $done (lk:step $s $k $f $ladder) (lk:run-decls (cdr-atom $ds) $ladder)))))

; Run the kernel over an export file, each declaration climbing the fuel LADDER (a list of
; naturals, smallest first) while its check runs out of fuel; lk:run climbs Spec's 16, 32, 64.
(= (lk:run-ladder $path $ladder)
   (let $n (lk:ingest-file $path)
     (let $keys (lk:install-keys) (lk:run-decls (lk:decls) $ladder))))
(= (lk:run $path) (lk:run-ladder $path (16 32 64)))
