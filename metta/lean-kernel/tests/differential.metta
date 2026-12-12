; The differential comparison (differential.metta) on two small files that hold one row of
; every category: each agreement, each kind of disagreement, and a name Lean writes with « ».
!(import! &self "../differential.metta")
!(df:classify "data/differential-lean.tsv" "data/differential-metta.tsv")

; agreements
!(test (df:category-of "A") (agree-ok))
!(test (df:category-of "K.term_+_") (agree-ok))
!(test (df:category-of "B") (agree-no))
!(test (df:category-of "C") (agree-out))
!(test (df:category-of "D") (agree-out))
!(test (df:category-of "L") (agree-no))
!(test (df:category-of "Q.mk") (in-block))
; undecided on the MeTTa side
!(test (df:category-of "M") (waits))
!(test (df:category-of "J") (norule))
; disagreements
!(test (df:category-of "F") (OK-LEAN-NOT-ADMITTED))
!(test (df:category-of "E") (OK-AT-OTHER-FUEL))
!(test (df:category-of "I") (RECORDS-DIFFER))
!(test (df:category-of "G") (NO-LEAN-NOT-REFUSED))
!(test (df:category-of "H") (OUT-DECIDED-WITHIN))
!(test (df:category-of "Z") (LEAN-MISSING))
!(test (df:category-of "N") (DEFECT))
; every MeTTa row has exactly one category; the wall times sum
!(test (df:count agree-ok) 2)
!(test (size-atom (collapse (match &self (df:cat $c $n $v $f) $n))) 16)
!(test (df:metta-ms) 23)
