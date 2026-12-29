;; A Petri transition consumes one A and one B in either order. The
;; marking is a bag. An extra A survives the step.
!(import! &self ./observe.metta)

!(println! "Both spellings of each endpoint give the same marking")
!(test (same-class Marking BA AB) True)
!(test (same-class Marking DC CD) True)
!(test (sees Marking BA ProducesDC) True)
!(test (successors Marking BA) (Cons CD Nil))
!(test (successors Marking CD) (Cons AD Nil))
!(test (sees Marking DC Recycles) True)
!(test (sees Marking A ConsumesAB) False)

!(println! "Counting copies distinguishes the extra token")
!(test (same-class Marking AAB AB) False)
!(test (sees Marking AAB ConsumesAB) True)
!(test (sees Marking AAB ProducesDC) False)
;; The two choices of A are different firings with one target class.
!(test (proofs Marking AB) 1)
!(test (proofs Marking AAB) 2)
!(test (successors Marking AAB) (Cons ACD Nil))
!(test (successors Marking ACD) (Cons AAD Nil))
