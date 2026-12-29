;; The Received Letter
;; Comm consumes a sender and a receiver on the same name.
;; The two readings agree on names and on the redex. They differ
;; on dereferencing a name supplied by this particular delivery.
!(import! &self ./oslf/observe.metta)

!(println! "The same input and two results")
!(println! (letter (key Delivery Letter)))
!(test (== (key Delivery Letter) (key Syntactic Letter)) True)
!(println! (syntactic (step-keys Syntactic Letter)))
!(println! (delivery (step-keys Delivery Letter)))
!(test (successors Syntactic Letter) (Cons Drop Nil))
!(test (successors Delivery Letter) (Cons Zero Nil))
!(test (== (step-keys Syntactic Letter) (step-keys Delivery Letter)) False)
!(test (successors Delivery Drop) Nil)
!(test (successors Syntactic Drop) Nil)
!(test (same-class Delivery Drop Zero) False)
!(test (sees Delivery Letter ReachesZero) True)
!(test (sees Delivery Drop ReachesZero) False)

!(println! "Quoting a drop recovers the name. The matcher can use that equation.")
!(test (same-class Channel ZeroName SpelledName) True)
!(test (same-class Literal Letter Renamed) False)
!(test (same-class Delivery Letter Renamed) True)
!(test (sees Literal Renamed RootComm) False)
!(test (sees Syntactic Renamed RootComm) True)
!(test (successors Delivery Renamed) (Cons Zero Nil))
!(println! "Quoting a drop can preserve the channel. Delivering its payload can change the process.")
