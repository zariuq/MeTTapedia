;; Two Spellings, One Process
;; Compare the input as written, the head of the chosen representative,
;; and the existence of a presentation in the equation class.
!(import! &self ./oslf/observe.metta)

(= (at-three $q)
   (($q Drop) ($q Wrapped) ($q Respelled)))
(= (spelling $name) (key Literal $name))
(= (outer-drop $name) (sees Literal $name DropHead))
(= (deep-drop $name) (sees Literal $name DropQuoteDrop))
(= (normal-key $name) (key Syntactic $name))
(= (selected-spelling $name) (spelling (oslf-class Syntactic $name)))
(= (normal-drop $name) (outer-drop (oslf-class Syntactic $name)))
(= (normal-deep $name) (deep-drop (oslf-class Syntactic $name)))
(= (possible-deep $name) (sees Syntactic $name DropQuoteDrop))

!(println! (spellings (at-three spelling)))
!(test (same-class Syntactic Drop Wrapped) True)
!(test (same-class Syntactic Drop Respelled) True)
!(test (at-three outer-drop) (True False True))
!(test (at-three deep-drop) (False False True))
;; Check that the input selected to name each class really is its normal form.
!(test (at-three normal-key) (at-three selected-spelling))
!(test (at-three normal-drop) (True True True))
!(test (at-three normal-deep) (False False False))
!(test (at-three possible-deep) (True True True))
!(println! (chosen-representative (at-three normal-deep)))
!(println! (some-equivalent-spelling (at-three possible-deep)))

!(println! "Moving the redex under parallel composition changes the literal root.")
!(test (same-class Syntactic Letter Nested) True)
!(test (sees Literal Letter RootComm) True)
!(test (sees Literal Nested RootComm) False)
!(test (sees Syntactic Letter RootComm) True)
!(test (sees Syntactic Nested RootComm) True)
!(test (same-class Delivery Letter Nested) True)
!(println! (literal-step (sees Literal Letter RootComm) (sees Literal Nested RootComm)))
!(println! (step-on-classes (sees Syntactic Letter RootComm) (sees Syntactic Nested RootComm)))
