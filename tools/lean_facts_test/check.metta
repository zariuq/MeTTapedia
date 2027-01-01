; Checks what lean_facts.lean writes for Cases.lean. TEST is this folder, WORK an empty one. In the
; folder of a Lean project, so that its version of Lean is used:
;   lean -R TEST -o WORK/Cases.olean -i WORK/Cases.ilean TEST/Cases.lean
;   LEAN_PATH=WORK lean --run TEST/../lean_facts.lean --out WORK Cases
;   cp TEST/check.metta WORK/complete && cd WORK/complete && cetta --lang petta check.metta
; The second command reports that the statement of Cases.wide has its repeated parts written once.
; `test` compares up to the names of variables and stops at the first difference.

!(import! &facts Cases)
!(import! &self fs)

; Every line is one atom.
!(test (length (collapse (get-atoms &facts))) (size-atom (fs:read-lines "Cases.metta")))
!(test (collapse (match &facts (module "Cases" $version $digest) yes)) (yes))
!(test (collapse (match &facts (import "Cases" $module $access) ($module $access)))
  (("Init" public) ("Lean.Elab.Command" private)))

; The expected statements are atoms of this file. They are not written as arguments of `test`, because
; an argument is evaluated, and `forall` and `let` are functions of MeTTa.
(= (check-statement $name)
   (test (match &facts (statement "Cases" $name $conclusion $binders) ($conclusion $binders))
         (match &self (expected $name $conclusion $binders) ($conclusion $binders))))

(expected "Cases.sum_comm"
  (Eq Nat (HAdd.hAdd Nat Nat Nat $i $x $y) (HAdd.hAdd Nat Nat Nat $j $y $x))
  ((explicit $x Nat) (explicit $y Nat)))

; Constants with the names of words in the format, and names that are no plain symbols.
(expected "words_of_the_format" (Eq Nat ((const "bound") (const "const")) (const "part")) ())
(expected "Cases.odd_names"
  (Eq Nat (HAdd.hAdd Nat Nat Nat $i (const "Cases.«two words»") (const "Cases.«(paren)»"))
          (const "Cases.«\"quote\"»")) ())
(expected "Cases.more_odd_names"
  (Eq Nat
    (HAdd.hAdd Nat Nat Nat $i (HAdd.hAdd Nat Nat Nat $j (HAdd.hAdd Nat Nat Nat $k
      (const "Cases.«semi;colon»") Cases.«back\slash») Cases.«$dollar») Cases.«1»)
    (HAdd.hAdd Nat Nat Nat $l Cases.«!» (OfNat.ofNat Nat 14 $m))) ())

; Instance arguments, also of a variable, and of a variable whose type hides them in a definition.
(expected "Cases.instances"
  (Eq $α (HAdd.hAdd $α $α $α $i (HMul.hMul $α $α $α $j $a $b) $c)
         (HAdd.hAdd $α $α $α $k $c (HMul.hMul $α $α $α $l $a $b)))
  ((implicit $α Type) (instance $add (Add $α)) (instance $mul (Mul $α))
   (explicit $a $α) (explicit $b $α) (explicit $c $α)
   (explicit $h (forall $α (forall $α (Eq $α (HAdd.hAdd $α $α $α $m (bound 1) (bound 0))
                                             (HAdd.hAdd $α $α $α $n (bound 0) (bound 1))))))))
(expected "Cases.instance_of_variable"
  (Eq Nat ($f Nat $i) ($f Nat $j)) ((explicit $f (forall Type (-> (Inhabited (bound 0)) (bound 0))))))
(expected "Cases.instance_behind_definition"
  (Eq Nat ($f Nat $i) ($f Nat $j)) ((explicit $f Cases.Chooser)))

; Binders: unused ones, two of one name, dependent ones inside, all four kinds, `let`.
(expected "Cases.unused"
  (Eq Nat $n $n) ((explicit $n Nat) (explicit $m Nat) (explicit $h (Eq Nat $m $m))))
(expected "Cases.same_name"
  (Eq Bool $y $y) ((explicit $x Nat) (explicit $h (Eq Nat $x $x)) (explicit $y Bool)))
(expected "Cases.named_i"
  (Eq Nat (HAdd.hAdd Nat Nat Nat $a $i $i) (HAdd.hAdd Nat Nat Nat $b $i $i)) ((explicit $i Nat)))
(expected "Cases.inner"
  (Exists Nat (fun Nat ($P (bound 0) (OfNat.ofNat Nat 0 $i))))
  ((explicit $P (-> Nat (-> Nat Prop)))
   (explicit $h (forall Nat (-> ($P (bound 0) (bound 0))
     (Exists Nat (fun Nat (And ($P (bound 0) (bound 1)) (forall Nat ($P (bound 0) (bound 1)))))))))
   (explicit $start ($P (OfNat.ofNat Nat 0 $j) (OfNat.ofNat Nat 0 $k)))))
(expected "Cases.strict"
  (Eq Nat $m $n) ((strict $n Nat) (implicit $m Nat) (explicit $h (Eq Nat $n $m))))
(expected "Cases.local_value"
  (Eq Nat (let Nat (OfNat.ofNat Nat 2 $i) (HAdd.hAdd Nat Nat Nat $j (bound 0) (bound 0)))
          (OfNat.ofNat Nat 4 $k)) ())

; Literals and sorts.
(expected "Cases.large_number"
  (Eq Nat (OfNat.ofNat Nat 123456789012345678901234567890 $i)
    (HAdd.hAdd Nat Nat Nat $j (OfNat.ofNat Nat 123456789012345678901234567889 $k) (OfNat.ofNat Nat 1 $l))) ())
(expected "Cases.text" (Eq String "a \"b\" \\ \n(;" "a \"b\" \\ \n(;") ())
(expected "Cases.sorts"
  $p ((explicit $α (Sort "u + 1")) (explicit $β (Sort "v")) (explicit $p Prop)
      (explicit $a $α) (explicit $b $β) (explicit $h $p)))

; As many results as expected statements: none is missing in the file.
!(test (length (collapse (match &self (expected $name $c $b) (check-statement $name))))
       (length (collapse (match &self (expected $name $c $b) $name))))

; A goal finds the theorem, the wrong goal does not. A theorem whose conclusion is a variable fits
; every goal, so such theorems are found as well.
(= (found $goal) (collapse (match &facts (statement "Cases" $name $goal $binders) $name)))
!(test (is-member "Cases.sum_comm" (found (Eq Nat (HAdd.hAdd Nat Nat Nat $i a b) (HAdd.hAdd Nat Nat Nat $j b a)))) true)
!(test (is-member "Cases.sum_comm" (found (Eq Nat (HAdd.hAdd Nat Nat Nat $i a b) (HAdd.hAdd Nat Nat Nat $j a c)))) false)
!(test (found (Eq Int 1 2)) (found Nothing))
!(test (is-member "Cases.sorts" (found Nothing)) true)

; A statement of millions of terms has its repeated parts written once. Its outer form is still found.
!(test (is-member "Cases.wide" (found (Eq (Prod $type $same) $left $right))) true)
!(test (collapse (match &facts (statement "Cases" "Cases.wide" (Eq (Prod (part 1 $type) $same) (part $n (Cases.twice $a $b)) $right) $c)
    ($same $a $right $n))) (((again 1) (again 1) (again 20) 20)))

; A projection that is not a projection function.
!(test (collapse (match &facts (statement "Cases" "Cases.Tree.brecOn.eq" (Eq $a $b ($f $t (proj "PProd" 1 $c))) $d) yes)) (yes))

; Kinds, visibility, and what Lean makes for a declaration.
(= (decl-of $name) (match &facts (decl "Cases" $name $kind $visibility $line $column $end $parent) ($kind $visibility $parent)))
!(test (decl-of "Cases.«two words»") (def public ()))
!(test (decl-of "_private.Cases.0.Cases.hidden") (theorem private ()))
!(test (decl-of "Cases.own") (theorem protected ()))
!(test (decl-of "Cases.Point") (structure public ()))
!(test (decl-of "Cases.Point.mk") (constructor public "Cases.Point"))
!(test (decl-of "Cases.Point.x") (projection public "Cases.Point"))
!(test (decl-of "Cases.Point.rec") (recursor public "Cases.Point"))
!(test (decl-of "Cases.Point.y._default") (def public "Cases.Point.y"))
!(test (decl-of "Cases.instDecidableEqPoint") (instance public "Cases.Point"))
!(test (decl-of "Cases.Shape") (class public ()))
!(test (decl-of "Cases.Shape.toInhabited") (instance public "Cases.Shape"))
!(test (decl-of "Cases.instShapePoint") (instance public ()))
!(test (decl-of "Cases.Tree") (inductive public ()))
!(test (decl-of "Cases.Tree.node") (constructor public "Cases.Tree"))
!(test (decl-of "Cases.Tree.size") (def public ()))
!(test (decl-of "Cases.Tree.size.eq_1") (theorem public "Cases.Tree.size"))
!(test (decl-of "Cases.Tree.size.match_1") (def public "Cases.Tree.size"))
!(test (decl-of "Cases.Tree.node.injEq") (theorem public "Cases.Tree.node"))
!(test (decl-of "Cases.Number") (abbrev public ()))
!(test (decl-of "Cases.unknown") (opaque public ()))
; A made-up name without a place belongs to the first constant that uses it, but not to its own helper.
!(test (decl-of "Cases._moved.copy") (def public "Cases._moved"))
!(test (decl-of "Cases._moved") (def public "Cases.made"))
!(test (decl-of "Cases.made") (def public ()))
!(test (decl-of "Cases._alone") (def public ()))
!(test (decl-of "Cases._alone.copy") (def public "Cases._alone"))
!(test (collapse (match &facts (decl "Cases" "Cases.sum_comm" $k $v $line $column $end ()) ($line $column $end))) ((23 0 25)))

; Uses: one atom for the statement and one for the proof, in the order of the first occurrence.
(= (uses-of $name $place) (match &facts (uses "Cases" $name $place $used) $used))
!(test (uses-of "Cases.sum_comm" statement)
  (("Init.Prelude" "Nat") ("Init.Prelude" "Eq") ("Init.Prelude" "HAdd.hAdd") ("Init.Prelude" "instHAdd")
   ("Init.Prelude" "instAddNat")))
!(test (uses-of "Cases.sum_comm" proof) (("Init.Prelude" "Nat") ("Init.Data.Nat.Basic" "Nat.add_comm")))
; Who uses the private theorem?
!(test (collapse (match &facts (uses "Cases" $user proof $used)
    (if (is-member ("Cases" "_private.Cases.0.Cases.hidden") $used) $user (empty))))
  ("Cases.uses_hidden" "Cases.own"))
; The type of a type uses no constant, and it has no value: there is no atom.
!(test (collapse (match &facts (uses "Cases" "Cases.Tree" $place $used) $place)) ())
!(test (collapse (match &facts (uses $module $name $place ()) $name)) ())

; Doc strings.
(= (doc-of $name) (match &facts (doc "Cases" $name $text) $text))
!(test (doc-of "Cases.sum_comm")
  "The sum does not depend on the order.\n\"Quotes\", a back\\slash, a tab	and (parentheses; semicolons) with a $variable.")
!(test (doc-of "_private.Cases.0.Cases.hidden") "Only this file sees it.")
!(test (doc-of "Cases.Point.x") "To the right.")
!(test (doc-of "Cases.copy") "The original text.")
!(test (doc-of "Cases.structured") "Some **bold** text.")

; Axioms, also where only the constructor of a type rests on one.
(= (axioms-of $name) (match &facts (axioms "Cases" $name $axioms) $axioms))
!(test (axioms-of "Cases.without") ())
!(test (axioms-of "Cases.classical") ("propext" "Classical.choice" "Quot.sound"))
!(test (axioms-of "Cases.Chosen") ("Classical.choice"))
!(test (axioms-of "Cases.Chosen.mk") ("Classical.choice"))
!(test (axioms-of "Cases.mentions_type") ("Classical.choice"))
!(test (axioms-of "Cases.mentions_constructor") ("Classical.choice"))
