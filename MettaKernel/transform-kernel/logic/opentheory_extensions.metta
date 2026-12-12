; The signature of an OpenTheory session and its definitions, as rules the
; owner admits.
;
; Classification: the logic (the owner's side of it).  This is the part of
; the logic that is not rule data: rule generators with their own conditions,
; which the kernel does not check.  They are the generators of
; Adequacy.HOLPres (newTypeRule, newConstantRule, newBasicDefinitionRules,
; newBasicTypeDefinitionRules) and use the shared operations only.
;
; Run after the kernel, the rules of holRules, and (import! &self str).
;
; A constant here is its name, and so is a type operator.  Each has one
; status, and its formation rule is the record of it:
;
;   primitive   =, bool, fun: the rules of holRules;
;   undefined   an input of an article, declared at its first use:
;               (hol:declare-constant NAME) admits hol:const.NAME at the
;               type variable A, so the constant is a term at every type, as
;               OpenTheory lets an undefined constant be;
;               (hol:declare-type-op NAME K) admits hol:ty.NAME at K
;               arguments;
;   defined     declared by its definition, below.
;
; A name without a status is no term: no rule forms it.  A definition of a
; name that has a status is refused, (refused (name-has-a-status NAME)):
; OpenTheory would keep two constants of one name apart by their origins,
; which names alone cannot do, so such an article is not replayable here.
; The one exception is the same definition asked again (the same equation;
; the same existence theorem and equations): it is answered with the rules
; already there and admits nothing, as OpenTheory identifies constants of
; one name and one definition.
;
;   (hol:define-const NAME CLAIM)
;
; CLAIM names an accepted claim whose rule concludes (hol.tm T TY) from no
; premise, read from the rules board.  The conditions of Thm.defineConst: T
; has no free variable, and every type variable of T occurs in TY.  Admits
;
;   hol:const.NAME  (a ..): (hol.ty a) .. |- (hol.tm (NAME : TY[a ..]) TY[a ..])
;   hol:def.NAME:   |- (hol.thm (set) (NAME = T))
;
; and answers (defined RULE EQUATION).
;
;   (hol:define-type-op OP ABS REP TYVARS CLAIM X)
;
; CLAIM names an accepted claim whose rule concludes (hol.tm P (RTY -> bool))
; from no premise.  The conditions of Thm.defineTypeOp: P has no free
; variable, and TYVARS are the type variables of P, each once.  With a the
; variable "a" of the new type and r the variable "r" of RTY, admits
;
;   hol:ty.OP, hol:const.ABS, hol:const.REP    the formation rules
;   hol:def.ABS: (hol.thm (set) (P X)) |- (hol.thm (set) (ABS (REP a) = a))
;   hol:def.REP: (hol.thm (set) (P X)) |- (hol.thm (set) (P r = (REP (ABS r) = r)))
;
; The premise is the existence theorem, with no hypothesis, as in HOL Light;
; X is not checked, since only a proved (P X) discharges the premise.
; Answers (defined ABS-RULE REP-RULE NEW-TYPE RTY ABS-EQUATION REP-EQUATION).

(= (hol:rule-symbol $prefix $name) (str:string->symbol (str:concat $prefix $name)))

(= (hol:equation $ty $l $r)
   (hol:comb
     (hol:comb (hol:const "=" (hol:tyapp "fun" $ty (hol:tyapp "fun" $ty (hol:tyapp "bool")))) $l)
     $r))

; Send admissions and let the kernel decide them.
(= (hol:admit-each $messages)
   (case $messages
     ((() (t0:run))
      ($_ (let ($m $rest) (decons-atom $messages)
            (let $_ (t0:send-admission $m) (hol:admit-each $rest)))))))

; K new variables with the premises (hol.ty a1) .. (hol.ty aK).
(= (hol:type-formals $k)
   (if (== $k 0) (formals () no-prem)
       (let (formals $variables $premises) (hol:type-formals (- $k 1))
         (let $all (cons-atom $v $variables)
           (formals $all (prem (hol.ty $v) $premises))))))

(= (hol:zip $keys $values)
   (case $keys
     ((() ())
      ($_ (let ($key $keys2) (decons-atom $keys)
            (let ($value $values2) (decons-atom $values)
              (let $pair (op:list2 $key $value)
                (let $rest (hol:zip $keys2 $values2) (cons-atom $pair $rest)))))))))

; The formation rule of the constant NAME of generic type TY: its formals are
; the type variables of TY, in the order they first occur.
(= (hol:constant-rule $name $ty)
   (let $tyvars (unique-atom (op:headed hol:tyvar $ty))
     (let (formals $variables $premises) (hol:type-formals (size-atom $tyvars))
       (let $pattern (op:replace-plain (hol:zip $tyvars $variables) $ty)
         (admit-rule (hol:rule-symbol "hol:const." $name) $variables $premises
           (hol.tm (hol:const $name $pattern) $pattern))))))

; The formation rule of the type operator NAME at K arguments.
(= (hol:type-rule $name $k)
   (let (formals $variables $premises) (hol:type-formals $k)
     (let $applied (cons-atom $name $variables)
       (let $formed (cons-atom hol:tyapp $applied)
         (admit-rule (hol:rule-symbol "hol:ty." $name) $variables $premises (hol.ty $formed))))))

; ---- undefined constants and type operators

(= (hol:declare-constant $name)
   (if (== (op:sort $name) string)
       (let $rule (hol:rule-symbol "hol:const." $name)
         (if (t0:name-free $rule)
             (let $_ (hol:admit-each (op:list1 (hol:constant-rule $name (hol:tyvar "A"))))
               (if (t0:rule-present $rule) (declared $rule) refused))
             (if (t0:rule-present $rule) (declared $rule) refused)))
       refused))

(= (hol:declare-type-op $name $k)
   (if (== (op:sort $name) string)
       (let $rule (hol:rule-symbol "hol:ty." $name)
         (if (t0:name-free $rule)
             (let $_ (hol:admit-each (op:list1 (hol:type-rule $name $k)))
               (if (t0:rule-present $rule) (declared $rule) refused))
             (if (t0:rule-present $rule) (declared $rule) refused)))
       refused))

; ---- definitions

(= (hol:typed-by $claim)
   (collapse
     (match &t0:L (rule $claim $home $k)
       (match $home (body $space no-kid () () (hol.tm $t $ty)) (typed $t $ty)))))

; The rule NAME on the board has this one premise (none for no premise) and
; this conclusion.
(= (hol:rule-is $name $premise $concl)
   (case (collapse (match &t0:L (rule $name $home $k)
                     (match $home (body $space $kids $source $sides $found) (op:list2 $source $found))))
     (((($source $found))
       (if (== $found $concl)
           (if (== $source ()) (== $premise none)
               (== (hol:only-premise $source) $premise))
           false))
      ($_ false))))

; The judgment of a source (once (, (read (known K JUDGMENT)))) with one
; conjunct; none for any other source.  The source is taken apart by
; position: a pattern that spells once is not a pattern in this dialect.
(= (hol:only-premise $source)
   (if (== (size-atom $source) 2)
       (let $conjunction (index-atom $source 1)
         (if (== (size-atom $conjunction) 2)
             (let $conjunct (index-atom $conjunction 1)
               (if (== (size-atom $conjunct) 2)
                   (let $theorem (index-atom $conjunct 1)
                     (if (== (size-atom $theorem) 3) (index-atom $theorem 2) none))
                   none))
             none))
       none))

(= (hol:define-const $name $claim)
   (if (== (op:sort $name) string)
       (case (hol:typed-by $claim)
         ((((typed $t $ty))
           (if (== () (op:headed hol:var $t))
               (if (op:subset (op:headed hol:tyvar $t) (op:headed hol:tyvar $ty))
                   (let $rule (hol:rule-symbol "hol:def." $name)
                     (let $equation (hol:equation $ty (hol:const $name $ty) $t)
                       (if (t0:name-free (hol:rule-symbol "hol:const." $name))
                           (if (t0:name-free $rule)
                               (let $definition (admit-rule $rule () no-prem (hol.thm (set) $equation))
                                 (let $_ (hol:admit-each (op:list2 (hol:constant-rule $name $ty) $definition))
                                   (if (t0:rule-present $rule) (defined $rule $equation) refused)))
                               (refused (name-has-a-status $name)))
                           (if (hol:rule-is $rule none (hol.thm (set) $equation))
                               (defined $rule $equation)
                               (refused (name-has-a-status $name))))))
                   refused)
               refused))
          ($_ refused)))
       refused))

(= (hol:tyvars $names)
   (case $names
     ((() ())
      ($_ (let ($n $rest) (decons-atom $names)
            (let $more (hol:tyvars $rest) (cons-atom (hol:tyvar $n) $more)))))))

(= (hol:distinct $items)
   (case $items
     ((() true)
      ($_ (let ($head $tail) (decons-atom $items)
            (if (op:member $head $tail) false (hol:distinct $tail)))))))

(= (hol:strings $items)
   (case $items
     ((() true)
      ($_ (let ($head $tail) (decons-atom $items)
            (if (== (op:sort $head) string) (hol:strings $tail) false))))))

(= (hol:define-type-op $op $abs $rep $names $claim $x)
   (if (hol:strings (op:list3 $op $abs $rep))
       (if (== $abs $rep) refused
           (if (== (get-metatype $names) Expression)
               (if (hol:strings $names)
                   (case (hol:typed-by $claim)
                     ((((typed $p (hol:tyapp "fun" $rty (hol:tyapp "bool"))))
                       (let $tyvars (hol:tyvars $names)
                         (let $used (op:headed hol:tyvar $p)
                           (if (== () (op:headed hol:var $p))
                               (if (hol:distinct $names)
                                   (if (op:subset $tyvars $used)
                                       (if (op:subset $used $tyvars)
                                           (hol:admit-type-op $op $abs $rep $tyvars $p $rty $x)
                                           refused)
                                       refused)
                                   refused)
                               refused))))
                      ($_ refused)))
                   refused)
               refused))
       refused))

(= (hol:admit-type-op $op $abs $rep $tyvars $p $rty $x)
   (let $abs-rule (hol:rule-symbol "hol:def." $abs)
     (let $rep-rule (hol:rule-symbol "hol:def." $rep)
       (let $tail (cons-atom $op $tyvars)
         (let $aty (cons-atom hol:tyapp $tail)
           (let $abs-type (hol:tyapp "fun" $rty $aty)
             (let $rep-type (hol:tyapp "fun" $aty $rty)
               (let $a (hol:var "a" $aty)
                 (let $r (hol:var "r" $rty)
                   (let $abs-rep (hol:equation $aty (hol:comb (hol:const $abs $abs-type) (hol:comb (hol:const $rep $rep-type) $a)) $a)
                     (let $rep-abs (hol:equation (hol:tyapp "bool") (hol:comb $p $r)
                                     (hol:equation $rty (hol:comb (hol:const $rep $rep-type) (hol:comb (hol:const $abs $abs-type) $r)) $r))
                       (let $witness (hol.thm (set) (hol:comb $p $x))
                         (if (hol:all-free (op:list5 (hol:rule-symbol "hol:ty." $op) (hol:rule-symbol "hol:const." $abs)
                                             (hol:rule-symbol "hol:const." $rep) $abs-rule $rep-rule))
                             (let $m1 (hol:type-rule $op (size-atom $tyvars))
                               (let $m2 (hol:constant-rule $abs $abs-type)
                                 (let $m3 (hol:constant-rule $rep $rep-type)
                                   (let $m4 (admit-rule $abs-rule () (prem $witness no-prem) (hol.thm (set) $abs-rep))
                                     (let $m5 (admit-rule $rep-rule () (prem $witness no-prem) (hol.thm (set) $rep-abs))
                                       (let $_ (hol:admit-each (op:list5 $m1 $m2 $m3 $m4 $m5))
                                         (if (t0:rule-present $rep-rule)
                                             (defined $abs-rule $rep-rule $aty $rty $abs-rep $rep-abs)
                                             refused)))))))
                             (if (hol:rule-is $abs-rule $witness (hol.thm (set) $abs-rep))
                                 (if (hol:rule-is $rep-rule $witness (hol.thm (set) $rep-abs))
                                     (defined $abs-rule $rep-rule $aty $rty $abs-rep $rep-abs)
                                     (refused (name-has-a-status $op)))
                                 (refused (name-has-a-status $op))))))))))))))))

(= (hol:all-free $names)
   (case $names
     ((() true)
      ($_ (let ($name $rest) (decons-atom $names)
            (if (t0:name-free $name) (hol:all-free $rest) false))))))
