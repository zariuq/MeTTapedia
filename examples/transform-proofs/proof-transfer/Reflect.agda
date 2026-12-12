{-# OPTIONS --safe --without-K #-}
module Reflect where
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.String
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Primitive
infixr 5 _++_
_++_ = primStringAppend

seq : ∀ {a} {A : Set a} → (A → String) → List A → String
seq f [] = ""
seq f (x ∷ xs) = " " ++ f x ++ seq f xs

mutual
  term : Term → String
  term (var i as) = "(var " ++ primShowNat i ++ args as ++ ")"
  term (def n as) = "(def " ++ primShowQName n ++ args as ++ ")"
  term (con n as) = "(con " ++ primShowQName n ++ args as ++ ")"
  term (lam v (abs _ b)) = "(lam " ++ term b ++ ")"
  term (pi (arg _ a) (abs _ b)) = "(pi " ++ term a ++ " " ++ term b ++ ")"
  term (agda-sort (lit n)) = "(sort " ++ primShowNat n ++ ")"
  term (agda-sort (set l)) = "(level-sort " ++ term l ++ ")"
  term (lit (nat n)) = "(num " ++ primShowNat n ++ ")"
  term _ = "(unsupported)"
  args : List (Arg Term) → String
  args [] = ""
  args (arg _ t ∷ xs) = " " ++ term t ++ args xs

mutual
  pat : Pattern → String
  pat (var i) = "(var " ++ primShowNat i ++ ")"
  pat (con n ps) = "(con " ++ primShowQName n ++ pats ps ++ ")"
  pat (lit (nat n)) = "(num " ++ primShowNat n ++ ")"
  pat (dot t) = "(dot " ++ term t ++ ")"
  pat _ = "(unsupported)"
  pats : List (Arg Pattern) → String
  pats [] = ""
  pats (arg _ t ∷ xs) = " " ++ pat t ++ pats xs

cl : Clause → String
cl (clause tel ps b) = "(clause (" ++ seq (λ where (_ , arg _ a) → term a) tel ++ ") (" ++ pats ps ++ ") " ++ term b ++ ")"
cl (absurd-clause tel ps) = "(absurd)"
body : Definition → String
body (function cs) = "(clauses" ++ seq cl cs ++ ")"
body _ = "(not-a-function)"
entry : Name → TC ⊤
entry n = bindTC (getType n) λ ty → bindTC (getDefinition n) λ d →
  debugPrint "source.transfer" 1 (strErr ("XFER (entry " ++ primShowQName n ++ " " ++ term ty ++ " " ++ body d ++ ")") ∷ [])

open import Agda.Builtin.Char
open import Agda.Builtin.Bool
prefix : List Char → List Char → Bool
prefix [] _ = true
prefix (x ∷ xs) [] = false
prefix (x ∷ xs) (y ∷ ys) with primCharEquality x y
... | true = prefix xs ys
... | false = false
mutual
  refs : Term → List Name
  refs (def n as) = n ∷ refsArgs as
  refs (con _ as) = refsArgs as
  refs (var _ as) = refsArgs as
  refs (lam _ (abs _ b)) = refs b
  refs _ = []
  refsArgs : List (Arg Term) → List Name
  refsArgs [] = []
  refsArgs (arg _ t ∷ xs) = cat (refs t) (refsArgs xs) where
    cat : List Name → List Name → List Name
    cat [] ys = ys
    cat (n ∷ ns) ys = n ∷ cat ns ys
refsBody : Definition → List Name
refsBody (function cs) = gather cs where
  concat : List Name → List Name → List Name
  concat [] ys = ys
  concat (x ∷ xs) ys = x ∷ concat xs ys
  gather : List Clause → List Name
  gather [] = []
  gather (clause _ _ b ∷ rest) = concat (refs b) (gather rest)
  gather (_ ∷ rest) = gather rest
refsBody _ = []
each : List Name → (Name → TC ⊤) → TC ⊤
each [] f = returnTC tt
each (x ∷ xs) f = bindTC (f x) λ _ → each xs f
close : Nat → Name → TC ⊤
close zero n = returnTC tt
close (suc k) n = bindTC (getDefinition n) λ d → each (refsBody d) emit where
  emit : Name → TC ⊤
  emit h with prefix (primStringToList "SourceAgda.-rewrite") (primStringToList (primShowQName h))
  ... | false = returnTC tt
  ... | true = bindTC (getType h) λ ty → bindTC (getDefinition h) λ val →
      bindTC (debugPrint "source.transfer" 1 (strErr ("HELP (entry " ++ primShowQName h ++ " " ++ term ty ++ " " ++ body val ++ ")") ∷ [])) λ _ → close k h
helpers : Name → TC ⊤
helpers = close 8
