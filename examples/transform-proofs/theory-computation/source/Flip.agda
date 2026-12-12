{-# OPTIONS --safe --without-K #-}
module Flip where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.List

flipN : Nat → Bool → Bool
flipN zero b = b
flipN (suc n) false = flipN n true
flipN (suc n) true = flipN n false
odd : flipN 5 false ≡ true
odd = refl

infixr 5 _++_
_++_ = primStringAppend

bool : Term → TC String
bool (con n []) with primQNameEquality n (quote true) | primQNameEquality n (quote false)
... | true | _ = returnTC "true"
... | false | true = returnTC "false"
... | false | false = typeError (strErr "unexpected boolean" ∷ [])
bool t = typeError (termErr t ∷ [])

operand : Term → TC String
operand (def f (arg _ (lit (nat n)) ∷ arg _ b ∷ [])) with primQNameEquality f (quote flipN)
... | true = bindTC (bool b) λ v → returnTC ("(flipN " ++ primShowNat n ++ " " ++ v ++ ")")
... | false = typeError (strErr "unexpected call" ∷ [])
operand t = bool t

goal : Term → TC String
goal (def eq (_ ∷ _ ∷ arg _ a ∷ arg _ b ∷ [])) with primQNameEquality eq (quote _≡_)
... | true = bindTC (operand a) λ l → bindTC (operand b) λ r → returnTC ("(= " ++ l ++ " " ++ r ++ ")")
... | false = typeError (strErr "expected equality" ∷ [])
goal t = typeError (termErr t ∷ [])

proof : Term → TC String
proof (con c (_ ∷ _ ∷ arg _ a ∷ [])) with primQNameEquality c (quote refl)
... | true = bindTC (operand a) λ x → returnTC ("(refl " ++ x ++ ")")
... | false = typeError (strErr "expected refl" ∷ [])
proof t = typeError (strErr "unexpected refl arguments: " ∷ termErr t ∷ [])

body : Definition → TC String
body (function (clause _ [] t ∷ [])) = proof t
body _ = typeError (strErr "expected a closed proof" ∷ [])

unquoteDecl = bindTC (getType (quote odd)) λ ty → bindTC (goal ty) λ g →
  bindTC (withReconstructed true (getDefinition (quote odd))) λ d → bindTC (body d) λ p →
  debugPrint "transform.proof" 1 (strErr ("SOURCE odd " ++ g ++ " " ++ p) ∷ [])
