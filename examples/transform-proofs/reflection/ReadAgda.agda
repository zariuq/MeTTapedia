{-# OPTIONS --safe --without-K #-}
module ReadAgda where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

subst : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y
subst B refl u = u

step₁ : (A : Set) (B : A → Set) (x y z : A) (p : x ≡ y) (q : y ≡ z) (u : B x) → B y
step₁ A B x y z p q u = subst B p u
step₂ : (A : Set) (B : A → Set) (x y z : A) (p : x ≡ y) (q : y ≡ z) (u : B x) → B z
step₂ A B x y z p q u = subst B q (subst B p u)

infixr 5 _++_
_++_ = primStringAppend

project : Term → TC String
project (var n []) = returnTC (primShowNat n)
project (def f (arg _ a ∷ arg _ b ∷ arg _ x ∷ arg _ y ∷ arg _ p ∷ arg _ u ∷ [])) with primQNameEquality f (quote subst)
... | true =
  bindTC (project a) λ A → bindTC (project b) λ B →
  bindTC (project x) λ source → bindTC (project y) λ target →
  bindTC (project p) λ h → bindTC (project u) λ v →
  returnTC ("(move " ++ A ++ " " ++ B ++ " " ++ source ++ " " ++ target ++ " " ++ h ++ " " ++ v ++ ")")
... | false = typeError (strErr "unexpected proof head" ∷ [])
project _ = typeError (strErr "outside the transport fragment" ∷ [])

inspectBody : String → Definition → TC ⊤
inspectBody n (function (clause _
  (arg _ (var 7) ∷ arg _ (var 6) ∷ arg _ (var 5) ∷ arg _ (var 4) ∷
   arg _ (var 3) ∷ arg _ (var 2) ∷ arg _ (var 1) ∷ arg _ (var 0) ∷ []) t ∷ [])) =
  bindTC (project t) λ body → debugPrint "transform.proof" 1 (strErr ("WIRE " ++ n ++ " " ++ body) ∷ [])
inspectBody _ _ = typeError (strErr "expected a single definition clause" ∷ [])
unquoteDecl = bindTC (getDefinition (quote step₁)) (inspectBody "once")
unquoteDecl = bindTC (getDefinition (quote step₂)) (inspectBody "twice")
