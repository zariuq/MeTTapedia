{-# OPTIONS --safe --cubical --guardedness #-}
module Returned where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc; mod-helper)
open import Cubical.Foundations.Prelude using (_≡_; refl; isSet)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.HITs.SetQuotients.Base using (_/_; [_]; eq/)
import Cubical.HITs.SetQuotients.Properties as SQ
equal : ∀ {ℓ} (A : Set ℓ) → A → A → Set ℓ
equal A = _≡_
same : ∀ {ℓ} (A : Set ℓ) (x : A) → x ≡ x
same _ _ = refl
moduloN : Nat → Nat → Nat
moduloN n zero = n
moduloN n (suc d) = mod-helper 0 d n d
quotient : (A : Set) → (A → A → Set) → Set
quotient = _/_
rep : (A : Set) (R : A → A → Set) → A → A / R
rep A R a = [ a ]
soundQ : (A : Set) (R : A → A → Set) (x y : A) → R x y → rep A R x ≡ rep A R y
soundQ A R x y h = eq/ x y h
liftQ : (A : Set) (R : A → A → Set) (B : Set) → isSet B → (f : A → B) →
        ((x y : A) → R x y → f x ≡ f y) → A / R → B
liftQ A R B setB f respects = SQ.rec setB f respects

open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Data.Nat.Order.Recursive using (_<_; isProp≤)
Less : Nat → Nat → Set
Less = _<_
lessIsProp : (x y : Nat) → isProp (Less x y)
lessIsProp x y = isProp≤ {suc x} {y}
indQ : (A : Set) (R : A → A → Set) (P : A / R → Set) → ((q : A / R) → isProp (P q)) →
       ((x : A) → P [ x ]) → (q : A / R) → P q
indQ A R P witness cases = SQ.elimProp witness cases


open import Cubical.Data.Unit using (tt)
zeroLess : (n : Nat) → Less zero (suc n)
zeroLess n = tt

remainderBoundTwo : (n : Nat) → Less (moduloN n 2) 2
remainderBoundTwo zero = tt
remainderBoundTwo (suc zero) = tt
remainderBoundTwo (suc (suc n)) = remainderBoundTwo n

open import Cubical.Data.Empty renaming (⊥ to Bot; rec to exfalso)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Nat.Order.Recursive using (_≤?_)
Neg : Set → Set
Neg P = P → Bot
data ChoiceData (P Q : Set) : Set where win : P → ChoiceData P Q; lose : Q → ChoiceData P Q
lessDecision : (x y : Nat) → ChoiceData (Less x y) (Neg (Less x y))
lessDecision x y with suc x ≤? y
... | yes p = win p
... | no h = lose h
contraD : (P : Set) → ChoiceData P (Neg P) → (Neg P → Bot) → P
contraD P (win p) h = p
contraD P (lose n) h = exfalso (h n)
identity : ∀ {ℓ} (A : Set ℓ) → A → A
identity _ x = x

open import Cubical.Foundations.Prelude using (funExt)
functionExt : (A : Set) (B : A → Set) (f g : (x : A) → B x) →
              ((x : A) → f x ≡ g x) → f ≡ g
functionExt A B f g = funExt

open import Cubical.Foundations.HLevels using (hProp; TypeOfHLevel≡)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Prelude using (Σ; _,_; fst; snd)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Agda.Primitive using (lzero)
smallProp = hProp lzero
carrier : smallProp → Set
carrier = fst
record BothWays (P Q : smallProp) : Set where
  constructor bothWays
  field
    forward : carrier P → carrier Q
    backward : carrier Q → carrier P
codeExt : (P Q : smallProp) → BothWays P Q → P ≡ Q
codeExt P Q h = TypeOfHLevel≡ 1 (hPropExt (snd P) (snd Q) (BothWays.forward h) (BothWays.backward h))
proofPath : (P : smallProp) (a b : carrier P) → a ≡ b
proofPath = snd
subset : (A : Set) → (A → smallProp) → Set
subset A P = Σ A (λ x → carrier (P x))
withProof : (A : Set) (P : A → smallProp) (x : A) → carrier (P x) → subset A P
withProof A P x p = x , p
subsetPath : (A : Set) (P : A → smallProp) (x : A) (p q : carrier (P x)) → withProof A P x p ≡ withProof A P x q
subsetPath A P x p q i = x , proofPath (P x) p q i
