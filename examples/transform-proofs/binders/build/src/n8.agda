{-# OPTIONS --safe --without-K #-}
module n8 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (A : Set) (B : A → Set) (C : (w : A) → B w → Set) (x y : A) → x ≡ y → ((v : B x) → C x v) → (v : B y) → C y v
n A B C x y hh u = subst (λ w → (v : B w) → C x v) hh u
