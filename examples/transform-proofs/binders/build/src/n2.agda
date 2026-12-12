{-# OPTIONS --safe --without-K #-}
module n2 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (f : D → D → D) → (λ y → (λ x → λ y' → f x y') y) ≡ (λ y → λ y' → f y' y')
n f = refl
