{-# OPTIONS --safe --without-K #-}
module n4 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (f g : D → D) → (λ x → (λ y → g y) (f x)) ≡ (λ x → g x)
n f g = refl
