{-# OPTIONS --safe --without-K #-}
module n7 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (g k : D → D) → (y : D) → (λ (x : D) → g x) (k y) ≡ g y
n g k y = lemK (g y) (k y)
