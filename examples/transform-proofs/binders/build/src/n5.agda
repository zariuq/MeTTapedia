{-# OPTIONS --safe --without-K #-}
module n5 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (h : D → D → D) → (λ x → h x x) ≡ h x
n h = refl
