{-# OPTIONS --safe --without-K #-}
module n1 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (f : D → D → D) (g : D → D) (a : D) → (λ x → f x x) (g a) ≡ f (g a) a
n f g a = refl
