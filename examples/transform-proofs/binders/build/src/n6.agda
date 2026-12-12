{-# OPTIONS --safe --without-K #-}
module n6 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (f g : D → D → D) (a b : D) → a ≡ b → (λ x → f a (g x a)) ≡ (λ x → f a (g x b))
n f g a b hyp = subst (λ z → (λ x → f a (g x a)) ≡ (λ x → f z (g x a))) hyp refl
