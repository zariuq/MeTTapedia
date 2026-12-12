{-# OPTIONS --safe --without-K #-}
module n3 (D : Set) where
open import Agda.Builtin.Equality
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
n : (inv : D → D) (ax : (x : D) → inv (inv x) ≡ x) (a b : D) → inv (inv (inv a)) ≡ inv b
n inv ax a b = ax (inv a)
