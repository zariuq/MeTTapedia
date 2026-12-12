{-# OPTIONS --safe --without-K #-}
-- The seven binder proofs as Agda checks them.
module Binders (D : Set) where
open import Agda.Builtin.Equality

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl u = u

p1 : (f : D → D → D) (g : D → D) (a : D) → (λ x → f x x) (g a) ≡ f (g a) (g a)
p1 f g a = refl
p2 : (f : D → D → D) → (λ y → (λ x → λ y' → f x y') y) ≡ (λ y → λ y' → f y y')
p2 f = refl
p2r : (f : D → D → D) → (λ z → (λ x → λ z → f x z) z) ≡ (λ z → λ y → f z y)
p2r f = refl
p3g : (inv : D → D) (ax : (x : D) → inv (inv x) ≡ x) → (y : D) → inv (inv (inv y)) ≡ inv y
p3g inv ax y = ax (inv y)
p3 : (inv : D → D) (ax : (x : D) → inv (inv x) ≡ x) (a : D) → inv (inv (inv a)) ≡ inv a
p3 inv ax a = p3g inv ax a
p4 : (f g : D → D) → (λ x → (λ y → g y) (f x)) ≡ (λ x → g (f x))
p4 f g = refl
p5 : (h : D → D → D) (a : D) → (λ x → h a x) ≡ h a
p5 h a = refl
p6 : (f g : D → D → D) (a b : D) → a ≡ b → (λ x → f a (g x a)) ≡ (λ x → f a (g x b))
p6 f g a b hyp = subst (λ z → (λ x → f a (g x a)) ≡ (λ x → f a (g x z))) hyp refl
lemK : (t c : D) → (λ (_ : D) → t) c ≡ t
lemK t c = refl
p7a : (a b : D) → (λ (_ : D) → a) b ≡ a
p7a a b = lemK a b
p7b : (g k : D → D) → (y : D) → (λ (_ : D) → g y) (k y) ≡ g y
p7b g k y = lemK (g y) (k y)
p10 : (A : Set) (B : A → Set) (C : (w : A) → B w → Set) (x y : A) → x ≡ y → ((v : B x) → C x v) → (v : B y) → C y v
p10 A B C x y hh u = subst (λ w → (v : B w) → C w v) hh u
p10r : (A : Set) (B : A → Set) (C : (w : A) → B w → Set) (x y : A) → x ≡ y → ((v : B x) → C x v) → (z : B y) → C y z
p10r A B C x y hh u = subst (λ w → (v : B w) → C w v) hh u
