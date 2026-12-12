{-# OPTIONS --safe #-}
module KCases where
open import KBase

loopCase : {A : Set} (x : A) (F : x ≡ x → Set) →
           F refl → (p : x ≡ x) → F p
loopCase x F b refl = b

unquoteDecl = inspect "loopCase" (quote loopCase)
