{-# OPTIONS --safe --cubical --guardedness #-}
module MaterialHierarchy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.HITs.CumulativeHierarchy.Base using (V)
open import Cubical.HITs.CumulativeHierarchy.Properties using (_∈ₛ_)
open import Cubical.HITs.CumulativeHierarchy.Constructions as V
import Cubical.Functions.Logic as L

U = V ℓ-zero
mem : U → U → Type
mem x y = ⟨ x ∈ₛ y ⟩
single : U → U
single = ⁅_⁆s
union : U → U → U
union = _∪_
succ : U → U
succ = InfinitySet.sucV
replace : U → (U → U) → U
replace a f = ReplacementSet.REPLACED f a

memSingle : (x : U) → mem x (single x)
memSingle x = SetPackage.classification (SingletonSet.SingletonPackage x) x .snd refl

memUnionLeft : (x y z : U) → mem z x → mem z (union x y)
memUnionLeft x y z h = union-ax ⁅ x , y ⁆ z .snd ∣ x , pairing-ax x y x .snd (L.inl refl) , h ∣₁

memUnionRight : (x y z : U) → mem z y → mem z (union x y)
memUnionRight x y z h = union-ax ⁅ x , y ⁆ z .snd ∣ y , pairing-ax x y y .snd (L.inr refl) , h ∣₁

selfSucc : (x : U) → mem x (succ x)
selfSucc x = memUnionRight x (single x) x (memSingle x)

memImage : (a : U) (f : U → U) (x : U) → mem x a → mem (f x) (replace a f)
memImage a f x h = ReplacementSet.replacement-ax f a (f x) .snd ∣ x , h , refl ∣₁
