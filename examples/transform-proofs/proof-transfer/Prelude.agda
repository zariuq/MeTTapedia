{-# OPTIONS --safe --without-K #-}
module Returned where
open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit renaming (⊤ to Top)
data Bot : Set where
Neg : Set → Set
Neg P = P → Bot
absurd : (P : Set) → Bot → P
absurd P ()
data Both (P Q : Set) : Set where together : P → Q → Both P Q
pairP : (P Q : Set) → P → Q → Both P Q
pairP _ _ = together
fstP : (P Q : Set) → Both P Q → P
fstP _ _ (together p q) = p
sndP : (P Q : Set) → Both P Q → Q
sndP _ _ (together p q) = q
data Either (P Q : Set) : Set where lft : P → Either P Q; rgt : Q → Either P Q
leftP : (P Q : Set) → P → Either P Q
leftP _ _ = lft
rightP : (P Q : Set) → Q → Either P Q
rightP _ _ = rgt
orCases : (P Q : Set) (M : Either P Q → Set) (o : Either P Q) → ((p : P) → M (lft p)) → ((q : Q) → M (rgt q)) → M o
orCases P Q M (lft p) l r = l p
orCases P Q M (rgt q) l r = r q
data Sigma (A : Set) (P : A → Set) : Set where pr : (x : A) → P x → Sigma A P
Some = Sigma
pack : (A : Set) (P : A → Set) (x : A) → P x → Some A P
pack _ _ = pr
pairS = pack
firstS : (A : Set) (P : A → Set) → Sigma A P → A
firstS A P (pr x v) = x
exCases : (A : Set) (P : A → Set) (M : Some A P → Set) (e : Some A P) → ((x : A) (h : P x) → M (pr x h)) → M e
exCases A P M (pr x h) f = f x h
equal : ∀ {ℓ} (A : Set ℓ) → A → A → Set ℓ
equal A = _≡_
same : ∀ {ℓ} (A : Set ℓ) (x : A) → x ≡ x
same _ _ = refl
sym : ∀ {ℓ} (A : Set ℓ) (x y : A) → x ≡ y → y ≡ x
sym A x .x refl = refl
trans : ∀ {ℓ} (A : Set ℓ) (x y z : A) → x ≡ y → y ≡ z → x ≡ z
trans A x .x z refl q = q
cong : ∀ {a b} (A : Set a) (B : Set b) (x y : A) (f : A → B) → x ≡ y → f x ≡ f y
cong A B x .x f refl = refl
J : ∀ {a b} (A : Set a) (x : A) (P : (y : A) → x ≡ y → Set b) → P x refl → (y : A) (e : x ≡ y) → P y e
J A x P p .x refl = p
move : ∀ {a b} (A : Set a) (x : A) (P : A → Set b) → P x → (y : A) → x ≡ y → P y
move A x P p .x refl = p
plusR : Nat → Nat → Nat
plusR n zero = n
plusR n (suc m) = suc (plusR n m)
boolCases : (P : Bool → Set) (b : Bool) → P false → P true → P b
boolCases P false n y = n
boolCases P true n y = y
negb : Bool → Bool
negb false = true
negb true = false
identity : ∀ {a} (A : Set a) → A → A
identity A x = x
natInd : (P : Nat → Set) → P zero → ((k : Nat) → P k → P (suc k)) → (n : Nat) → P n
natInd P z f zero = z
natInd P z f (suc n) = f n (natInd P z f n)
emptyList : ∀ {ℓ} (A : Set ℓ) → List A
emptyList _ = []
consList : ∀ {ℓ} (A : Set ℓ) → A → List A → List A
consList _ = _∷_
data VecT (A : Set) : Nat → Set where vnil : VecT A zero; vcons : (n : Nat) → A → VecT A n → VecT A (suc n)
emptyVec : (A : Set) → VecT A zero
emptyVec _ = vnil
consVec : (A : Set) (n : Nat) → A → VecT A n → VecT A (suc n)
consVec _ = vcons
boolCasesT = boolCases
boolRecT : (P : Bool → Set) → P false → P true → (b : Bool) → P b
boolRecT P no yes b = boolCases P b no yes
castR : (P Q : Set) → P ≡ Q → Q → P
castR P .P refl q = q
addZero : (n : Nat) → plusR n zero ≡ n
addZero n = refl
addSucc : (n m : Nat) → plusR n (suc m) ≡ suc (plusR n m)
addSucc n m = refl
zeroAdd : (n : Nat) → plusR zero n ≡ n
zeroAdd zero = refl
zeroAdd (suc n) = cong Nat Nat (plusR zero n) n suc (zeroAdd n)
andCases : (P Q : Set) (M : Both P Q → Set) (e : Both P Q) → ((p : P) (q : Q) → M (together p q)) → M e
andCases P Q M (together p q) f = f p q
data Product (A B : Set) : Set where tup : A → B → Product A B
pairT : (A B : Set) → A → B → Product A B
pairT _ _ = tup
firstT : (A B : Set) → Product A B → A
firstT A B (tup x y) = x
secondT : (A B : Set) → Product A B → B
secondT A B (tup x y) = y
natCasesT : (M : Nat → Set) (n : Nat) → M zero → ((k : Nat) → M (suc k)) → M n
natCasesT M zero z s = z
natCasesT M (suc k) z s = s k
belowN : (Nat → Set) → Nat → Set
belowN M zero = Top
belowN M (suc k) = Product (M k) (belowN M k)
histN : (M : Nat → Set) (f : (n : Nat) → belowN M n → M n) (k : Nat) → belowN M k
histN M f zero = tt
histN M f (suc k) = let past = histN M f k in tup (f k past) past
brecN : (M : Nat → Set) (n : Nat) (f : (k : Nat) → belowN M k → M k) → M n
brecN M n f = f n (histN M f n)
listCasesT : (A : Set) (M : List A → Set) (l : List A) → M [] → ((x : A) (xs : List A) → M (x ∷ xs)) → M l
listCasesT A M [] z s = z
listCasesT A M (x ∷ xs) z s = s x xs
belowL : (A : Set) → (List A → Set) → List A → Set
belowL A M [] = Top
belowL A M (x ∷ xs) = Product (M xs) (belowL A M xs)
histL : (A : Set) (M : List A → Set) (f : (l : List A) → belowL A M l → M l) (xs : List A) → belowL A M xs
histL A M f [] = tt
histL A M f (x ∷ xs) = let past = histL A M f xs in tup (f xs past) past
brecL : (A : Set) (M : List A → Set) (xs : List A) (f : (l : List A) → belowL A M l → M l) → M xs
brecL A M xs f = f xs (histL A M f xs)
timesR : Nat → Nat → Nat
timesR n zero = zero
timesR n (suc m) = plusR (timesR n m) n
castForward : (P Q : Set) → P ≡ Q → P → Q
castForward P .P refl p = p
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Nat using (div-helper; mod-helper)
divideN moduloN : Nat → Nat → Nat
divideN x zero = zero
divideN x (suc d) = div-helper 0 d x d
moduloN x zero = x
moduloN x (suc d) = mod-helper 0 d x d
mulOne : (n : Nat) → timesR n (suc zero) ≡ n
mulOne n = zeroAdd n
ifBit : (A : Set) → Bool → A → A → A
ifBit A true x y = x
ifBit A false x y = y
open import Agda.Builtin.String using (primStringAppend; primShowNat)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
opt = Maybe
noneT : ∀ {ℓ} (A : Set ℓ) → Maybe A
noneT A = nothing
someT : ∀ {ℓ} (A : Set ℓ) → A → Maybe A
someT A = just
bindO : ∀ {ℓ} (A B : Set ℓ) → Maybe A → (A → Maybe B) → Maybe B
bindO A B nothing f = nothing
bindO A B (just a) f = f a
boolEq : Bool → Bool → Bool
boolEq true b = b
boolEq false true = false
boolEq false false = true
natLtBit : Nat → Nat → Bool
natLtBit n zero = false
natLtBit zero (suc m) = true
natLtBit (suc n) (suc m) = natLtBit n m
wordAppend = primStringAppend
decimalN = primShowNat
plusRSuccLeft : (a b : Nat) → plusR (suc a) b ≡ suc (plusR a b)
plusRSuccLeft a zero = refl
plusRSuccLeft a (suc b) = cong Nat Nat (plusR (suc a) b) (suc (plusR a b)) suc (plusRSuccLeft a b)
addCommR : (a b : Nat) → plusR a b ≡ plusR b a
addCommR a zero = sym Nat (plusR zero a) a (zeroAdd a)
addCommR a (suc b) = trans Nat _ _ _ (cong Nat Nat _ _ suc (addCommR a b)) (sym Nat _ _ (plusRSuccLeft b a))
transferEqb : Nat → Nat → Bool
transferEqb zero zero = true
transferEqb (suc n) (suc m) = transferEqb n m
transferEqb zero (suc _) = false
transferEqb (suc _) zero = false

variable transferLevel : Level
optCases : ∀ {a b} (A : Set a) (M : Maybe A → Set b) (m : Maybe A) → M nothing → ((x : A) → M (just x)) → M m
optCases A M nothing n s = n
optCases A M (just x) n s = s x
secondS : (A : Set) (P : A → Set) (s : Sigma A P) → P (firstS A P s)
secondS A P (pr x v) = v
appL : ∀ {ℓ} (A : Set ℓ) → List A → List A → List A
appL A [] ys = ys
appL A (x ∷ xs) ys = x ∷ appL A xs ys
transferLen : ∀ {ℓ} (A : Set ℓ) → List A → Nat
transferLen A [] = zero
transferLen A (x ∷ xs) = suc (transferLen A xs)
listRecP : ∀ {a p} (A : Set a) (P : List A → Set p) → P [] → ((x : A) (xs : List A) → P xs → P (x ∷ xs)) → (xs : List A) → P xs
listRecP A P n s [] = n
listRecP A P n s (x ∷ xs) = s x xs (listRecP A P n s xs)
data ChoiceData (P Q : Set) : Set where win : P → ChoiceData P Q; lose : Q → ChoiceData P Q
contraD : (P : Set) → ChoiceData P (Neg P) → (Neg P → Bot) → P
contraD P (win p) f = p
contraD P (lose n) f = absurd P (f n)
Less : Nat → Nat → Set
Less x zero = Bot
Less zero (suc y) = Top
Less (suc x) (suc y) = Less x y
lessDecision : (x y : Nat) → ChoiceData (Less x y) (Neg (Less x y))
lessDecision x zero = lose (λ ())
lessDecision zero (suc y) = win tt
lessDecision (suc x) (suc y) = lessDecision x y
eqDecision : (x y : Nat) → ChoiceData (x ≡ y) (Neg (x ≡ y))
eqDecision zero zero = win refl
eqDecision (suc x) zero = lose (λ ())
eqDecision zero (suc y) = lose (λ ())
eqDecision (suc x) (suc y) with eqDecision x y
... | win refl = win refl
... | lose n = lose λ { refl → n refl }
useTruth : (P : Set) → P ≡ Top → P
useTruth P e = castR P Top e tt
nonemptyVector : (A : Set) (n : Nat) (P : VecT A (suc n) → Set) (v : VecT A (suc n)) →
    ((a : A) (xs : VecT A n) → P (vcons n a xs)) → P v
nonemptyVector A n P (vcons .n x xs) f = f x xs
vectorMatch : (A : Set) (P : (k : Nat) → VecT A k → Set) (n : Nat) (v : VecT A n) →
    (Top → P zero vnil) → ((k : Nat) (a : A) (xs : VecT A k) → P (suc k) (vcons k a xs)) → P n v
vectorMatch A P zero vnil z s = z tt
vectorMatch A P (suc k) (vcons .k a xs) z s = s k a xs
vecBelow : (A : Set) (P : (k : Nat) → VecT A k → Set) (n : Nat) → VecT A n → Set
vecBelow A P zero vnil = Top
vecBelow A P (suc k) (vcons .k a xs) = Product (P k xs) (vecBelow A P k xs)
vecHist : (A : Set) (P : (k : Nat) → VecT A k → Set) →
    ((k : Nat) (xs : VecT A k) → vecBelow A P k xs → P k xs) →
    (n : Nat) (xs : VecT A n) → vecBelow A P n xs
vecHist A P f zero vnil = tt
vecHist A P f (suc k) (vcons .k a xs) = let h = vecHist A P f k xs in tup (f k xs h) h
vecBrec : (A : Set) (P : (k : Nat) → VecT A k → Set) (n : Nat) (v : VecT A n) →
    ((k : Nat) (xs : VecT A k) → vecBelow A P k xs → P k xs) → P n v
vecBrec A P n v f = f n v (vecHist A P f n v)

appendNil : ∀ {ℓ} (A : Set ℓ) (xs : List A) → appL A xs [] ≡ xs
appendNil A [] = refl
appendNil A (x ∷ xs) rewrite appendNil A xs = refl
appendAssoc : ∀ {ℓ} (A : Set ℓ) (xs ys zs : List A) → appL A (appL A xs ys) zs ≡ appL A xs (appL A ys zs)
appendAssoc A [] ys zs = refl
appendAssoc A (x ∷ xs) ys zs rewrite appendAssoc A xs ys zs = refl
applyCong : ∀ {a b} (A : Set a) (B : Set b) (f g : A → B) → f ≡ g → (x : A) → f x ≡ g x
applyCong A B f .f refl x = refl
congrBoth : ∀ {a b} (A : Set a) (B : Set b) (f g : A → B) (x y : A) → f ≡ g → x ≡ y → f x ≡ g y
congrBoth A B f .f x .x refl refl = refl
casesOr : (P Q R : Set) → Either P Q → (P → R) → (Q → R) → R
casesOr P Q R (lft p) f g = f p
casesOr P Q R (rgt q) f g = g q
strictCases : (a b : Nat) → (a ≡ b → Bot) → Either (Less a b) (Less b a)
strictCases zero zero h = absurd _ (h refl)
strictCases zero (suc b) h = lft tt
strictCases (suc a) zero h = rgt tt
strictCases (suc a) (suc b) h = strictCases a b (λ p → h (cong Nat Nat a b suc p))
