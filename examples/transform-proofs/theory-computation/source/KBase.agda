{-# OPTIONS --safe #-}
module KBase where

open import Agda.Builtin.Equality public
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.String
open import Agda.Builtin.Reflection

pathCase : {A : Set} (x : A) (F : (y : A) → x ≡ y → Set) →
           F x refl → (y : A) (p : x ≡ y) → F y p
pathCase x F b .x refl = b

infixr 5 _++_
_++_ = primStringAppend

size : {A : Set} → List A → Nat
size [] = zero
size (_ ∷ xs) = suc (size xs)

arity : Term → Nat
arity (pi _ (abs _ b)) = suc (arity b)
arity _ = zero

-- Indices in a binder's domain are relative to the preceding telescope.
-- Lift them into the final telescope, even if the branch comes after the path.
indices : Term → TC String
indices (pi (arg _ (def eq (_ ∷ _ ∷ arg _ (var x []) ∷ arg _ (var y []) ∷ []))) (abs _ rest))
  with primQNameEquality eq (quote _≡_)
... | true = returnTC ("(indices " ++ primShowNat (x + suc (arity rest)) ++ " " ++
                                    primShowNat (y + suc (arity rest)) ++ ")")
... | false = indices rest
indices (pi _ (abs _ rest)) = indices rest
indices t = typeError (strErr "missing equality-variable input" ∷ termErr t ∷ [])

patternPort : List (Arg Pattern) → Nat → TC String
patternPort (arg _ (var k) ∷ ps) n with k == n
... | true = returnTC (primShowNat (size ps))
... | false = patternPort ps n
patternPort (_ ∷ ps) n = patternPort ps n
patternPort [] n = typeError (strErr "no branch variable at that port" ∷ [])

-- Permit variable and inaccessible patterns around exactly one refl.
splitPorts : List (Arg Pattern) → TC (List Nat)
splitPorts [] = returnTC []
splitPorts (arg _ (var _) ∷ ps) = splitPorts ps
splitPorts (arg _ (dot _) ∷ ps) = splitPorts ps
splitPorts (arg _ (con c []) ∷ ps) with primQNameEquality c (quote refl)
... | true = bindTC (splitPorts ps) λ rest → returnTC (size ps ∷ rest)
... | false = typeError (strErr "unknown constructor pattern" ∷ [])
splitPorts _ = typeError (strErr "unsupported pattern" ∷ [])

clauseWire : List (Arg Pattern) → Term → TC String
clauseWire ps (var n []) = bindTC (splitPorts ps) λ where
  (p ∷ []) → bindTC (patternPort ps n) λ port → returnTC ("(case-refl " ++ primShowNat p ++ " " ++ port ++ ")")
  _ → typeError (strErr "expected a single refl split" ∷ [])
clauseWire _ _ = typeError (strErr "expected a branch parameter" ∷ [])

resultWire : Term → TC String
resultWire (pi _ (abs _ b)) = resultWire b
resultWire (var f (arg _ (var p []) ∷ [])) = returnTC ("(fiber " ++ primShowNat f ++ " " ++ primShowNat p ++ ")")
resultWire (var f (arg _ (var y []) ∷ arg _ (var p []) ∷ [])) =
  returnTC ("(fiber " ++ primShowNat f ++ " " ++ primShowNat y ++ " " ++ primShowNat p ++ ")")
resultWire t = typeError (strErr "unexpected motive application" ∷ termErr t ∷ [])

inspect : String → Name → TC ⊤
inspect label n = bindTC (getType n) λ t → bindTC (indices t) λ i → bindTC (resultWire t) λ g → bindTC (getDefinition n) λ where
  (function (clause _ ps t ∷ [])) → bindTC (clauseWire ps t) λ c →
    debugPrint "transform.proof" 1 (strErr ("SOURCE " ++ label ++ " " ++ i ++ " " ++ g ++ " " ++ c) ∷ [])
  _ → typeError (strErr "expected a single source clause" ∷ [])

unquoteDecl = inspect "pathCase" (quote pathCase)
