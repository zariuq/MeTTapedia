{-# OPTIONS --safe --without-K #-}
module LibraryJ where

open import KBase using (inspect)
import Relation.Binary.PropositionalEquality.Properties as Stdlib

unquoteDecl = inspect "libraryJ" (quote Stdlib.J)
