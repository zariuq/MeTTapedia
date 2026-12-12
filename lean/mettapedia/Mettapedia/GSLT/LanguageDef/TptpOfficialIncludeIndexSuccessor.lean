module

public import Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeResolutionResultCarrier
public import Mettapedia.OSLF.MeTTaIL.ContextualStep

import all Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeResolutionResultCarrier
import all Mettapedia.OSLF.MeTTaIL.ContextualStep
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Explicit source-index successor service for TPTP include resolution

Official include resolution preserves each formula's zero-based position in
its source file.  The structural controller traverses the official input list,
while this relation supplies the one arithmetic operation needed to advance
that position.  It accepts exactly canonical nonnegative decimal atoms and
returns exactly one canonical successor atom.

The relation performs no parsing, lookup, selection, or include expansion.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeIndexSuccessor

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine

def relationName : String := "TptpOfficialIncludeIndexSuccessor"

def zeroRelationName : String := "TptpOfficialIncludeIndexZero"

def zeroTuples (relation : String) (arguments : List Pattern) :
    List (List Pattern) :=
  match relation, arguments with
  | "TptpOfficialIncludeIndexZero", [_] => [[.apply "0" []]]
  | _, _ => []

def successorTuples (relation : String) (arguments : List Pattern) :
    List (List Pattern) :=
  match relation, arguments with
  | "TptpOfficialIncludeIndexSuccessor", [.apply current [], _] =>
      match current.toNat? with
      | none => []
      | some index =>
          [[.apply current [], .apply (toString (index + 1)) []]]
  | _, _ => []

def indexTuples (relation : String) (arguments : List Pattern) :
    List (List Pattern) :=
  zeroTuples relation arguments ++ successorTuples relation arguments

def relationEnv : RelationEnv where
  tuples := indexTuples

theorem zero_exact (output : Pattern) :
    indexTuples zeroRelationName [output] = [[.apply "0" []]] := by
  simp [indexTuples, zeroTuples, zeroRelationName, successorTuples]

theorem successor_exact (index : Nat) (output : Pattern) :
    indexTuples relationName
      [.apply (toString index) [], output] =
      [[.apply (toString index) [], .apply (toString (index + 1)) []]] := by
  simp [indexTuples, zeroTuples, successorTuples, relationName,
    Nat.toNat?_repr]

theorem successor_is_singleton (index : Nat) (output : Pattern) :
    (indexTuples relationName
      [.apply (toString index) [], output]).length = 1 := by
  rw [successor_exact]
  rfl

theorem non_atom_index_rejected :
    indexTuples relationName
      [.fvar "not-an-index", .fvar "output"] = [] := by
  rfl

theorem wrong_arity_rejected (index : Nat) :
    indexTuples relationName [.apply (toString index) []] = [] := by
  simp [indexTuples, zeroTuples, successorTuples, relationName]

#print axioms zero_exact
#print axioms successor_exact
#print axioms successor_is_singleton
#print axioms non_atom_index_rejected
#print axioms wrong_arity_rejected

end Mettapedia.GSLT.LanguageDef.TptpOfficialIncludeIndexSuccessor

end
