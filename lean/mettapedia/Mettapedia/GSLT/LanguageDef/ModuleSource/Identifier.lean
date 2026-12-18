module

public import Init.Meta.Defs

/-! # Identifier alphabet of the module grammar

The format uses Lean's letters, digits, subscripts and apostrophe.
U+2032 is a prime. The pattern prefix `?` and the modifier opener
`![` delimit names in this grammar.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier

def initial (c : Char) := Lean.isIdFirst c

def subsequent (c : Char) :=
  (Lean.isIdRest c && c != '?' && c != '!') || c == '′'

def read (first : Char) (rest : List Char) : List Char × List Char :=
  (first :: rest.takeWhile subsequent, rest.dropWhile subsequent)

theorem read_reconstruct (first : Char) (rest : List Char) :
    (read first rest).1 ++ (read first rest).2 = first :: rest := by
  simp [read, List.takeWhile_append_dropWhile]

end Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier
