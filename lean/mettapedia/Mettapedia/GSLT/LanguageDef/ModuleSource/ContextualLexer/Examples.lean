module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
public import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public meta import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Where a word is a name

In a grammar with the one compound form `let x = e in e`, the text
`let let = in in x` has one reading. Its second and fourth words are names,
because no expression goes on with `let` or `in` there. The text
`let let = in in let` has none. After `in` the grammar can go on with
`let`, so the last word is the word, and nothing follows it.

A page of the module grammar can name its judgments by words such as
`nonempty`, which begins the length mark of a list in another place.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.Examples

open Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
open Notation

/-- A grammar with the comments and quoted names of the module grammar. -/
def grammar (start rules : String) : Option Reader :=
  readGrammar ("entrypoints " ++ start ++ " ;\ncomment \"--\" ;\ncomment \"{-\" \"-}\" ;\n" ++
    "token QuotedName '«' (char - [\"»\"])* '»' ;\n" ++ rules)

/-- The names of a text, in order. -/
def names (R : Option Reader) (text : String) : Option (List String) := do
  let xs ← (← R).scan text
  return (xs.filter (·.category == "Ident")).map (·.value)

/-- The number of derivations of a text. -/
def readings (R : Option Reader) (text : String) : Option Nat := do
  return (← (← R).tags 256 text).length

/-! ## Expressions with `let` -/

def plain : Option Reader :=
  grammar "E" "Let . E ::= \"let\" Ident \"=\" E \"in\" E ;\nVar . E ::= Ident ;"

def letIn : Option Reader := plain.map fun R => withNames R

#guard names letIn "let let = in in x" == some ["let", "in", "x"]
#guard readings letIn "let let = in in x" == some 1
#guard readings letIn "let in = let x = y in z in in" == some 1
#guard names letIn "in" == some ["in"] && readings letIn "in" == some 1
-- The grammar can go on with the last word, so it is no name and the text no sentence.
#guard names letIn "let let = in in let" == some ["let", "in"]
#guard readings letIn "let let = in in let" == some 0
#guard names letIn "let" == some [] && readings letIn "let" == some 0

-- The plain reader reserves the words. What it reads is read the same.
#guard readings plain "let let = in in x" == some 0 && readings plain "in" == some 0
#guard readings plain "let x = y in x" == some 1 && readings letIn "let x = y in x" == some 1
#guard names plain "let x = y in x" == names letIn "let x = y in x"

/-! ## A word that may be left out -/

def rows : Option Reader :=
  (grammar "F" ("Rows . F ::= [R] ;\nSize . R ::= \"rows\" M Ident ;\n" ++
    "Call . R ::= Ident \"(\" Ident \")\" ;\nNone . M ::= ;\nSome . M ::= \"nonempty\" ;\n" ++
    "terminator R \";\" ;")).map fun R => withNames R

#guard names rows "rows nonempty a; nonempty(rows); rows rows; a(nonempty);" ==
  some ["a", "nonempty", "rows", "rows", "a", "nonempty"]
#guard readings rows "rows nonempty a; nonempty(rows); rows rows; a(nonempty);" == some 1
-- After `rows` the grammar can go on with `nonempty`, although a name could stand there too.
#guard names rows "rows nonempty;" == some [] && readings rows "rows nonempty;" == some 0

/-! ## A category that begins with itself -/

def sums : Option Reader :=
  (grammar "E" "Plus . E ::= E \"plus\" Ident ;\nVar . E ::= Ident ;").map fun R => withNames R

-- Names and words take turns, because a sum begins with a name.
#guard names sums "plus plus plus plus x" == some ["plus", "plus", "x"]
#guard readings sums "plus plus plus plus x" == some 1
-- The second word is the word again, and the text ends before the name after it.
#guard names sums "plus plus" == some ["plus"] && readings sums "plus plus" == some 0

/-! ## A page whose judgments are named by words of its grammar -/

def page : String :=
  "Module Lists { Theory Lists() { Types { List; } Terms { nil . |- \"nil\" : List; }
    Judgments { nonempty(List); layout(List); }
    Inferences { step . x : List | nonempty(x) |- layout(x); } } theory Lists() }"

#guard (reader.bind fun R => R.packed ⟨[], page⟩ 1024 some).map (·.length) == some 1
#guard (moduleReader.bind fun R => R.packed ⟨[], page⟩ 1024 some).map (·.length) == some 0

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer.Examples
