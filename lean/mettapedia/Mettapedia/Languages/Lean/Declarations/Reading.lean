module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax

/-!
# Declaration reading data

Pure data types representing elaborated Lean inductive declarations read into
the shared `InductiveSyntax` representation, separated from the `MetaM` readers
and elaborators in `Reader.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Declarations

/-! The shared declaration syntax, under short names that do not collide with
Lean's own `Term`, `Binder` and `Constructor`. -/
abbrev STerm := Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax.Term
abbrev SBinder := Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax.Binder
abbrev SConstructor := Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax.Constructor
abbrev SFamily := Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax.Family

/-- How a type may be eliminated, as Lean's recursor allows. -/
inductive Elimination where
  /-- The motive may land in any sort. -/
  | anySort
  /-- The motive lands in `Prop` only. -/
  | propOnly
  deriving DecidableEq, Repr

/-- Why a declaration is not read. -/
inductive Refusal where
  | notInductive (name : String)
  | mutualBlock (names : List String)
  | nestedOccurrences (name : String) (count : Nat)
  | dependentFunctionType (constructor : String) (type : String)
  | unsupportedTerm (constructor : String) (term : String)
  deriving DecidableEq, Repr

/-- A Lean inductive read as authored syntax. -/
structure Reading where
  family : SFamily
  universes : List String
  elimination : Elimination
  /-- For each constructor, in order, whether each field is kept. -/
  keptFields : List (List Bool)
  /-- For each constructor, in order, the proposition of each proof field,
  in weak head normal form (Lean's definitional unfolding to its inductive
  head: `val < n` is `Nat.le (Nat.succ val) n`); `none` for other fields. -/
  proofFields : List (List (Option STerm))
  deriving Repr

/-- `Nat.succ` applied `count` times. -/
def successors : Nat → STerm → STerm
  | 0, term => term
  | count + 1, term => .app (.name "Nat.succ") (successors count term)

end Mettapedia.Languages.Lean.Declarations
