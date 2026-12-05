module

meta import Mettapedia.Tools.ExposedRepr
/-! # Syntax of explicit universe levels -/

@[expose] public section

namespace Mettapedia.TypeTheory.UniverseLevel

/-- Level expressions over the levels `L`: the kernel's admitted level language.
`param i` is a level *variable* — needed for universe polymorphism
(schema-level rules quantify over levels); `const c` a closed level. -/
inductive LevelExpr (L : Type) where
  | const : L → LevelExpr L
  | param : Nat → LevelExpr L
  | succ : LevelExpr L → LevelExpr L
  | max : LevelExpr L → LevelExpr L → LevelExpr L
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.TypeTheory.UniverseLevel.LevelExpr

end Mettapedia.TypeTheory.UniverseLevel
