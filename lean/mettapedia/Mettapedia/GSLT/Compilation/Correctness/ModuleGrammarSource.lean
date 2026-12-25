module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
meta import Lean.Elab.BuiltinNotation
-- Kernel reduction of the grammar lexer uses the list splitting equations.
import all Init.Data.List.SplitOn.Basic

/-!
# The grammar supplied with the module reader

The elaborator proposes the characters of the included file. The kernel
checks their exact spelling and evaluates grammar recognition on that list.
Construction of a reader then follows from the uniform production theorem.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation

section
set_option maxHeartbeats 4000000
-- The spelling needs a depth of four for each character of the file.
set_option maxRecDepth 120000

private noncomputable def characters : List Char := by_elab return Lean.toExpr source.toList

private theorem spelling : String.ofList characters = source := by rfl

public theorem parsed : (readFormat source).isSome = true := by
  rw [← spelling,readFormat,String.toList_ofList]
  decide +kernel

end

public theorem available : moduleReader.isSome = true :=
  (readGrammar_defined source).trans parsed

/-- The project reader is executable without an absence branch. -/
@[expose] public def reader : Reader := moduleReader.get available

public theorem reader_eq : moduleReader = some reader := by
  exact (Option.some_get available).symm

public theorem selected :
    ∃ fmt, readFormat source = some fmt ∧ fmt.parser = reader :=
  (moduleReader_iff reader).mp reader_eq

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation
