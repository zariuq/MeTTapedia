module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Lean.Elab.BuiltinNotation
import all Init.Data.List.SplitOn.Basic
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackReplay
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackLexicalReplay
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
import all Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
import all Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
import all Init.Data.String.Basic
import all Init.Data.List.Basic

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar Notation
open ReceivingOrigins
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

deriving instance Lean.ToExpr for CST

def root : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "bad parse certificate"
  return Lean.toExpr t

deriving instance Lean.ToExpr for ModuleGrammar.Action
deriving instance Lean.ToExpr for Notation.Part
deriving instance Lean.ToExpr for Production
deriving instance Lean.ToExpr for Format

def grammar : Format := by_elab do
  let some g := readFormat source | throwError "bad grammar"
  return Lean.toExpr g

theorem grammar_eq : readFormat source = some grammar := by
  rw [← Literals.spelling, readFormat, String.toList_ofList]
  unfold production part
  rw [Literals.quotedLiteral_eq]
  kernel_reflexivity

theorem parser_eq : grammar.parser = reader := by
  obtain ⟨fmt,h,installed⟩ := Notation.selected
  obtain rfl := Option.some.inj (h.symm.trans grammar_eq)
  exact installed


end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
