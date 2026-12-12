module

public import Lean
public import MeTTaIL.Syntax

/-! Term quotation for the reference evaluator's syntax. -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints

open MeTTaIL

deriving instance Lean.ToExpr for DottedPath
deriving instance Lean.ToExpr for Cat
deriving instance Lean.ToExpr for Label
deriving instance Lean.ToExpr for AST

end Mettapedia.Languages.MeTTa.LeaTTa.Corpus.SelfInterp.Checkpoints
