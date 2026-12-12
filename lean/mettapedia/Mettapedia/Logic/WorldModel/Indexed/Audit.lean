module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Logic.WorldModel.Indexed.All

import all Mettapedia.Tools.AuditStandardAxioms
import all Mettapedia.Logic.WorldModel.Indexed.All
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
# Axiom audit of the principal results
-/

#audit_standard_axioms [
  Mettapedia.Logic.WorldModel.Indexed,
  Mettapedia.PLN.Bridges.CategoryTheory.WorldModel.PLNWorldModelCategoricalBridge,
  Mettapedia.PLN.Bridges.CategoryTheory.WorldModel.PLNWorldModelCountingHyperdoctrine,
  Mettapedia.PLN.Bridges.CategoryTheory.WorldModel.PLNWorldModelHyperdoctrine,
  Mettapedia.PLN.WorldModel.WorldModelInstitution]

end
