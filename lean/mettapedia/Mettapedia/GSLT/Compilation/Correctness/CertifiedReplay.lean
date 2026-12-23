module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
import all Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Meta.Defs

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table literals)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem scanned : scan table characters = some tokens := by kernel_reflexivity

theorem scan_source : reader.scan text = some tokens := by
  obtain ⟨fmt,parsed,installed⟩ := Notation.selected
  have h := literals
  rw [parsed,Option.map_some,Option.some.injEq] at h
  rw [← installed,← spelling]
  change scan fmt.literals (String.ofList characters).toList = some tokens
  rw [String.toList_ofList,h,scanned]


end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
