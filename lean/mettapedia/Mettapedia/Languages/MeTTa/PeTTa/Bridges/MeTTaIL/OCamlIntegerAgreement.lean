module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlDivisionBody
public import Mettapedia.Languages.MeTTa.PeTTa.BridgeDemandTransport
-- decide evaluates library heads with String.startsWith (string slicing and patterns)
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

/-! Shared integer calls keep their exact dispatch, demand and bodies
after the word and OCaml service libraries are loaded.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlIntegerAgreement

open Eval BridgeKit OCamlControllerSource

def allowed (head : String) : Bool := head == "gslt:integer:divmod"

theorem agreement : ProgramAgreementOn allowed integerLibrary.runtime runtime := by
  apply agreement_trans
  · apply Library.agreement_on word_checked
    intro head supported
    have same : head = "gslt:integer:divmod" := beq_iff_eq.mp supported
    subst head
    decide +kernel
  · apply Library.agreement_on checked
    intro head supported
    have same : head = "gslt:integer:divmod" := beq_iff_eq.mp supported
    subst head
    decide +kernel

#print axioms agreement

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.OCamlIntegerAgreement
