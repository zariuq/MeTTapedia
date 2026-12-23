module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitution
public import Mettapedia.Validation.GSLT.MovementReceipt

/-! # Opening an abstraction in external evidence -/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReceiptAbstractions
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness
open SourceOperands (binder)
open OperatorSubstitution

export OperatorSubstitution (image)

def openProof (a : Atom) (ambient : Nat := 0) : Decode Atom := do
  let .expression (.symbol "@apply" :: head :: _ :: _) := a | return a
  let .expression [.symbol name,_] := head | throw "missing proof abstraction"
  let _ ← binder name
  let (p,leaves) ← (store [] a).run #[]
  unless p.isWellScopedAt ambient do throw "proof has an escaping index"
  emit leaves (applySpines p)

end Mettapedia.Validation.GSLT.ReceiptAbstractions
