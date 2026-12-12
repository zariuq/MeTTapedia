module

public import Lean.Data.Json.FromToJson.Basic

/-! # Origins of the private-call observer's ports

The engine uses generated rule, constructor and continuation codes. A
receiver reads them through this layout, which is produced with the
clauses by the same source compiler.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls

def guestRuleLabel (ordinal : Nat) : String := s!"guest-{ordinal}"

def guestProofTag (ordinal : Nat) : String := s!"PcProof{ordinal}"

def constructorPortTag (constructor port : Nat) : String := s!"PcPort{constructor}_{port}"

structure RewriteOrigin where
  rule : String
  source : String
  premises : Nat := 0
  deriving Lean.ToJson

structure VisitOrigin where
  stage : String
  constructor : Nat
  port : Nat
  deriving Lean.ToJson

structure EquationViewOrigin where
  rule : String
  source : String
  domain : String
  right : Bool
  constructor : Nat
  application : Option Nat
  deriving Lean.ToJson

structure WaitingOrigin where
  rule : String
  sort : String
  constructor : Nat
  deriving Lean.ToJson

structure ReceiptLayout where
  ports : List (List String) := []
  rewrites : List RewriteOrigin := []
  visits : List VisitOrigin := []
  views : List EquationViewOrigin := []
  waiting : List WaitingOrigin := []
  laterFirst : Option Bool := none
  deriving Lean.ToJson

end Mettapedia.GSLT.Compilation.PrivateCalls
