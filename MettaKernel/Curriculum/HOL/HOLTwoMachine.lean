import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceCrosscheck
import Lean.Data.Json

/-! A common addressed program consumed by the concrete Lean and C issuers.
The source is the existing graph-native 14-step fixture, with two refused
instructions and a successful continuation. Comparisons are external to
both authorities. -/
namespace HOLTwoMachine
open Lean (Json toJson fromJson?)
open Mettapedia.Logic.TierZero.Adequacy
open HOLNativeTermGraph HOLNativeInference

deriving instance Lean.ToJson, Lean.FromJson for Mettapedia.Languages.OpenTheory.Name
deriving instance Lean.ToJson, Lean.FromJson for Builtins
deriving instance Lean.ToJson, Lean.FromJson for TyKey
deriving instance Lean.ToJson, Lean.FromJson for TermKey
deriving instance Lean.ToJson, Lean.FromJson for TermNode
deriving instance Lean.ToJson, Lean.FromJson for NamedKey
deriving instance Lean.ToJson, Lean.FromJson for NamedNode
deriving instance Lean.ToJson, Lean.FromJson for ScopeNode
deriving instance Lean.ToJson, Lean.FromJson for Occurrence
deriving instance Lean.ToJson, Lean.FromJson for Graph
deriving instance Lean.ToJson, Lean.FromJson for Primitive
deriving instance Lean.ToJson, Lean.FromJson for Instruction
deriving instance Lean.ToJson for Parts

structure Program where
  graph : Graph
  grants : Array Nat
  code : Array Instruction
  deriving Lean.ToJson, Lean.FromJson

def input : Option Program := do
  let f ← Crosscheck.fixture
  let tail : List Instruction := [⟨.beta f.alternateRedex,[],("negative.named",0)⟩,
    ⟨.eqMp,[3,1],("negative.premise",1)⟩,⟨.trans,[3,3],("resume",0)⟩]
  return ⟨f.initial.graph,f.allowed,(f.code ++ tail).toArray⟩

private def execute (p : Program) (route : String) : Except String Json := do
  let mut st : State := {graph := p.graph}
  let mut events := #[]
  let keys := p.code.map (·.rule)
  for (ins,i) in p.code.zipIdx do
    let attempted ← match route with
      | "dag" => pure (runDAG p.grants st [ins])
      | "flat" => pure (runFlat p.grants keys st [⟨i,ins.parents,ins.origin⟩])
      | "frames" => pure (runFrames p.grants st (frameBlock ins))
      | _ => throw "unknown machine"
    match attempted with
    | none => events := events.push Json.null
    | some next =>
      let addr := st.proofs.size
      unless next.proofs.size == addr+1 do throw "unexpected publication count"
      let some node := next.proofs[addr]? | throw "missing issued occurrence"
      let some parts := view next addr | throw "missing issued sequent"
      events := events.push (Json.mkObj [("parts",toJson parts),("parents",toJson node.parents),
        ("rule",toJson node.rule),("origin",toJson node.origin),("ordinal",toJson addr)])
      st := next
  return Json.mkObj [("graph",toJson st.graph),("events",.arr events)]

def cli (args : List String) : IO Unit := do
  match args with
  | ["emit",out] =>
    let some p := input | throw (IO.userError "the source fixture did not construct")
    IO.FS.writeFile out ((toJson p).compress ++ "\n")
  | ["run",src,route,out] =>
    let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile src))
    let p : Program ← IO.ofExcept (fromJson? doc)
    let obs ← IO.ofExcept (execute p route)
    IO.FS.writeFile out (obs.compress ++ "\n")
  | _ => throw (IO.userError "expected emit OUTPUT or run SOURCE dag|flat|frames OUTPUT")

end HOLTwoMachine

def main := HOLTwoMachine.cli
