module

public import Mettapedia.Logic.TierZero.Adequacy.HOLBindingMetagraph
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis

/-! Addressed term and theorem operands for a history with historical worlds
and receiver-owned grant libraries. Each successful submission returns the
chronological theory-genesis graph that the receiving kernel can replay. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLBindingGenesis
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLLightMetagraphGenesis
open HOLBindingMetagraph (Arena Event)
open HOLLightMetagraph (Grant marks)
open ProofExecution (Origin)

inductive Request where
  | registered (e : Event)
  | grant (origin : Origin) (slot : Nat) (name : String) (assertion : Nat)

inductive Input where
  | syntaxRow (r : HOLSyntaxArena.Row)
  | table (r : HOLGraphInference.TableRow)
  | event (sourceKey : String) (world : Nat) (request : Request) (alternatives : List Nat)

def addressed (a : Arena) (s : GenesisState) (world : Nat) (key : String)
    (request : Request) (alts : List Nat) : Option GenesisVertex := do
  let ctx ← s.worlds[world]?
  let worldPorts := [.worldRef world] ++ alts.map GenesisPort.alternative
  match request with
  | .grant origin slot name assertion =>
    let claim ← a.tables.theorems[assertion]?
    return ⟨key,origin,.importGrant claim,worldPorts ++ [.grantRef slot,.evidence (.grant slot (some name))]⟩
  | .registered e =>
    let cmd ← e.command? a ⟨ctx,s.cache,#[]⟩
    match cmd with
    | .proof r w =>
      let details := (marks r.witness r.conclusion).map (fun m => GenesisPort.evidence (.proof m))
      return ⟨key,r.origin,.proof r.witness r.conclusion w,
        worldPorts ++ r.parents.map GenesisPort.premise ++ details⟩
    | .constant org name body w =>
      return ⟨key,org,.constantDef name body w,worldPorts ++ [.evidence (.constantDef name body)]⟩
    | .typeDefinition org t i w =>
      return ⟨key,org,.typeDef t w,worldPorts ++ [.premise i,
        .evidence (.typeDef t.typeName t.abstractionName t.representationName)]⟩

def issue (a : Arena) (s : GenesisState) : Input → Option (Arena × Option GenesisVertex)
  | .syntaxRow r => do
    let v ← HOLSyntaxArena.step a.syntaxNodes r
    return ({a with syntaxNodes := a.syntaxNodes.push v},none)
  | .table r => do
    return ({a with tables := ← r.apply a.syntaxNodes a.tables},none)
  | .event k w r alts => do return (a,some (← addressed a s w k r alts))

structure Result where
  state : GenesisState
  graph : GenesisGraph

def runFrom (key : String) (policy : AxiomPolicy) [DecidablePred policy] (lib : List Grant)
    (a : Arena) (s : GenesisState) : List Input → Option Result
  | [] => some ⟨s,[]⟩
  | v :: vs => do
    let (a',cmd) ← issue a s v
    match cmd with
    | none => runFrom key policy lib a' s vs
    | some row => do
      let s' ← stepGenesis key policy lib s row
      let out ← runFrom key policy lib a' s' vs
      return ⟨out.state,row :: out.graph⟩

theorem projected (key : String) (policy : AxiomPolicy) [DecidablePred policy] (lib : List Grant)
    (a : Arena) (s : GenesisState) (rows : List Input) (out : Result)
    (h : runFrom key policy lib a s rows = some out) :
    replayGenesisFrom key policy lib s out.graph = some out.state := by
  induction rows generalizing a s out with
  | nil => cases Option.some.inj h; rfl
  | cons v vs ih =>
    obtain ⟨⟨a',cmd⟩,_,tail⟩ := Option.bind_eq_some_iff.mp h
    cases cmd with
    | none => exact ih a' s out tail
    | some row =>
      obtain ⟨s',hs,tail⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨next,hnext,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      simp [replayGenesisFrom,hs,ih a' s' next hnext]

def receive (key : String) (policy : AxiomPolicy) [DecidablePred policy] (lib : List Grant)
    (ctx : DefinitionAdapters.TheoryContext) := runFrom key policy lib {} (GenesisState.initial ctx)

theorem received_authority (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (ctx : DefinitionAdapters.TheoryContext) (rows : List Input) {out : Result}
    (checked : receive key policy lib ctx rows = some out) {fact : Theorem} (issued : fact ∈ out.state.cache) :
    DefinitionAdapters.TheoryDerives policy out.state.activeContext fact ∧ policy.AllowsTheorem fact :=
  replayGenesis_valid key policy lib ctx (projected key policy lib _ _ _ out checked) issued

#print axioms received_authority
end Mettapedia.Logic.TierZero.Adequacy.HOLBindingGenesis
