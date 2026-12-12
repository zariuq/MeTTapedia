module

public import Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
public import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLSyntaxArenaEncoding
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport

/-! A registered history defined entirely by addressed syntax, sequents, proof
operands and declaration operands. The type extension uses a proved identity
existence result. Both type-definition outputs have physical theorem slots. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLBindingMetagraph.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight DefinitionAdapters
open ContextControls
open HOLSyntaxArena
open HOLBindingMetagraph

private def org (i : Nat) : ProofExecution.Origin := ("identity-definition",i)
private def x := Name.global "x"
private def c := Name.global "sharedGraphIdentity"

private def history (typeWorld proofAddress : Nat) : List Vertex := Id.run do
  let id := encodeClosed #[] DefinitionAdapters.Controls.identityTerm
  let eq := encodeClosed id.growth.target identityExistence.sequent.concl
  let boolTy := emitType eq.growth.target Ty.bool
  let eqTy := emitType boolTy.growth.target (Ty.equality DefinitionAdapters.Controls.identityTerm.ty)
  let eqSymbol := eqTy.growth.target.size
  let rows := id.growth.rows ++ eq.growth.rows ++ boolTy.growth.rows ++ eqTy.growth.rows
  return rows.map Vertex.syntaxRow ++ [
    .syntaxRow ⟨.constSymbol Const.equality,[]⟩,
    .table (.named (.var x boolTy.root.id)),
    .table (.named (.abs x boolTy.root.id 0)),
    .table (.named (.const eqSymbol eqTy.root.id)),
    .table (.named (.app 2 1)),
    .table (.sequent ⟨[],eq.root.id⟩), .table (.theoremRow ⟨0,[]⟩),
    .event 0 (.constant (org 0) c 1),
    .alternatives [0,999,999],
    .event 1 (.inference ⟨.refl id.root.id,0,org 1⟩),
    .event typeWorld (.typeDefinition (org 2) identityTypeRequest.typeName
      identityTypeRequest.abstractionName identityTypeRequest.representationName [] 3 proofAddress)]

private def checks (b : Backend) : Bool := Id.run do
  let start := ProofExecution.Registered.empty coreContext
  let runOne := run emptyAxiomPolicy b {} start
  let some (a,s) := runOne (history 1 1) | return false
  let expected := ProofExecution.Registered.Controls.withDefinedType.cache
  return a.frontier == 2 && s.receipts.size == 3 && s.cache.size == 4 &&
    s.cache[1]? == some identityExistence && s.cache[2]? == expected[1]? && s.cache[3]? == expected[2]? &&
    (runOne (history 0 1)).isNone && (runOne (history 1 0)).isNone && (runOne (history 1 2)).isNone &&
    (runOne (history 1 1 ++ [.event 2 (.constant (org 3) c 1)])).isNone

private def key := "HOL.graph.identity"
private def atWorld (w : Nat) (r : HOLBindingGenesis.Request) : HOLBindingGenesis.Input :=
  .event key w r [0,5,0]

private def grantChecks : Bool := Id.run do
  let base : List HOLBindingGenesis.Input := (history 1 1).filterMap fun
    | .syntaxRow r => some (.syntaxRow r)
    | .table r => some (.table r)
    | .event w e => some (atWorld w (.registered e))
    | .alternatives _ => none
  let grant : HOLLightMetagraph.Grant :=
    ⟨"identity",identityExistence,([ProofExecution.Registered.Controls.existenceNode],0)⟩
  let check := fun rows => HOLBindingWire.receive key emptyAxiomPolicy [grant] coreContext (HOLBindingWire.encode rows)
  let imported := atWorld 0 (.grant (org 3) 0 "identity" 0)
  let reuse := fun w i => atWorld w (.registered (.inference ⟨.trans i i,0,org 4⟩))
  let some out := check (base ++ [imported,reuse 0 4]) | return false
  return out.state.cache.size == 6 && out.state.worlds.size == 3 && out.graph.length == 5 &&
    out.state.cache[5]? == some identityExistence &&
    (check (base ++ [atWorld 0 (.grant (org 3) 0 "different" 0)])).isNone &&
    (check (base ++ [atWorld 0 (.grant (org 3) 1 "identity" 0)])).isNone &&
    (check (base ++ [imported,reuse 0 1])).isNone &&
    (check (base ++ [.event "other" 0 (.grant (org 3) 0 "identity" 0) []])).isNone

/- Two source declarations can print the same name and type. Even a coherent
change of that symbol in both REFL's input and its expected theorem must be
checked against the actual earlier definition body. -/
private def definitionUse (provenance : ConstProvenance) : HOLBindingWire.Graph := Id.run do
  let t := CanonicalTerm.constant (.mk c provenance) (.function .bool .bool)
  let encoded := encodeClosed #[] t
  let result := encodeClosed encoded.growth.target (CanonicalTerm.equalityOfSameType t t rfl)
  let ty := emitType result.growth.target .bool
  let rows := encoded.growth.rows ++ result.growth.rows ++ ty.growth.rows
  return HOLBindingWire.encode (rows.map HOLBindingGenesis.Input.syntaxRow ++ [
    .table (.named (.var x ty.root.id)), .table (.named (.abs x ty.root.id 0)),
    .table (.sequent ⟨[],result.root.id⟩), .table (.theoremRow ⟨0,[]⟩),
    atWorld 0 (.registered (.constant (org 0) c 1)),
    atWorld 1 (.registered (.inference ⟨.refl encoded.root.id,0,org 1⟩))])

private def provenanceChecks : Bool := Id.run do
  let check := HOLBindingWire.receive key emptyAxiomPolicy [] coreContext
  let valid := definitionUse (.defined DefinitionAdapters.Controls.identitySource)
  let some out := check valid | return false
  let shadow := Name.global "shadow"
  let alternate := SourceTerm.abs shadow .bool (.var shadow .bool)
  return out.graph.length == 2 && out.state.cache.size == 2 &&
    (check (definitionUse .undefined)).isNone && (check (definitionUse (.defined alternate))).isNone &&
    (check {valid with data := valid.data ++ [.pair valid.data.length 0]}).isNone

#guard provenanceChecks
#guard grantChecks
#guard checks .dag
#guard checks .flat
#guard checks .frames
end Mettapedia.Logic.TierZero.Adequacy.HOLBindingMetagraph.Controls
