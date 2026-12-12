module

public import Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv

/-! # Exact steps of the derivation-word machine

A simulation square records both encoded endpoints. The singleton on the word
side observes the full ordered successor list. A fault consumes a record and
its final word term carries a node store. A rejected inference can carry the
store returned by parent resolution.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.DerivationCheckMachine
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineLanguageDef
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv

variable {Formula Rule Evidence Provenance Obligation ServiceState : Type}
variable [DecidableEq Formula] [DecidableEq Rule] [DecidableEq Evidence]
  [DecidableEq Provenance] [DecidableEq Obligation] [DecidableEq ServiceState]

abbrev StepSquare (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (words nextWords : DerivationCheckMachineBinary.WordProgram)
    (before after : Config Formula Rule Evidence Provenance Obligation ServiceState)
    (source target : Pattern) : Prop :=
  EncodesConfig host words before source ∧ step? host.services before = some after ∧
    rewriteAt (engineBasePremises (relationEnv host)) language 1 source = [target] ∧
    EncodesConfig host nextWords after target

/-- Even two copies of the expected result violate exact one-step simulation. -/
theorem not_stepSquare_of_duplicate {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {words nextWords : DerivationCheckMachineBinary.WordProgram}
    {before after : Config Formula Rule Evidence Provenance Obligation ServiceState} {source target : Pattern}
    (twice : rewriteAt (engineBasePremises (relationEnv host)) language 1 source = [target, target]) :
    ¬ StepSquare host words nextWords before after source target := by
  intro square
  exact List.cons_ne_nil _ _ (List.cons.inj (twice.symm.trans square.2.2.1)).2

abbrev RecordFaultSquare (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord) (rest : DerivationCheckMachineBinary.WordProgram)
    (before : State Formula Rule Evidence Provenance Obligation ServiceState)
    (nodes root service : Pattern) (fault : Fault) (haltedNodes : Pattern := nodes) : Prop :=
  StepSquare host (record :: rest) rest (.running before) (.halted (.fault fault))
    (run (recordsCons (wordsPattern record) (recordsPattern rest)) nodes (indexPattern before.nextId)
      root service)
    (halted (DerivationCheckMachineLanguageDef.outcomeFault (faultPattern fault)) haltedNodes)

/-- Once the instruction and state fields are decoded, a fault square holds
exactly when the semantic step faults and the authored table gives its unique
encoded successor. This applies at either root state and at every instruction. -/
theorem recordFaultSquare_iff {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {record : DerivationCheckMachineBinary.WordRecord} {rest : DerivationCheckMachineBinary.WordProgram}
    {instruction : Instruction Formula Rule Evidence Provenance Obligation}
    {instructions : List (Instruction Formula Rule Evidence Provenance Obligation)}
    {nodes haltedNodes : List (Node Formula)} {nextId : Nat} {root : Option (RootClaim Formula Obligation)}
    {service : ServiceState} {nodesValue rootValue serviceValue haltedValue : Pattern} {fault : Fault}
    (headRead : DerivationCheckMachineBinary.decodeInstructionUsing? host.codecs.decoders record = some instruction)
    (tailRead : DerivationCheckMachineBinary.decodeProgramUsing? host.codecs.decoders rest = some instructions)
    (rootRead : rootPattern? host root = some rootValue)
    (serviceRead : encodeServiceState? host service = some serviceValue)
    (nodesRead : nodesPattern? host nodes = some nodesValue)
    (haltedRead : nodesPattern? host haltedNodes = some haltedValue) :
    let before : State Formula Rule Evidence Provenance Obligation ServiceState :=
      ⟨instruction :: instructions, nodes, nextId, root, service⟩
    RecordFaultSquare host record rest before nodesValue rootValue serviceValue fault haltedValue ↔
      step? host.services (.running before) = some (.halted (.fault fault)) ∧
      rewriteAt (engineBasePremises (relationEnv host)) language 1
        (run (recordsCons (wordsPattern record) (recordsPattern rest)) nodesValue (indexPattern nextId)
          rootValue serviceValue) =
        [halted (DerivationCheckMachineLanguageDef.outcomeFault (faultPattern fault)) haltedValue] := by
  constructor
  · intro square
    exact ⟨square.2.1, square.2.2.1⟩
  · rintro ⟨semantic, word⟩
    refine ⟨⟨?_, ?_⟩, semantic, word, ⟨haltedNodes, ⟨?_⟩⟩⟩
    · exact Option.bind_eq_some_iff.mpr ⟨instruction, headRead,
        Option.bind_eq_some_iff.mpr ⟨instructions, tailRead, rfl⟩⟩
    · exact Option.bind_eq_some_iff.mpr ⟨nodesValue, nodesRead,
        Option.bind_eq_some_iff.mpr ⟨rootValue, rootRead,
          Option.bind_eq_some_iff.mpr ⟨serviceValue, serviceRead, rfl⟩⟩⟩
    · exact Option.bind_eq_some_iff.mpr ⟨haltedValue, haltedRead, rfl⟩

/-- The fault outcome alone does not determine the retained store. The exact
encoded rewrite fixes it, including any store returned by parent resolution. -/
theorem recordFaultSquare_haltedNodes_unique
    {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {record : DerivationCheckMachineBinary.WordRecord} {rest : DerivationCheckMachineBinary.WordProgram}
    {before : State Formula Rule Evidence Provenance Obligation ServiceState}
    {nodes root service firstNodes secondNodes : Pattern} {fault : Fault}
    (first : RecordFaultSquare host record rest before nodes root service fault firstNodes)
    (second : RecordFaultSquare host record rest before nodes root service fault secondNodes) :
    firstNodes = secondNodes := by
  have encoded := (List.cons.inj (first.2.2.1.symm.trans second.2.2.1)).1
  have fields := (Pattern.apply.inj encoded).2
  exact (List.cons.inj (List.cons.inj fields).2).1

/-- In particular, reusing the wrong store fails the same exact fault square. -/
theorem not_recordFaultSquare_of_wrong_haltedNodes
    {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {record : DerivationCheckMachineBinary.WordRecord} {rest : DerivationCheckMachineBinary.WordProgram}
    {before : State Formula Rule Evidence Provenance Obligation ServiceState}
    {nodes root service retained wrong : Pattern} {fault : Fault}
    (actual : RecordFaultSquare host record rest before nodes root service fault retained)
    (different : wrong ≠ retained) :
    ¬ RecordFaultSquare host record rest before nodes root service fault wrong :=
  fun forged => different (recordFaultSquare_haltedNodes_unique forged actual)

end Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation
