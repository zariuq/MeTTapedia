module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis

/-! # Positive end-to-end genesis chain and backwards-only negative discriminators

Exercises `HOLLightMetagraphGenesis` over real `coreContext` (`emptyAxiomPolicy`)
combining all four vertex kinds (local proof, carrier-changing type definition
citing its existence witness by `.premise` port, constant definition extending
the evolved theory frontier, and imported theorem grant bound by `.grantRef`
port) together with cyclic `.alternative` search ports.

Provides seven concrete, independently checked discriminators showing that
backwards-only but unauthorized or invalid declarations are unconditionally
refused:
  D1. Backwards stale-world shadowed constant redefinition (`worldRef 0` at active frontier `2`)
  D2. Duplicate constant redefinition at the active frontier (`worldRef 2`)
  D3. Backwards stale-world shadowed type redefinition (`worldRef 0` at active frontier `1`)
  D4. Backwards `typeDef` citing a real cached theorem that mismatches `request.existence`
  D5. Backwards `proof` at earlier `worldRef 0` citing a strictly-backwards premise from `world 1`
  D6. Backwards `proof` using an undeclared constant (`notDeclared`)
  D7. Backwards `importGrant` referencing a forged grant certificate at valid slot `0`
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis.Controls

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.DefinitionAdapters.ContextControls
open Mettapedia.Languages.HOLLight.ProofExecution.Registered.Controls
open Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph (Grant marks)

def worldKey : String := "HOL.genesis.core"

/-- Certified receiver grant library containing one genuine axiom-free proof of
`identityExistence` (`⊢ (λx:bool. x) = (λx:bool. x)`). -/
def validGrant : Grant :=
  ⟨"refl-identity", identityExistence, ([existenceNode], 0)⟩

def validLib : List Grant := [validGrant]

/-- Forged grant claiming `falseExistence` (`⊢ F`) while supplying the proof of
`identityExistence`. -/
def forgedGrant : Grant :=
  ⟨"forged-falsity", falseExistence, ([existenceNode], 0)⟩

def forgedLib : List Grant := [forgedGrant]

/-- Vertex 0: local `REFL` proof of `identityExistence` at root `worldRef 0`,
decorated with a cyclic `.alternative 4` search port. -/
def v0Existence : GenesisVertex :=
  { worldKey := worldKey
    origin := ("refl", 0)
    payload := .proof existenceNode.witness identityExistence
      ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0, .alternative 4] ++
        (marks existenceNode.witness identityExistence).map
          (fun m => .evidence (.proof m)) }

/-- Vertex 1: carrier-changing `typeDef` for `identityFunction`, citing
`v0Existence` via backwards `.premise 0` at active frontier `worldRef 0`,
advancing the genesis frontier from `world 0` to `world 1`. -/
def v1TypeDef : GenesisVertex :=
  { worldKey := worldKey
    origin := ("define-type", 1)
    payload := .typeDef identityTypeRequest ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0, .premise 0, .alternative 0,
       .evidence (.typeDef identityTypeRequest.typeName
         identityTypeRequest.abstractionName identityTypeRequest.representationName)] }

/-- Vertex 2: `constantDef` introducing `identity := λx:bool. x` at active
frontier `worldRef 1`, advancing the genesis frontier from `world 1` to `world 2`. -/
def v2ConstDef : GenesisVertex :=
  { worldKey := worldKey
    origin := ("define-const", 2)
    payload := .constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource
      ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 1, .alternative 1,
       .evidence (.constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource)] }

/-- Vertex 3: imported theorem grant bound by reference (`.grantRef 0`) and
explicitly scoped to historical root `worldRef 0`, with cyclic `.alternative 2`. -/
def v3ImportGrant : GenesisVertex :=
  { worldKey := worldKey
    origin := ("import-grant", 3)
    payload := .importGrant identityExistence
    ports :=
      [.worldRef 0, .grantRef 0, .alternative 2,
       .evidence (.grant 0 (some "refl-identity"))] }

def transReq : RuleRequest :=
  .inference (.trans identityExistence identityExistence)

/-- Vertex 4: downstream `TRANS` proof in evolved `worldRef 2` combining
local proof `cache[0]` and imported grant `cache[4]` via ordered `.premise` ports,
with cyclic `.alternative 0`. -/
def v4Trans : GenesisVertex :=
  { worldKey := worldKey
    origin := ("trans-local-and-grant", 4)
    payload := .proof transReq identityExistence ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 2, .premise 0, .premise 4, .alternative 0] ++
        (marks transReq identityExistence).map (fun m => .evidence (.proof m)) }

/-- Full positive genesis chain exercising all 4 vertex kinds + cyclic search edges. -/
def fullChain : GenesisGraph :=
  [v0Existence, v1TypeDef, v2ConstDef, v3ImportGrant, v4Trans]

/-! ## Step-by-step checked positive replay of `fullChain` -/

def stateAfterV0 : GenesisState :=
  ⟨#[coreContext], #[0], #[identityExistence],
    #[.registered ⟨existenceCommand, [identityExistence]⟩]⟩

private theorem v0_step :
    stepGenesis worldKey emptyAxiomPolicy validLib (GenesisState.initial coreContext) v0Existence =
      some stateAfterV0 := by
  have hchk : existenceCommand.check emptyAxiomPolicy coreContext #[] =
      some ⟨coreContext, [identityExistence]⟩ := by
    obtain ⟨res, hres, hctx, hcache, _⟩ :=
      ProofExecution.Registered.apply_result emptyAxiomPolicy existence_applied
    have h1 : res.context = coreContext := hctx.symm
    have h2 : res.theorems = [identityExistence] := by
      have h3 := congrArg Array.toList hcache
      simpa [withExistence, ProofExecution.Registered.empty] using h3.symm
    cases res; simp at h1 h2; subst h1; subst h2; exact hres
  have hports : worldRefs v0Existence.ports = [0] ∧
      premiseRefs v0Existence.ports = [] ∧
      grantRefs v0Existence.ports = [] ∧
      evidenceMarks v0Existence.ports =
        (marks existenceNode.witness identityExistence).map GenesisMark.proof := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [v0Existence, worldRefs, List.filterMap_map]
    · simp [v0Existence, premiseRefs, List.filterMap_map]
    · simp [v0Existence, grantRefs, List.filterMap_map]
    · simp [v0Existence, evidenceMarks, List.filterMap_map]
  unfold stepGenesis
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
  simp only [v0Existence, GenesisState.initial, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, decide_true, Bool.true_and, premisesInWorld]
  change (match existenceCommand.check emptyAxiomPolicy coreContext #[] with
    | none => none | some out => _) = _
  rw [hchk]
  rfl

def stateAfterV1 : GenesisState :=
  ⟨#[coreContext, definedType.context], #[0, 1, 1],
    #[identityExistence, definedType.output.abstractionRepresentationTheorem,
      definedType.output.representationAbstractionTheorem],
    #[.registered ⟨existenceCommand, [identityExistence]⟩,
      .registered ⟨typeCommand,
        [definedType.output.abstractionRepresentationTheorem,
         definedType.output.representationAbstractionTheorem]⟩]⟩

private theorem v1_step :
    stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV0 v1TypeDef =
      some stateAfterV1 := by
  have hchk : typeCommand.check emptyAxiomPolicy coreContext #[identityExistence] =
      some ⟨definedType.context,
        [definedType.output.abstractionRepresentationTheorem,
         definedType.output.representationAbstractionTheorem]⟩ := by
    obtain ⟨res, hres, hctx, hcache, _⟩ :=
      ProofExecution.Registered.apply_result emptyAxiomPolicy type_definition_applied
    have h1 : res.context = definedType.context := hctx.symm
    have h2 : res.theorems =
        [definedType.output.abstractionRepresentationTheorem,
         definedType.output.representationAbstractionTheorem] := by
      have h3 := congrArg Array.toList hcache
      simpa [withDefinedType, withExistence] using h3.symm
    cases res; simp at h1 h2; subst h1; subst h2; exact hres
  have hports : worldRefs v1TypeDef.ports = [0] ∧
      premiseRefs v1TypeDef.ports = [0] ∧
      grantRefs v1TypeDef.ports = [] ∧
      evidenceMarks v1TypeDef.ports =
        [.typeDef identityTypeRequest.typeName identityTypeRequest.abstractionName
          identityTypeRequest.representationName] := by
    refine ⟨rfl, rfl, rfl, rfl⟩
  unfold stepGenesis
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
  have hact : stateAfterV0.activeWorld = 0 := rfl
  have hpiw : premisesInWorld stateAfterV0.worldOfTheorem 0 [0] = true := rfl
  have hw0 : stateAfterV0.worlds[0]? = some coreContext := rfl
  simp only [v1TypeDef, hact, hpiw, hw0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_nil, decide_true, Bool.true_and]
  change (match typeCommand.check emptyAxiomPolicy coreContext #[identityExistence] with
    | none => none | some out => _) = _
  rw [hchk]
  rfl

theorem prefix_v0_v1_checked :
    replayGenesis worldKey emptyAxiomPolicy validLib coreContext [v0Existence, v1TypeDef] =
      some stateAfterV1 := by
  simp [replayGenesis, replayGenesisFrom, v0_step, v1_step]

private theorem identity_const_admitted_in_definedType :
    ∃ res : ContextConstantDefinitionResult,
      admitConstantInTheory definedType.context ProofExecution.Registered.Controls.certificates
        (Name.global "identity") DefinitionAdapters.Controls.identitySource = some res ∧
      theoremFormedB res.context.signature ProofExecution.Registered.Controls.certificates
        res.output.definitionTheorem = true := by
  have hadmRes := admitSourceTypeInTheory_result defined_type_admitted
  have hcoreRes := admitTypeInTheory_result hadmRes.2.1
  have hincCore : baseContext.signature.Includes definedType.context.signature :=
    core_includes.trans hadmRes.1
  have hsrc : checkSource definedType.context.signature
      ProofExecution.Registered.Controls.certificates
      DefinitionAdapters.Controls.identitySource = some DefinitionAdapters.Controls.identityTerm := by
    simp only [checkSource, DefinitionAdapters.Controls.identitySource_checked, bind, Option.bind,
      DefinitionAdapters.Controls.identityTerm, annotationsFormedB, typeFormedB, Ty.bool,
      List.attach_nil, List.all_nil]
    have hbool : definedType.context.signature.typeOperators TypeOp.bool = some 0 :=
      hincCore.1 TypeOp.bool 0 boolean_registered
    simp [hbool]
  have hty : typeFormedB definedType.context.signature
      DefinitionAdapters.Controls.identityTerm.ty = true :=
    (typeFormedB_eq_true_iff _ _).mpr
      ((TypeFormed.function _ function_registered boolean_formed boolean_formed).mono hincCore)
  have hfresh : DefinedSymbolName.constant (Name.global "identity") ∉ definedType.context.names := by
    change DefinedSymbolName.constant (Name.global "identity") ∉ definedType.core.context.names
    rw [hcoreRes.2.2.2.2.1]
    simp [extendTypeNames, identityTypeRequest, coreContext, baseContext, booleanContext,
      TheoryContext.addConstant, TheoryContext.addTypeOperator, TheoryContext.empty,
      constantName, operatorName, Const.equality, TypeOp.bool, TypeOp.function, Name.global]
  have hbaseAdm := (admitConstant_isSome_iff ∅ (Name.global "identity")
    DefinitionAdapters.Controls.identitySource).mp DefinitionAdapters.Controls.identity_definition_admitted
  have hnameAdm : ConstantAdmissible definedType.context.names (Name.global "identity")
      DefinitionAdapters.Controls.identitySource := ⟨hfresh, hbaseAdm.2⟩
  have hisSome : (admitConstantInTheory definedType.context
      ProofExecution.Registered.Controls.certificates (Name.global "identity")
      DefinitionAdapters.Controls.identitySource).isSome = true :=
    (admitConstantInTheory_isSome_iff ..).mpr
      ⟨DefinitionAdapters.Controls.identityTerm, hsrc,
        (typeFormedB_eq_true_iff _ _).mp hty, hnameAdm⟩
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hisSome
  refine ⟨res, hres, ?_⟩
  have hr := admitConstantInTheory_result hres
  have hconstEq := hr.2.2.2.2.2.1
  have hckDef := hr.2.2.2.2.1
  have hdefEq : res.definition = DefinitionAdapters.Controls.identityTerm := by
    rw [hsrc] at hr; exact (Option.some.inj hr.1).symm
  have houtEq : res.output =
      makeConstantDefinition (Name.global "identity")
        DefinitionAdapters.Controls.identitySource
        DefinitionAdapters.Controls.identityTerm := by
    unfold checkConstantDefinition at hckDef
    rw [DefinitionAdapters.Controls.identitySource_checked] at hckDef
    dsimp only at hckDef
    split_ifs at hckDef
    exact (Option.some.inj hckDef).symm
  have hboolRes : res.context.signature.typeOperators TypeOp.bool = some 0 :=
    (hincCore.trans hr.2.2.1).1 TypeOp.bool 0 boolean_registered
  have hfunRes : res.context.signature.typeOperators TypeOp.function = some 2 :=
    (hincCore.trans hr.2.2.1).1 TypeOp.function 2 function_registered
  have heqCore : coreContext.signature.constants Const.equality =
      some (Ty.equality (.var equalityParameter)) :=
    baseContext.addConstant_registered Const.equality (Ty.equality (.var equalityParameter))
      equality_schema_formed _
  have heqRes : res.context.signature.constants Const.equality =
      some (Ty.equality (.var equalityParameter)) :=
    (hadmRes.1.trans hr.2.2.1).2 Const.equality _ heqCore
  have hconstSig : res.context.signature.constants
      (Const.mk (Name.global "identity") (.defined DefinitionAdapters.Controls.identitySource)) =
      some DefinitionAdapters.Controls.identityTerm.ty := by
    have h1 := hconstEq
    rw [houtEq, hdefEq] at h1
    exact h1
  rw [houtEq]
  simp [makeConstantDefinition, theoremFormedB, sequentFormedB, Theorem.emptyResult,
    CanonicalTerm.equalityOfSameType, CanonicalTerm.equalityDB, CanonicalTerm.constant,
    annotationsFormedB, typeFormedB, constantInstanceB, DefinitionAdapters.Controls.identityTerm,
    Ty.equality, Ty.function, Ty.bool, hboolRes, hfunRes, heqRes, hconstSig]
  simp [ProofExecution.Registered.Controls.certificates, Const.same, Const.equality,
    Ty.destFunction?, TypeOp.same, TypeOp.function, TypeSubst.lookup, equalityParameter,
    Name.global]

private theorem grant_ok_in_core :
    HOLLightMetagraph.grantOK emptyAxiomPolicy coreContext validGrant = true := by
  decide +kernel

private theorem trans_req_instance :
    transReq.isInstance emptyAxiomPolicy [identityExistence, identityExistence]
      identityExistence = true := by
  decide +kernel

/-- Positive end-to-end theorem: the full 5-vertex genesis metagraph (local proof
+ typeDef citing `.premise 0` + constantDef extending `world 1` + imported grant
at historical `world 0` + downstream `TRANS` combining local proof and grant,
with cyclic `.alternative` search ports) is accepted, yields 3 chronological
worlds and 6 cached theorems, registers `identity` in `st.activeContext.names`,
and carries every cached theorem into a full-domain extensional Henkin model. -/
theorem fullChain_checked :
    ∃ st, replayGenesis worldKey emptyAxiomPolicy validLib coreContext fullChain = some st ∧
      st.worlds.size = 3 ∧
      st.cache.size = 6 ∧
      st.cache[5]? = some identityExistence ∧
      DefinedSymbolName.constant (Name.global "identity") ∈ st.activeContext.names := by
  obtain ⟨res, hres, hform⟩ := identity_const_admitted_in_definedType
  let cmd2 := ProofExecution.Registered.Command.constant ("define-const", 2)
    (Name.global "identity") DefinitionAdapters.Controls.identitySource
    ProofExecution.Registered.Controls.certificates
  let st2 : GenesisState :=
    ⟨#[coreContext, definedType.context, res.context], #[0, 1, 1, 2],
      #[identityExistence, definedType.output.abstractionRepresentationTheorem,
        definedType.output.representationAbstractionTheorem, res.output.definitionTheorem],
      stateAfterV1.receipts.push (.registered ⟨cmd2, [res.output.definitionTheorem]⟩)⟩
  have hv2 : stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV1 v2ConstDef = some st2 := by
    have hports : worldRefs v2ConstDef.ports = [1] ∧
        premiseRefs v2ConstDef.ports = [] ∧
        grantRefs v2ConstDef.ports = [] ∧
        evidenceMarks v2ConstDef.ports =
          [.constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource] := by
      refine ⟨rfl, rfl, rfl, rfl⟩
    unfold stepGenesis
    rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
    have hact : stateAfterV1.activeWorld = 1 := rfl
    have hw1 : stateAfterV1.worlds[1]? = some definedType.context := rfl
    simp only [v2ConstDef, hact, hw1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_nil, decide_true, Bool.true_and]
    change (match cmd2.check emptyAxiomPolicy definedType.context stateAfterV1.cache with
      | none => none | some out => _) = _
    simp [cmd2, ProofExecution.Registered.Command.check, hres, hform, st2, stateAfterV1]
  let st3 : GenesisState :=
    ⟨st2.worlds, st2.worldOfTheorem.push 0, st2.cache.push identityExistence,
      st2.receipts.push (.imported 0 "refl-identity" identityExistence)⟩
  have hv3 : stepGenesis worldKey emptyAxiomPolicy validLib st2 v3ImportGrant = some st3 := by
    have hports : worldRefs v3ImportGrant.ports = [0] ∧
        premiseRefs v3ImportGrant.ports = [] ∧
        grantRefs v3ImportGrant.ports = [0] ∧
        evidenceMarks v3ImportGrant.ports = [.grant 0 (some "refl-identity")] := by
      refine ⟨rfl, rfl, rfl, rfl⟩
    unfold stepGenesis
    rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
    have hw0 : st2.worlds[0]? = some coreContext := rfl
    have hlib0 : validLib[0]? = some validGrant := rfl
    simp only [v3ImportGrant, hw0, hlib0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_nil, Option.map_some, validGrant, decide_true, Bool.true_and]
    change (if HOLLightMetagraph.grantOK emptyAxiomPolicy coreContext validGrant = true then
      some st3 else none) = some st3
    rw [grant_ok_in_core]
    rfl
  have htransRep :
      (⟨identityExistence, transReq, [0, 4], ("trans-local-and-grant", 4)⟩ :
          ProofExecution.Receipt).replay (ruleWitness emptyAxiomPolicy) st3.cache =
        some (st3.cache.push identityExistence) := by
    simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, st3, st2,
      ruleWitness, trans_req_instance]
  have htransForm :
      ProofExecution.Registered.requestFormedB res.context.signature
        ProofExecution.Registered.Controls.certificates transReq = true ∧
      theoremFormedB res.context.signature
        ProofExecution.Registered.Controls.certificates identityExistence = true := by
    have hadmRes := admitSourceTypeInTheory_result defined_type_admitted
    have hconstRes := admitConstantInTheory_result hres
    have hinc : coreContext.signature.Includes res.context.signature :=
      hadmRes.1.trans hconstRes.2.2.1
    have hboolRes : res.context.signature.typeOperators TypeOp.bool = some 0 :=
      (core_includes.trans hinc).1 TypeOp.bool 0 boolean_registered
    have hfunRes : res.context.signature.typeOperators TypeOp.function = some 2 :=
      (core_includes.trans hinc).1 TypeOp.function 2 function_registered
    have heqCore : coreContext.signature.constants Const.equality =
        some (Ty.equality (.var equalityParameter)) :=
      baseContext.addConstant_registered Const.equality (Ty.equality (.var equalityParameter))
        equality_schema_formed _
    have heqRes : res.context.signature.constants Const.equality =
        some (Ty.equality (.var equalityParameter)) :=
      hinc.2 Const.equality _ heqCore
    constructor
    · simp [ProofExecution.Registered.requestFormedB, transReq, InferenceFormation.check,
        InferenceFormation.types, InferenceFormation.terms]
    · simp [theoremFormedB, sequentFormedB, identityExistence, Theorem.emptyResult,
        CanonicalTerm.equalityOfSameType, CanonicalTerm.equalityDB,
        DefinitionAdapters.Controls.identityTerm, annotationsFormedB, typeFormedB,
        constantInstanceB, Ty.equality, Ty.function, Ty.bool,
        hboolRes, hfunRes, heqRes]
      simp [ProofExecution.Registered.Controls.certificates, Const.same, Const.equality,
        Ty.destFunction?, TypeOp.same, TypeOp.function, TypeSubst.lookup, equalityParameter,
        Name.global]
  have hv4Ports : worldRefs v4Trans.ports = [2] ∧
      premiseRefs v4Trans.ports = [0, 4] ∧
      grantRefs v4Trans.ports = [] ∧
      evidenceMarks v4Trans.ports = (marks transReq identityExistence).map GenesisMark.proof := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [v4Trans, worldRefs, List.filterMap_map]
    · simp [v4Trans, premiseRefs, List.filterMap_map]
    · simp [v4Trans, grantRefs, List.filterMap_map]
    · simp [v4Trans, evidenceMarks, List.filterMap_map]
  let st4 : GenesisState :=
    ⟨st3.worlds, st3.worldOfTheorem ++ #[2], st3.cache ++ #[identityExistence],
      st3.receipts.push (.registered ⟨.proof ⟨identityExistence, transReq, [0, 4],
        ("trans-local-and-grant", 4)⟩ ProofExecution.Registered.Controls.certificates,
        [identityExistence]⟩)⟩
  have hv4 : stepGenesis worldKey emptyAxiomPolicy validLib st3 v4Trans = some st4 := by
    unfold stepGenesis
    rw [hv4Ports.1, hv4Ports.2.1, hv4Ports.2.2.1, hv4Ports.2.2.2]
    have hpiw : premisesInWorld st3.worldOfTheorem 2 [0, 4] = true := by
      simp [st3, st2, premisesInWorld]
    have hlookup2 : st3.worlds[2]? = some res.context := by simp [st3, st2]
    simp only [v4Trans, hlookup2, hpiw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_nil, decide_true, Bool.and_true]
    simp only [ProofExecution.Registered.Command.check, htransRep,
      htransForm.1, htransForm.2, and_self, ↓reduceIte, pure, st4]
    rfl
  refine ⟨st4, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fullChain replayGenesis replayGenesisFrom
    rw [v0_step]
    change (stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV0 v1TypeDef).bind _ = _
    rw [v1_step]
    change (stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV1 v2ConstDef).bind _ = _
    rw [hv2]
    change (stepGenesis worldKey emptyAxiomPolicy validLib st2 v3ImportGrant).bind _ = _
    rw [hv3]
    change (stepGenesis worldKey emptyAxiomPolicy validLib st3 v4Trans).bind _ = _
    rw [hv4]
    rfl
  · simp [st4, st3, st2]
  · simp [st4, st3, st2]
  · simp [st4, st3, st2]
  · have hctx4 : st4.activeContext = res.context := by
      unfold GenesisState.activeContext GenesisState.activeWorld
      simp [st4, st3, st2]
    rw [hctx4, (admitConstantInTheory_result hres).2.2.2.1]
    exact Finset.mem_insert_self _ _

/-- Stripping every cyclic `.alternative` search port from `fullChain` yields
the exact same checked state. -/
theorem fullChain_alternative_invariant :
    replayGenesis worldKey emptyAxiomPolicy validLib coreContext
        (fullChain.map GenesisVertex.stripAlternatives) =
      replayGenesis worldKey emptyAxiomPolicy validLib coreContext fullChain := by
  refine replayGenesis_ignores_alternatives worldKey emptyAxiomPolicy validLib coreContext
    (fullChain.map GenesisVertex.stripAlternatives) fullChain ?_
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  simp only [Function.comp, GenesisVertex.stripAlternatives]
  congr 1
  unfold stripAlternatives
  rw [List.filter_filter]
  congr 1
  funext p
  cases p <;> rfl

/-- Every cached theorem of `fullChain` (including the carrier-changing
`typeDef` abstraction/representation laws, the `constantDef` defining equation,
the historical `importGrant`, and the downstream `TRANS` root) is satisfied in a
full-domain extensional Henkin model over `coreContext`, and falsity with empty
hypotheses cannot appear in `st.cache`. -/
theorem fullChain_models_and_refuses_falsity
    (other : TypeFamilySemantics.OperatorFamilies.{0})
    (assignment : TypeFamilySemantics.Assignment.{0}) :
    ∃ st, replayGenesis worldKey emptyAxiomPolicy validLib coreContext fullChain = some st ∧
      (∃ model : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol,
        model.FullDomains ∧ ∀ fact ∈ st.cache,
          ∃ formula, Translates [] fact.sequent.concl.term .prop formula ∧
            ((∀ hypothesis ∈ translatedHypotheses fact.sequent.hyp, model.models hypothesis) →
              model.models formula)) ∧
      (∀ fact : Theorem, fact.sequent.hyp = ∅ →
        Translates [] fact.sequent.concl.term .prop PrimitiveSentences.falsityFormula →
        fact ∉ st.cache) := by
  obtain ⟨st, hchain, _, _, _, _⟩ := fullChain_checked
  refine ⟨st, hchain,
    replayGenesis_models worldKey validLib coreContext
      MixedDefinitionModelFamily.Controls.primitives hchain other assignment,
    fun fact hhyp htrans =>
      replayGenesis_refuses_falsity worldKey validLib coreContext
        MixedDefinitionModelFamily.Controls.primitives hchain other assignment fact hhyp htrans⟩

/-! ## Seven Concrete Backwards-Only Unauthorized / Invalid Declaration Discriminators -/

private theorem replayGenesis_append (key : String) (policy : AxiomPolicy) [DecidablePred policy]
    (lib : List Grant) (initial : TheoryContext) (g₁ g₂ : GenesisGraph) :
    replayGenesis key policy lib initial (g₁ ++ g₂) =
      (replayGenesis key policy lib initial g₁).bind
        (replayGenesisFrom key policy lib · g₂) := by
  unfold replayGenesis
  generalize GenesisState.initial initial = s
  induction g₁ generalizing s with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.cons_append, replayGenesisFrom]
      cases stepGenesis key policy lib s v with
      | none => rfl
      | some m => exact ih m

/-- D1: Backwards-only `constantDef` trying to shadow `identity` by citing stale
earlier `worldRef 0` (where `identity` WAS fresh!) after `fullChain` reached
`activeWorld = 2`. -/
def d1StaleConstDef : GenesisVertex :=
  { worldKey := worldKey
    origin := ("stale-shadow-const", 5)
    payload := .constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource
      ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0,
       .evidence (.constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource)] }

theorem d1_stale_world_shadowed_const_refused :
    replayGenesis worldKey emptyAxiomPolicy validLib coreContext (fullChain ++ [d1StaleConstDef]) =
      none := by
  obtain ⟨st, hchain, hworlds, _, _, _⟩ := fullChain_checked
  rw [replayGenesis_append, hchain]
  simp only [Option.bind_some, replayGenesisFrom]
  have hstep := backwards_stale_world_constantDef_refused worldKey emptyAxiomPolicy validLib st
    d1StaleConstDef (w := 0) rfl rfl (by change 0 < st.worlds.size - 1; omega)
  simp [hstep]

/-- D2: Backwards-only duplicate `constantDef` for `identity` at the active
frontier `worldRef 2` (refused by genuine `admitConstantInTheory` freshness). -/
def d2DupActiveConstDef : GenesisVertex :=
  { d1StaleConstDef with
    origin := ("dup-active-const", 5)
    ports :=
      [.worldRef 2,
       .evidence (.constantDef (Name.global "identity") DefinitionAdapters.Controls.identitySource)] }

theorem d2_duplicate_const_at_active_frontier_refused :
    replayGenesis worldKey emptyAxiomPolicy validLib coreContext (fullChain ++ [d2DupActiveConstDef]) =
      none := by
  obtain ⟨st, hchain, _, _, _, hused⟩ := fullChain_checked
  have hinv := replayGenesis_invariant worldKey emptyAxiomPolicy validLib coreContext hchain
  rw [replayGenesis_append, hchain]
  simp only [Option.bind_some, replayGenesisFrom]
  have hstep := backwards_duplicate_constantDef_refused worldKey emptyAxiomPolicy validLib hinv
    d2DupActiveConstDef rfl hused
  simp [hstep]

/-- D3: Backwards-only stale-world `typeDef` targeting `worldRef 0` with valid
backwards `.premise 0` after `world 1` is already active. -/
theorem d3_stale_world_typeDef_refused :
    stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV1 v1TypeDef = none := by
  apply backwards_stale_world_typeDef_refused worldKey emptyAxiomPolicy validLib stateAfterV1
    v1TypeDef (w := 0) rfl rfl
  simp [stateAfterV1, GenesisState.activeWorld]

/-- D4: Backwards-only `typeDef` citing real cached theorem `0` (`identityExistence`)
while requesting a mismatched existence statement (`falseExistence`). -/
def d4WrongExistenceTypeDef : GenesisVertex :=
  { worldKey := worldKey
    origin := ("wrong-existence", 1)
    payload := .typeDef { identityTypeRequest with existence := falseExistence }
      ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0, .premise 0,
       .evidence (.typeDef identityTypeRequest.typeName
         identityTypeRequest.abstractionName identityTypeRequest.representationName)] }

theorem d4_backwards_wrong_existence_typeDef_refused :
    stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV0 d4WrongExistenceTypeDef = none := by
  have hnone : wrongExistenceCommand.check emptyAxiomPolicy coreContext #[identityExistence] = none := by
    have h := wrong_existence_refused
    unfold ProofExecution.Registered.apply at h
    cases hc : wrongExistenceCommand.check emptyAxiomPolicy coreContext #[identityExistence] with
    | none => rfl
    | some _ => simp [withExistence, hc] at h
  have hports : worldRefs d4WrongExistenceTypeDef.ports = [0] ∧
      premiseRefs d4WrongExistenceTypeDef.ports = [0] ∧
      grantRefs d4WrongExistenceTypeDef.ports = [] ∧
      evidenceMarks d4WrongExistenceTypeDef.ports =
        [.typeDef identityTypeRequest.typeName identityTypeRequest.abstractionName
          identityTypeRequest.representationName] := by
    refine ⟨rfl, rfl, rfl, rfl⟩
  unfold stepGenesis
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
  have hact : stateAfterV0.activeWorld = 0 := rfl
  have hpiw : premisesInWorld stateAfterV0.worldOfTheorem 0 [0] = true := rfl
  have hw0 : stateAfterV0.worlds[0]? = some coreContext := rfl
  simp only [d4WrongExistenceTypeDef, hact, hpiw, hw0, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, List.isEmpty_nil, decide_true, Bool.true_and]
  change (match wrongExistenceCommand.check emptyAxiomPolicy coreContext #[identityExistence] with
    | none => none | some out => _) = none
  rw [hnone]

/-- D5: Backwards-only `proof` targeting earlier `worldRef 0` while citing
strictly-backwards cached `.premise 1` (`abs_rep`, which was only certified in
later `world 1`). Refused by `premisesInWorld` scope check. -/
def d5CrossWorldPremiseProof : GenesisVertex :=
  let req := RuleRequest.inference (.trans definedType.output.abstractionRepresentationTheorem
    definedType.output.abstractionRepresentationTheorem)
  { worldKey := worldKey
    origin := ("cross-world-escape", 2)
    payload := .proof req definedType.output.abstractionRepresentationTheorem
      ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0, .premise 1, .premise 1] ++
        (marks req definedType.output.abstractionRepresentationTheorem).map
          (fun m => .evidence (.proof m)) }

theorem d5_backwards_cross_world_premise_escape_refused :
    stepGenesis worldKey emptyAxiomPolicy validLib stateAfterV1 d5CrossWorldPremiseProof = none := by
  apply backwards_future_world_premise_refused worldKey emptyAxiomPolicy validLib stateAfterV1
    d5CrossWorldPremiseProof (w := 0) (p := 1) (pw := 1)
  · simp [d5CrossWorldPremiseProof, worldRefs, List.filterMap_map]
  · rfl
  · simp [d5CrossWorldPremiseProof, premiseRefs, List.filterMap_map]
  · rfl
  · decide

/-- D6: Backwards-only `proof` at `worldRef 0` applying `REFL` to an undeclared
constant (`notDeclared`). Refused by genuine `requestFormedB`. -/
def d6UndeclaredProof : GenesisVertex :=
  let req := RuleRequest.inference (.refl undeclaredTerm)
  { worldKey := worldKey
    origin := ("undeclared", 0)
    payload := .proof req undeclaredReflexivity ProofExecution.Registered.Controls.certificates
    ports :=
      [.worldRef 0] ++ (marks req undeclaredReflexivity).map (fun m => .evidence (.proof m)) }

theorem d6_backwards_undeclared_constant_refused :
    stepGenesis worldKey emptyAxiomPolicy validLib (GenesisState.initial coreContext) d6UndeclaredProof =
      none := by
  have hnone : undeclaredCommand.check emptyAxiomPolicy coreContext #[] = none := by
    have h := undeclared_constant_refused
    unfold ProofExecution.Registered.apply at h
    cases hc : undeclaredCommand.check emptyAxiomPolicy coreContext #[] with
    | none => rfl
    | some _ => simp [ProofExecution.Registered.empty, hc] at h
  have hports : worldRefs d6UndeclaredProof.ports = [0] ∧
      premiseRefs d6UndeclaredProof.ports = [] ∧
      grantRefs d6UndeclaredProof.ports = [] ∧
      evidenceMarks d6UndeclaredProof.ports =
        (marks (.inference (.refl undeclaredTerm)) undeclaredReflexivity).map GenesisMark.proof := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [d6UndeclaredProof, worldRefs, List.filterMap_map]
    · simp [d6UndeclaredProof, premiseRefs, List.filterMap_map]
    · simp [d6UndeclaredProof, grantRefs, List.filterMap_map]
    · simp [d6UndeclaredProof, evidenceMarks, List.filterMap_map]
  unfold stepGenesis
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
  simp only [d6UndeclaredProof, GenesisState.initial, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, List.isEmpty_nil, decide_true, Bool.true_and, premisesInWorld]
  change (match undeclaredCommand.check emptyAxiomPolicy coreContext #[] with
    | none => none | some out => _) = none
  rw [hnone]

/-- D7: Backwards-only `importGrant` citing valid grant slot `0` in `forgedLib`
(whose certificate proves `identityExistence`, not claimed `falseExistence`). -/
def d7ForgedGrantVertex : GenesisVertex :=
  { worldKey := worldKey
    origin := ("forged-grant", 0)
    payload := .importGrant falseExistence
    ports :=
      [.worldRef 0, .grantRef 0, .evidence (.grant 0 (some "forged-falsity"))] }

theorem d7_forged_grant_refused :
    stepGenesis worldKey emptyAxiomPolicy forgedLib (GenesisState.initial coreContext) d7ForgedGrantVertex =
      none := by
  have hbad : HOLLightMetagraph.grantOK emptyAxiomPolicy coreContext forgedGrant = false := by
    decide +kernel
  have hports : worldRefs d7ForgedGrantVertex.ports = [0] ∧
      premiseRefs d7ForgedGrantVertex.ports = [] ∧
      grantRefs d7ForgedGrantVertex.ports = [0] ∧
      evidenceMarks d7ForgedGrantVertex.ports = [.grant 0 (some "forged-falsity")] := by
    refine ⟨rfl, rfl, rfl, rfl⟩
  unfold stepGenesis
  rw [hports.1, hports.2.1, hports.2.2.1, hports.2.2.2]
  have hw0 : (GenesisState.initial coreContext).worlds[0]? = some coreContext := rfl
  have hlib0 : forgedLib[0]? = some forgedGrant := rfl
  have hname : forgedGrant.name = "forged-falsity" := rfl
  have hclaim : forgedGrant.claim = falseExistence := rfl
  simp only [d7ForgedGrantVertex, hw0, hlib0, hname, hclaim, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Option.map_some, decide_true,
    Bool.true_and, hbad]

#print axioms fullChain_checked
#print axioms fullChain_alternative_invariant
#print axioms fullChain_models_and_refuses_falsity
#print axioms d1_stale_world_shadowed_const_refused
#print axioms d2_duplicate_const_at_active_frontier_refused
#print axioms d3_stale_world_typeDef_refused
#print axioms d4_backwards_wrong_existence_typeDef_refused
#print axioms d5_backwards_cross_world_premise_escape_refused
#print axioms d6_backwards_undeclared_constant_refused
#print axioms d7_forged_grant_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphGenesis.Controls
