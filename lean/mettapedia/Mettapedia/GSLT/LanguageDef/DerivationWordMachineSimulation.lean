import Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv
import Mettapedia.OSLF.MeTTaIL.RelationQueryOrderedPrefix
import Mettapedia.OSLF.MeTTaIL.ContextualPremisePlan

/-!
# Operational simulation lemmas for the derivation-word machine

These lemmas connect the generic relation host to the actual contextual
rewrite relation of the authored `DerivationWordMachine` presentation.  The
constructive branch lemmas identify the exact authored transition and exact
relation rows.  Exact no-invention results are stated separately so that a
positive simulation cannot be mistaken for uniqueness.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission
open Mettapedia.GSLT.LanguageDef.DerivationCheckMachine
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineLanguageDef
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv

variable {Formula Rule Evidence Provenance Obligation ServiceState : Type}
variable [DecidableEq Formula] [DecidableEq Rule] [DecidableEq Evidence]
  [DecidableEq Provenance] [DecidableEq Obligation]
  [DecidableEq ServiceState]

omit [DecidableEq Rule] [DecidableEq Evidence] [DecidableEq Provenance] in
/-- A decoded head record and suffix, together with the current fields' codec
results, give the exact running term. This preserves the instruction order
and does not assign a new root, index, or service state. -/
theorem record_source_encodes_running
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (rootState : Option (RootClaim Formula Obligation)) (rootValue : Pattern)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remaining : DerivationCheckMachineBinary.WordProgram)
    (instruction : Instruction Formula Rule Evidence Provenance Obligation)
    (instructions : List (Instruction Formula Rule Evidence Provenance Obligation))
    (nodes : List (Node Formula)) (nextId : Nat) (service : ServiceState)
    (serviceValue nodesValue : Pattern)
    (headRead : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some instruction)
    (tailRead : DerivationCheckMachineBinary.decodeProgramUsing?
      host.codecs.decoders remaining = some instructions)
    (rootRead : rootPattern? host rootState = some rootValue)
    (serviceRead : encodeServiceState? host service = some serviceValue)
    (nodesRead : nodesPattern? host nodes = some nodesValue) :
    EncodesConfig host (record :: remaining)
      (.running {
        instructions := instruction :: instructions
        nodes := nodes
        nextId := nextId
        root? := rootState
        serviceState := service })
      (run (recordsCons (wordsPattern record) (recordsPattern remaining)) nodesValue
        (indexPattern nextId) rootValue serviceValue) := by
  constructor
  · simp [DerivationCheckMachineBinary.decodeProgramUsing?, headRead, tailRead]
  · simp [runningPattern?, nodesRead, serviceRead, rootRead, recordsPattern, recordsCons,
      DerivationWordMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

omit [DecidableEq Rule] [DecidableEq Evidence] [DecidableEq Provenance] in
/-- The first encoded record determines the first semantic instruction.
The current state cannot claim a different instruction for the same record. -/
theorem running_encoding_head_instruction
    {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {record : DerivationCheckMachineBinary.WordRecord}
    {remaining : DerivationCheckMachineBinary.WordProgram}
    {state : State Formula Rule Evidence Provenance Obligation ServiceState} {target : Pattern}
    {instruction : Instruction Formula Rule Evidence Provenance Obligation}
    {instructions : List (Instruction Formula Rule Evidence Provenance Obligation)}
    (encoded : EncodesRunning host (record :: remaining) state target)
    (atHead : state.instructions = instruction :: instructions) :
    DerivationCheckMachineBinary.decodeInstructionUsing? host.codecs.decoders record =
      some instruction := by
  have read := encoded.instructions_decode
  rw [atHead] at read
  cases headRead : DerivationCheckMachineBinary.decodeInstructionUsing? host.codecs.decoders record with
  | none => simp [DerivationCheckMachineBinary.decodeProgramUsing?, headRead] at read
  | some head =>
      cases tailRead : DerivationCheckMachineBinary.decodeProgramUsing? host.codecs.decoders remaining with
      | none => simp [DerivationCheckMachineBinary.decodeProgramUsing?, headRead, tailRead] at read
      | some tail =>
          have fields : head = instruction ∧ tail = instructions := by
            simpa [DerivationCheckMachineBinary.decodeProgramUsing?, headRead, tailRead] using read
          rw [fields.1]

omit [DecidableEq Rule] [DecidableEq Evidence] [DecidableEq Provenance] in
private theorem encoded_finish_cannot_read_as_drop
    {host : Host Formula Rule Evidence Provenance Obligation ServiceState}
    {record : DerivationCheckMachineBinary.WordRecord}
    {remaining : DerivationCheckMachineBinary.WordProgram}
    {state : State Formula Rule Evidence Provenance Obligation ServiceState} {target : Pattern}
    {instructions : List (Instruction Formula Rule Evidence Provenance Obligation)} {id : Nat}
    (encoded : EncodesRunning host (record :: remaining) state target)
    (finished : state.instructions = .finish :: instructions)
    (dropped : DerivationCheckMachineBinary.decodeInstructionUsing? host.codecs.decoders record =
      some (.drop id)) : False := by
  have exactInstruction := running_encoding_head_instruction encoded finished
  have wrongConstructor := Option.some.inj (exactInstruction.symm.trans dropped)
  cases wrongConstructor

omit [DecidableEq ServiceState] in
theorem decode_input_words_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (id : Nat) (formula : Formula) (provenance : Provenance) (relevance : RelevanceWitness)
    (formulaValue provenanceValue : Pattern)
    (formulaRead : encodeFormula? host formula = some formulaValue)
    (provenanceRead : encodeProvenance? host provenance = some provenanceValue)
    (read : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some (.input id formula provenance relevance)) :
    decodeDecision host (wordsPattern record) = decoded (DerivationCheckMachineLanguageDef.a "dcm:input" [indexPattern id, formulaValue, provenanceValue, relevancePattern relevance]) := by
  apply decodeDecision_wordsPattern_exact host record (.input id formula provenance relevance) _ read
  simp [instructionPattern?, formulaRead, provenanceRead, DerivationCheckMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

omit [DecidableEq ServiceState] in
theorem decode_infer_words_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (id : Nat) (rule : Rule) (parents : List Nat) (evidence : Evidence)
    (conclusion : Formula) (relevance : RelevanceWitness)
    (ruleValue evidenceValue conclusionValue : Pattern)
    (ruleRead : encodeRule? host rule = some ruleValue)
    (evidenceRead : encodeEvidence? host evidence = some evidenceValue)
    (conclusionRead : encodeFormula? host conclusion = some conclusionValue)
    (read : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some (.infer id rule parents evidence conclusion relevance)) :
    decodeDecision host (wordsPattern record) = decoded (DerivationCheckMachineLanguageDef.a "dcm:infer" [indexPattern id, ruleValue, parentIdsPattern parents, evidenceValue,
        conclusionValue, relevancePattern relevance]) := by
  apply decodeDecision_wordsPattern_exact host record (.infer id rule parents evidence conclusion relevance) _ read
  simp [instructionPattern?, ruleRead, evidenceRead, conclusionRead, DerivationCheckMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

omit [DecidableEq ServiceState] in
theorem decode_drop_words_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (id : Nat)
    (read : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some (.drop id)) :
    decodeDecision host (wordsPattern record) = decoded (DerivationCheckMachineLanguageDef.a "dcm:drop" [indexPattern id]) := by
  apply decodeDecision_wordsPattern_exact host record (.drop id) _ read
  simp [instructionPattern?, DerivationCheckMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

omit [DecidableEq ServiceState] in
theorem decode_root_words_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (id : Nat) (obligation : Obligation)
    (obligationValue : Pattern)
    (obligationRead : encodeObligation? host obligation = some obligationValue)
    (read : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some (.root id obligation)) :
    decodeDecision host (wordsPattern record) = decoded (DerivationCheckMachineLanguageDef.a "dcm:root" [indexPattern id, obligationValue]) := by
  apply decodeDecision_wordsPattern_exact host record (.root id obligation) _ read
  simp [instructionPattern?, obligationRead, DerivationCheckMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

omit [DecidableEq ServiceState] in
theorem decode_finish_words_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (read : DerivationCheckMachineBinary.decodeInstructionUsing?
      host.codecs.decoders record = some (.finish)) :
    decodeDecision host (wordsPattern record) = decoded (DerivationCheckMachineLanguageDef.a "dcm:finish") := by
  apply decodeDecision_wordsPattern_exact host record (.finish) _ read
  simp [instructionPattern?, DerivationCheckMachineLanguageDef.a, DerivationWordMachineRelationEnv.a]

def inputStartBindings
    (record rest nodes nextId root serviceState : Pattern) : Bindings :=
  [("nodes", nodes), ("root", root), ("serviceState", serviceState),
   ("nextId", nextId), ("rest", rest), ("record", record)]

def inputDecodedBindings
    (record rest nodes nextId root serviceState id formula provenance
      relevance : Pattern) : Bindings :=
  [("formula", formula), ("relevance", relevance),
   ("provenance", provenance), ("id", id)] ++
    inputStartBindings record rest nodes nextId root serviceState

def inputDecodeMatchExtension
    (id formula provenance relevance : Pattern) : Bindings :=
  [("formula", formula), ("relevance", relevance),
   ("provenance", provenance), ("id", id)]

def inputDecodeQueryExtension
    (id formula provenance relevance : Pattern) : Bindings :=
  [("id", id), ("provenance", provenance),
   ("relevance", relevance), ("formula", formula)]

def inputDecodeArgumentBindings
    (record rest nodes nextId root serviceState id formula provenance
      relevance : Pattern) : Bindings :=
  inputDecodeQueryExtension id formula provenance relevance ++
    inputStartBindings record rest nodes nextId root serviceState

def inputIndexedBindings
    (record rest nodes nextId root serviceState id formula provenance
      relevance advanced : Pattern) : Bindings :=
  ("advanced", advanced) ::
    inputDecodedBindings record rest nodes nextId root serviceState id formula
      provenance relevance

def inputAcceptedBindings
    (record rest nodes nextId root serviceState id formula provenance
      relevance advanced nextServiceState : Pattern) : Bindings :=
  ("nextServiceState", nextServiceState) ::
    inputIndexedBindings record rest nodes nextId root serviceState id formula
      provenance relevance advanced

theorem applyBindings_fvar_of_lookup
    (bindings : Bindings) (name : String) (value : Pattern)
    (found : bindings.lookup name = some value) :
    applyBindings bindings (.fvar name) = value :=
  applyBindings_boundVariable_eq found

theorem matchDecodedInput_exact
    (id formula provenance relevance : Pattern) :
    matchPattern
      (decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
        [v "id", v "formula", v "provenance", v "relevance"]))
      (decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
        [id, formula, provenance, relevance])) =
      [inputDecodeMatchExtension id formula provenance relevance] := by
  simp [decoded, DerivationWordMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.a, v, matchPattern, matchArgs,
    mergeBindings, inputDecodeMatchExtension]

/-- A matching identifier publishes the next index in the authored decision language. -/
theorem indexDecision_self (id : Nat) :
    indexDecision id id =
      DerivationCheckMachineLanguageDef.a "dcm:decision-index" [indexPattern (id + 1)] :=
  ite_eq_left rfl

theorem indexDecision_of_ne {expected actual : Nat} (different : expected ≠ actual) :
    indexDecision expected actual =
      DerivationCheckMachineLanguageDef.decisionFault (faultPattern (.badNodeId expected actual)) :=
  ite_eq_right different

theorem relevanceDecision_of_wellFormed {id : Nat} {relevance : RelevanceWitness}
    (valid : relevance.wellFormedFor id = true) :
    relevanceDecision id relevance = DerivationCheckMachineLanguageDef.a "dcm:decision-accept" :=
  ite_eq_left valid

theorem relevanceDecision_of_malformed {id : Nat} {relevance : RelevanceWitness}
    (invalid : relevance.wellFormedFor id = false) :
    relevanceDecision id relevance =
      DerivationCheckMachineLanguageDef.decisionFault (faultPattern (.malformedRelevance id)) :=
  ite_eq_right fun accepted => Bool.noConfusion (invalid.symm.trans accepted)

theorem matchDecisionIndex_exact (advanced : Pattern) :
    matchPattern
      (DerivationCheckMachineLanguageDef.a "dcm:decision-index"
        [v "advanced"])
      (DerivationCheckMachineLanguageDef.a "dcm:decision-index"
        [advanced]) = [[("advanced", advanced)]] := by
  simp [DerivationCheckMachineLanguageDef.a, v, matchPattern, matchArgs,
    mergeBindings]

theorem matchDecisionAccept_exact :
    matchPattern
      (DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
      (DerivationCheckMachineLanguageDef.a "dcm:decision-accept") = [[]] := by
  simp [DerivationCheckMachineLanguageDef.a, matchPattern, matchArgs]

theorem liftedInputAccept_premises :
    (liftRewrite
      DerivationCheckMachineLanguageDef.inputAcceptTransition).premises =
    [query "DWMDecodeRecord" [v "record", decoded
      (DerivationCheckMachineLanguageDef.a "dcm:input"
        [v "id", v "formula", v "provenance", v "relevance"])],
     query "DCMIndexAdvance" [v "nextId", v "id",
       DerivationCheckMachineLanguageDef.a "dcm:decision-index"
         [v "advanced"]],
     query "DCMRelevanceShapeDecision" [v "id", v "relevance",
       DerivationCheckMachineLanguageDef.a "dcm:decision-accept"],
     query "DCMInputDecision" [v "id", v "serviceState", v "provenance",
       v "formula", DerivationCheckMachineLanguageDef.decisionState
         (v "nextServiceState")]] := by
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputAcceptTransition,
    sourceInstruction?, liftPremise, liftPattern,
    DerivationWordMachineLanguageDef.query,
    DerivationWordMachineLanguageDef.v,
    DerivationWordMachineLanguageDef.decoded,
    DerivationWordMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons,
    DerivationCheckMachineLanguageDef.decisionState,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v,
    DerivationCheckMachineLanguageDef.query]

theorem liftedInputAccept_left :
    (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition).left =
      run (recordsCons (v "record") (v "rest")) (v "nodes")
        (v "nextId") (v "root") (v "serviceState") := by
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputAcceptTransition,
    sourceInstruction?, liftLeft, liftPattern,
    DerivationWordMachineLanguageDef.run,
    DerivationWordMachineLanguageDef.recordsCons,
    DerivationWordMachineLanguageDef.v,
    DerivationWordMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v]

theorem liftedInputAccept_right :
    (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition).right =
      run (v "rest")
        (DerivationCheckMachineLanguageDef.nodesCons
          (DerivationCheckMachineLanguageDef.node (v "id") (v "formula")
            (v "relevance")
            (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
          (v "nodes"))
        (v "advanced") (v "root") (v "nextServiceState") := by
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputAcceptTransition,
    sourceInstruction?, liftPattern,
    DerivationWordMachineLanguageDef.run,
    DerivationWordMachineLanguageDef.v,
    DerivationWordMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.nodesCons,
    DerivationCheckMachineLanguageDef.node,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v]

private theorem liftedInputAccept_depthAligned :
    ruleDepthAligned
      (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition) = true := by
  simp [ruleDepthAligned, liftedInputAccept_left, liftedInputAccept_right,
    run, recordsCons, v, DerivationWordMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.nodesCons,
    DerivationCheckMachineLanguageDef.node,
    DerivationCheckMachineLanguageDef.a, depthAligned, depthAlignedList,
    captureDepth, captureDepthList]

theorem matchDecisionState_exact (nextServiceState : Pattern) :
    matchPattern
      (DerivationCheckMachineLanguageDef.decisionState
        (v "nextServiceState"))
      (DerivationCheckMachineLanguageDef.decisionState
        nextServiceState) = [[("nextServiceState", nextServiceState)]] := by
  simp [DerivationCheckMachineLanguageDef.decisionState,
    DerivationCheckMachineLanguageDef.a, v, matchPattern, matchArgs,
    mergeBindings]

theorem generic_record_left_match_exact
    (rule : RewriteRule)
    (record rest nodes nextId root serviceState : Pattern)
    (leftExact : rule.left =
      run (recordsCons (v "record") (v "rest")) (v "nodes")
        (v "nextId") (v "root") (v "serviceState")) :
    Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
        language rule
        (run (recordsCons record rest) nodes nextId root serviceState) =
      [inputStartBindings record rest nodes nextId root serviceState] := by
  rw [show
    Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
        language rule
        (run (recordsCons record rest) nodes nextId root serviceState) =
      matchPattern rule.left
        (run (recordsCons record rest) nodes nextId root serviceState) by rfl]
  rw [leftExact]
  simp [inputStartBindings, run, recordsCons,
    DerivationWordMachineLanguageDef.a, v, matchPattern, matchArgs,
    mergeBindings]

#print axioms generic_record_left_match_exact

def sourceRecordLeft (instruction : Pattern) : Pattern :=
  DerivationCheckMachineLanguageDef.run
    (DerivationCheckMachineLanguageDef.instructionsCons instruction (v "rest"))
    (v "nodes") (v "nextId") (v "root") (v "serviceState")

def liftRecordPremises (instruction : Pattern) (earlier : List Premise) : List Premise :=
  query "DWMDecodeRecord" [v "record", decoded instruction] :: earlier.map liftPremise

/-- Every generic source record introduces this decoder and lifts its premises in order. -/
theorem lift_record_shape {row : RewriteRule} {instruction : Pattern}
    (unannotated : row.bindings = none) (left : row.left = sourceRecordLeft instruction) :
    (liftRewrite row unannotated).left =
        run (recordsCons (v "record") (v "rest")) (v "nodes") (v "nextId") (v "root") (v "serviceState") ∧
      (liftRewrite row unannotated).premises = liftRecordPremises instruction row.premises := by
  simp [liftRewrite, left, sourceRecordLeft, liftRecordPremises, sourceInstruction?, liftLeft,
    liftPattern, DerivationCheckMachineLanguageDef.run, DerivationCheckMachineLanguageDef.instructionsCons,
    DerivationCheckMachineLanguageDef.a, v]

/-- Check source rows before lifting. The separate lifting law certifies the target prefix. -/
def checkRecordPrefix (instruction : Pattern) (earlier : List Premise) (source : RewriteRule) : Bool :=
  source.bindings.isNone && decide
    (source.left = sourceRecordLeft instruction ∧ source.premises.take earlier.length = earlier)

theorem recordPrefix_of_mem {rows : List RewriteRule} {source : RewriteRule} {instruction : Pattern}
    {earlier stages : List Premise}
    (member : source ∈ rows) (checked : rows.all (checkRecordPrefix instruction earlier) = true)
    (unannotated : source.bindings = none) (transported : liftRecordPremises instruction earlier = stages) :
    (liftRewrite source unannotated).left =
        run (recordsCons (v "record") (v "rest")) (v "nodes") (v "nextId") (v "root") (v "serviceState") ∧
      (liftRewrite source unannotated).premises.take stages.length = stages := by
  have confirmed : source.left = sourceRecordLeft instruction ∧
      source.premises.take earlier.length = earlier := by
    simpa [checkRecordPrefix, unannotated] using (List.all_eq_true.mp checked source member)
  obtain ⟨left, prefixExact⟩ := confirmed
  have shaped := lift_record_shape unannotated left
  refine ⟨shaped.1, ?_⟩
  rw [← transported, shaped.2]
  simp only [liftRecordPremises, List.length_cons, List.length_map, List.take_succ_cons,
    ← List.map_take, prefixExact]

/-- An authored row cannot fire at a matching record when its certified prefix rejects. -/
theorem apply_lifted_record_of_rejected_prefix
    {base : BasePremiseEvaluator} {recur : Pattern → List Pattern}
    {rows : List RewriteRule} {source : RewriteRule} {instruction : Pattern} {earlier stages : List Premise}
    {record rest nodes nextId root serviceState : Pattern}
    (member : source ∈ rows) (checked : rows.all (checkRecordPrefix instruction earlier) = true)
    (unannotated : source.bindings = none) (transported : liftRecordPremises instruction earlier = stages)
    (plan : PremisePlan base language recur (inputStartBindings record rest nodes nextId root serviceState)
      stages none) :
    applyRuleUsing base language recur (liftRewrite source unannotated)
      (run (recordsCons record rest) nodes nextId root serviceState) = [] :=
  let facts := recordPrefix_of_mem member checked unannotated transported
  applyRuleUsing_eq_nil_of_rejected_prefix
    (generic_record_left_match_exact _ _ _ _ _ _ _ facts.1) facts.2 plan

private theorem singleFieldReply_step_eq
    {env : RelationEnv} {lang : LanguageDef} {seed : Bindings} {relation : String}
    {names : List String} {values : List Pattern} {constructor outputName : String}
    {output : Pattern}
    (aligned : List.Forall₂ (fun name value => seed.lookup name = some value) names values)
    (fresh : seed.lookup outputName = none)
    (rows :
      let request := values ++ [applyBindings seed (.apply constructor [.fvar outputName])]
      builtinRelationTuples lang relation request ++ env.tuples relation request =
        [values ++ [.apply constructor [output]]]) :
    premiseStepWithEnv env lang seed
      (.relationQuery relation (names.map Pattern.fvar ++ [.apply constructor [.fvar outputName]])) =
      [(outputName, output) :: seed] := by
  have noPair : seed.find? (fun entry => entry.1 == outputName) = none := by
    simpa [Bindings.lookup] using fresh
  have exactMatch :
      matchRelationArgs seed [.apply constructor [.fvar outputName]]
        [.apply constructor [output]] = [[(outputName, output)]] := by
    simp [matchRelationArgs, matchRelationArgument, matchPattern, matchArgs, mergeBindings, noPair]
  have stable :
      (matchRelationArgs seed [.apply constructor [.fvar outputName]]
        [.apply constructor [output]]).filterMap (mergeBindings []) =
      matchRelationArgs seed [.apply constructor [.fvar outputName]] [.apply constructor [output]] := by
    simp [exactMatch, mergeBindings]
  rw [premiseStepWithEnv_relationQuery_bound_reply_eq aligned rows stable, exactMatch]
  simp [mergeBindings, noPair]

/-- With the two indices already bound, a declared field reply adds exactly one fresh binding. -/
theorem indexAdvance_premise_field_eq
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (seed : Bindings) {nextId id output : Pattern} {expected actual : Nat}
    {tag binding : String}
    (nextBound : seed.lookup "nextId" = some nextId)
    (idBound : seed.lookup "id" = some id)
    (fresh : seed.lookup binding = none)
    (nextDecoded : decodeIndex? nextId = some expected)
    (idDecoded : decodeIndex? id = some actual)
    (reply : indexDecision expected actual = .apply tag [output]) :
    premiseStepWithEnv (relationEnv host) language seed
      (query "DCMIndexAdvance" [v "nextId", v "id", .apply tag [.fvar binding]]) =
      [(binding, output) :: seed] := by
  refine singleFieldReply_step_eq (names := ["nextId", "id"]) (values := [nextId, id])
    (.cons nextBound (.cons idBound .nil)) fresh ?_
  simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
  rw [indexAdvance_tuple_for_request host _ _ _ expected actual nextDecoded idDecoded, reply]
  rfl

private theorem unmatchedReply_step_eq_nil
    {env : RelationEnv} {lang : LanguageDef} {seed : Bindings} {relation : String}
    {names : List String} {values : List Pattern} {schema reply : Pattern}
    (aligned : List.Forall₂ (fun name value => seed.lookup name = some value) names values)
    (rows :
      let request := values ++ [applyBindings seed schema]
      builtinRelationTuples lang relation request ++ env.tuples relation request =
        [values ++ [reply]])
    (mismatch : matchRelationArgument seed schema reply = []) :
    premiseStepWithEnv env lang seed (.relationQuery relation (names.map Pattern.fvar ++ [schema])) = [] := by
  have rejected : matchRelationArgs seed [schema] [reply] = [] := by
    simp [matchRelationArgs, mismatch]
  rw [premiseStepWithEnv_relationQuery_bound_reply_eq aligned rows (by simp [rejected]), rejected]
  rfl

private theorem binaryDecision_premise_empty (env : RelationEnv) (lang : LanguageDef)
    (relation : String) (seed : Bindings) (first second : String)
    (valueFirst valueSecond schema reply : Pattern)
    (firstBound : seed.lookup first = some valueFirst)
    (secondBound : seed.lookup second = some valueSecond)
    (rows :
      let request := [valueFirst, valueSecond, applyBindings seed schema]
      builtinRelationTuples lang relation request ++ env.tuples relation request =
        [[valueFirst, valueSecond, reply]])
    (mismatch : matchRelationArgument seed schema reply = []) :
    premiseStepWithEnv env lang seed (.relationQuery relation [.fvar first, .fvar second, schema]) = [] :=
  unmatchedReply_step_eq_nil (names := [first, second])
    (.cons firstBound (.cons secondBound .nil)) rows mismatch

theorem indexAdvance_premise_empty_of_fault
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (seed : Bindings) (nextId id schema fault : Pattern) (expected actual : Nat)
    (nextBound : seed.lookup "nextId" = some nextId)
    (idBound : seed.lookup "id" = some id)
    (nextDecoded : decodeIndex? nextId = some expected)
    (idDecoded : decodeIndex? id = some actual)
    (faulted : indexDecision expected actual = DerivationCheckMachineLanguageDef.decisionFault fault) :
    premiseStepWithEnv (relationEnv host) language seed
      (query "DCMIndexAdvance" [v "nextId", v "id",
        DerivationCheckMachineLanguageDef.a "dcm:decision-index" [schema]]) = [] := by
  refine binaryDecision_premise_empty _ _ _ _ _ _ _ _ _
    (DerivationCheckMachineLanguageDef.decisionFault fault) nextBound idBound ?_ ?_
  · change relationTuples host "DCMIndexAdvance"
      [nextId, id, applyBindings seed
        (DerivationCheckMachineLanguageDef.a "dcm:decision-index" [schema])] = _
    rw [indexAdvance_tuple_for_request host nextId id _ expected actual nextDecoded idDecoded,
      faulted]
  · simp [DerivationCheckMachineLanguageDef.decisionFault, matchRelationArgument,
      DerivationCheckMachineLanguageDef.a, matchPattern]

theorem relevanceAccept_premise_empty_of_fault
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (seed : Bindings) (id relevancePatternValue fault : Pattern) (actual : Nat)
    (relevance : RelevanceWitness)
    (idBound : seed.lookup "id" = some id)
    (relevanceBound : seed.lookup "relevance" = some relevancePatternValue)
    (idDecoded : decodeIndex? id = some actual)
    (relevanceDecoded : decodeRelevance? relevancePatternValue = some relevance)
    (faulted : relevanceDecision actual relevance = DerivationCheckMachineLanguageDef.decisionFault fault) :
    premiseStepWithEnv (relationEnv host) language seed
      (query "DCMRelevanceShapeDecision" [v "id", v "relevance",
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept"]) = [] := by
  refine binaryDecision_premise_empty _ _ _ _ _ _ _ _ _
    (DerivationCheckMachineLanguageDef.decisionFault fault) idBound relevanceBound ?_ ?_
  · change relationTuples host "DCMRelevanceShapeDecision"
      [id, relevancePatternValue, applyBindings seed
        (DerivationCheckMachineLanguageDef.a "dcm:decision-accept")] = _
    rw [relevanceShape_tuple_for_request host id relevancePatternValue _ actual relevance
      idDecoded relevanceDecoded, faulted]
  · simp [DerivationCheckMachineLanguageDef.decisionFault, matchRelationArgument,
      DerivationCheckMachineLanguageDef.a, matchPattern]

private def inputSourceInstruction : Pattern :=
  DerivationCheckMachineLanguageDef.a "dcm:input"
    [v "id", v "formula", v "provenance", v "relevance"]

private def inputDecodeQuery : Premise :=
  query "DWMDecodeRecord" [v "record", decoded
    (DerivationCheckMachineLanguageDef.a "dcm:input"
      [v "id", v "formula", v "provenance", v "relevance"])]

private def advanceIndexQuery : Premise :=
  query "DCMIndexAdvance" [v "nextId", v "id",
    DerivationCheckMachineLanguageDef.a "dcm:decision-index" [v "advanced"]]

private def acceptRelevanceQuery : Premise :=
  query "DCMRelevanceShapeDecision" [v "id", v "relevance",
    DerivationCheckMachineLanguageDef.a "dcm:decision-accept"]

private theorem input_decode_premise_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextId root serviceState id formula provenance relevance : Pattern)
    (recordDecoded : decodeDecision host record =
      decoded (DerivationCheckMachineLanguageDef.a "dcm:input" [id, formula, provenance, relevance])) :
    premiseStepWithEnv (relationEnv host) language
      (inputStartBindings record rest nodes nextId root serviceState) inputDecodeQuery =
      [inputDecodedBindings record rest nodes nextId root serviceState id formula provenance relevance] := by
  simp [inputDecodeQuery, premiseStepWithEnv, relationQueryStep, builtinRelationTuples,
    relationEnv, relationTuples, recordDecoded, inputStartBindings, inputDecodedBindings,
    query, v, decoded, DerivationWordMachineLanguageDef.a, DerivationCheckMachineLanguageDef.a,
    matchRelationArgs, matchRelationArgument, matchPattern, matchArgs, mergeBindings,
    applyBindings, Bindings.lookup]

private theorem input_index_premise_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextId root serviceState id formula provenance relevance advanced : Pattern)
    (expected actual : Nat)
    (nextIdDecoded : decodeIndex? nextId = some expected)
    (idDecoded : decodeIndex? id = some actual)
    (indexAccepted : indexDecision expected actual =
      DerivationCheckMachineLanguageDef.a "dcm:decision-index" [advanced]) :
    premiseStepWithEnv (relationEnv host) language
      (inputDecodedBindings record rest nodes nextId root serviceState id formula provenance relevance)
      advanceIndexQuery =
      [inputIndexedBindings record rest nodes nextId root serviceState id formula provenance relevance advanced] := by
  exact indexAdvance_premise_field_eq host _ (tag := "dcm:decision-index") (binding := "advanced")
    rfl rfl rfl nextIdDecoded idDecoded indexAccepted

theorem apply_lifted_record_fault_eq
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    {rule : RewriteRule} {record rest nodes nextId root state fault : Pattern} {final : Bindings}
    (left : rule.left =
      run (recordsCons (v "record") (v "rest")) (v "nodes") (v "nextId") (v "root") (v "serviceState"))
    (right : rule.right =
      halted (DerivationCheckMachineLanguageDef.outcomeFault (v "fault")) (v "nodes"))
    (aligned : ruleDepthAligned rule = true)
    (plan : PremisePlan (engineBasePremises (relationEnv host)) language (fun _ => [])
      (inputStartBindings record rest nodes nextId root state) rule.premises (some final))
    (nodesFound : final.lookup "nodes" = some nodes)
    (faultFound : final.lookup "fault" = some fault) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language (fun _ => []) rule
      (run (recordsCons record rest) nodes nextId root state) =
      [halted (DerivationCheckMachineLanguageDef.outcomeFault fault) nodes] := by
  rw [applyRuleUsing_eq_of_plan (generic_record_left_match_exact _ _ _ _ _ _ _ left) plan]
  change [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule language rule final] = _
  rw [Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
    language rule final aligned, right]
  simp only [halted, DerivationCheckMachineLanguageDef.outcomeFault,
    DerivationWordMachineLanguageDef.a, DerivationCheckMachineLanguageDef.a, v,
    applyBindings_fvar_of_lookup final "nodes" nodes nodesFound,
    applyBindings_fvar_of_lookup final "fault" fault faultFound,
    applyBindings, List.map_cons, List.map_nil]

private theorem inputRelevanceAccept_step_eq
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (seed : Bindings) (idPattern relevancePatternValue : Pattern) (actualId : Nat)
    (relevance : RelevanceWitness)
    (idBound : seed.lookup "id" = some idPattern)
    (relevanceBound : seed.lookup "relevance" = some relevancePatternValue)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded : decodeRelevance? relevancePatternValue = some relevance)
    (accepted : relevanceDecision actualId relevance = DerivationCheckMachineLanguageDef.a "dcm:decision-accept") :
    premiseStepWithEnv (relationEnv host) language seed
      (query "DCMRelevanceShapeDecision" [v "id", v "relevance",
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept"]) = [seed] := by
  let answer := DerivationCheckMachineLanguageDef.a "dcm:decision-accept"
  have fibre : matchRelationArgs seed [answer] [answer] = [[]] := by
    simp [answer, DerivationCheckMachineLanguageDef.a, matchRelationArgs, matchRelationArgument,
      matchPattern, matchArgs, mergeBindings]
  have rows :
      relationTuples host "DCMRelevanceShapeDecision"
        [idPattern, relevancePatternValue, applyBindings seed answer] =
      [[idPattern, relevancePatternValue, answer]] := by
    rw [relevanceShape_tuple_for_request host _ _ _ actualId relevance idDecoded relevanceDecoded, accepted]
  have result := premiseStepWithEnv_relationQuery_bound_reply_eq
    (names := ["id", "relevance"]) (.cons idBound (.cons relevanceBound .nil))
    (env := relationEnv host) (lang := language) (relation := "DCMRelevanceShapeDecision")
    (argument := answer) (reply := answer) rows (by simp [fibre, mergeBindings])
  simpa [fibre, mergeBindings, answer, query, v] using result

theorem input_accept_applyRule_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      nextServiceStatePattern : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState)
    (provenance : Provenance) (formula : Formula)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputAccepted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionState
          nextServiceStatePattern) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) =
      [run rest
        (DerivationCheckMachineLanguageDef.nodesCons
          (DerivationCheckMachineLanguageDef.node idPattern formulaPattern
            relevancePatternValue
            (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
          nodes)
        advancedPattern root nextServiceStatePattern] := by
  let afterIndex := inputIndexedBindings record rest nodes nextIdPattern root
    serviceStatePattern idPattern formulaPattern provenancePattern
    relevancePatternValue advancedPattern
  let final := inputAcceptedBindings record rest nodes nextIdPattern root
    serviceStatePattern idPattern formulaPattern provenancePattern
    relevancePatternValue advancedPattern nextServiceStatePattern
  have decodeExact := input_decode_premise_exact host record rest nodes nextIdPattern root
    serviceStatePattern idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded
  have indexExact := input_index_premise_exact host record rest nodes nextIdPattern root
    serviceStatePattern idPattern formulaPattern provenancePattern relevancePatternValue
    advancedPattern expectedId actualId nextIdDecoded idDecoded indexAccepted
  have relevanceExact :
      premiseStepWithEnv (relationEnv host) language afterIndex
        (query "DCMRelevanceShapeDecision" [v "id", v "relevance",
          DerivationCheckMachineLanguageDef.a "dcm:decision-accept"]) =
        [afterIndex] :=
    inputRelevanceAccept_step_eq host afterIndex idPattern relevancePatternValue actualId relevance
      rfl
      rfl
      idDecoded relevanceDecoded relevanceAccepted
  have inputExact :
      premiseStepWithEnv (relationEnv host) language afterIndex
        (query "DCMInputDecision" [v "id", v "serviceState",
          v "provenance", v "formula",
          DerivationCheckMachineLanguageDef.decisionState
            (v "nextServiceState")]) = [final] := by
    refine singleFieldReply_step_eq (names := ["id", "serviceState", "provenance", "formula"])
      (values := [idPattern, serviceStatePattern, provenancePattern, formulaPattern])
      (constructor := "dcm:decision-state") (outputName := "nextServiceState")
      (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))) rfl ?_
    simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
    rw [inputDecision_tuple_for_request host actualId _ _ _ _ _ serviceState provenance formula
      idDecoded serviceStateDecoded provenanceDecoded formulaDecoded, inputAccepted]
    rfl
  refine (applyRuleUsing_eq_of_plan (result := some final)
    (generic_record_left_match_exact _ _ _ _ _ _ _ liftedInputAccept_left) ?_).trans ?_
  · rw [liftedInputAccept_premises]
    exact .advance decodeExact (.advance indexExact
      (.advance relevanceExact (.advance inputExact (.done final))))
  · have output :
        Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule
          language (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
          final =
        run rest
          (DerivationCheckMachineLanguageDef.nodesCons
            (DerivationCheckMachineLanguageDef.node idPattern formulaPattern
              relevancePatternValue
              (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
            nodes)
          advancedPattern root nextServiceStatePattern := by
      rw [show
        Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule
          language
          (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
          final =
        applyBindings final
          (liftRewrite
            DerivationCheckMachineLanguageDef.inputAcceptTransition).right
        by
          apply Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_applyBindings
          exact liftedInputAccept_depthAligned]
      rw [liftedInputAccept_right]
      simp [final, inputAcceptedBindings, inputIndexedBindings,
        inputDecodedBindings, inputStartBindings, run,
        DerivationCheckMachineLanguageDef.nodesCons,
        DerivationCheckMachineLanguageDef.node,
        DerivationCheckMachineLanguageDef.a,
        DerivationWordMachineLanguageDef.a, v, applyBindings]
    exact congrArg (fun term => [term]) output

#print axioms input_accept_applyRule_exact

theorem input_accept_step_mem
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      nextServiceStatePattern : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState)
    (provenance : Provenance) (formula : Formula)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputAccepted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionState
          nextServiceStatePattern) :
    run rest
        (DerivationCheckMachineLanguageDef.nodesCons
          (DerivationCheckMachineLanguageDef.node idPattern formulaPattern
            relevancePatternValue
            (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
          nodes)
        advancedPattern root nextServiceStatePattern ∈
      rewriteAt (engineBasePremises (relationEnv host)) language 1
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) := by
  let sourceRule := DerivationCheckMachineLanguageDef.inputAcceptTransition
  let base := engineBasePremises (relationEnv host)
  change _ ∈ language.rewrites.flatMap (fun rule =>
    applyRuleUsing base language (fun _ => []) rule _)
  refine List.mem_flatMap.mpr ⟨liftRewrite sourceRule (by rfl), ?_, ?_⟩
  · change liftRewrite sourceRule (by rfl) ∈ transitions
    exact List.mem_cons_of_mem _ (every_source_transition_is_lifted sourceRule
      (by simp [sourceRule, DerivationCheckMachineLanguageDef.transitions]))
  · rw [input_accept_applyRule_exact host record rest nodes nextIdPattern root
      serviceStatePattern idPattern formulaPattern provenancePattern
      relevancePatternValue advancedPattern nextServiceStatePattern expectedId
      actualId relevance serviceState provenance formula recordDecoded
      nextIdDecoded idDecoded relevanceDecoded serviceStateDecoded
      provenanceDecoded formulaDecoded indexAccepted relevanceAccepted inputAccepted]
    exact List.mem_singleton_self _

#print axioms input_accept_step_mem

/-- A decoder row cannot satisfy a differently shaped decode decision.  The
statement is independent of any particular instruction tag and is the
no-invention boundary used to exclude unrelated lifted transitions. -/
theorem decode_query_empty_of_mismatch
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (bindings : Bindings) (record expectedInstruction actualInstruction : Pattern)
    (recordFound : bindings.lookup "record" = some record)
    (recordDecoded :
      decodeDecision host record = decoded actualInstruction)
    (mismatch :
      matchPattern (decoded expectedInstruction) (decoded actualInstruction) = []) :
    premiseStepWithEnv (relationEnv host) language bindings
      (query "DWMDecodeRecord" [v "record", decoded expectedInstruction]) =
        [] := by
  have recordApplied : applyBindings bindings (v "record") = record := by
    simpa only [v] using
      applyBindings_fvar_of_lookup bindings "record" record recordFound
  have rowsExact :
      builtinRelationTuples language "DWMDecodeRecord"
          [record, applyBindings bindings (decoded expectedInstruction)] ++
        relationTuples host "DWMDecodeRecord"
          [record, applyBindings bindings (decoded expectedInstruction)] =
        [[record, decoded actualInstruction]] := by
    simp [builtinRelationTuples, relationTuples, recordDecoded]
  have argumentsMismatch :
      matchRelationArgs bindings
        [v "record", decoded expectedInstruction]
        [record, decoded actualInstruction] = [] := by
    have recordArgumentExact :
        matchRelationArgument bindings (v "record") record = [[]] := by
      simp only [v, matchRelationArgument, recordFound, ↓reduceIte]
    have decisionArgumentEmpty :
        matchRelationArgument bindings (decoded expectedInstruction)
          (decoded actualInstruction) = [] := by
      /- A structural schema is matched in its original form; only a
         top-level metavariable consults the bindings. -/
      rw [show
        matchRelationArgument bindings (decoded expectedInstruction)
            (decoded actualInstruction) =
          matchPattern (decoded expectedInstruction) (decoded actualInstruction) by
        simp only [decoded, DerivationWordMachineLanguageDef.a, matchRelationArgument]]
      exact mismatch
    simp only [matchRelationArgs, recordArgumentExact, List.flatMap_singleton]
    simp [mergeBindings, decisionArgumentEmpty]
  change relationQueryStep (relationEnv host) language bindings
      "DWMDecodeRecord" [v "record", decoded expectedInstruction] = []
  simp only [relationQueryStep]
  rw [show
    List.map (applyBindings bindings)
        [v "record", decoded expectedInstruction] =
      [record, applyBindings bindings (decoded expectedInstruction)] by
        simp only [List.map_cons, List.map_nil, recordApplied]]
  rw [show
    builtinRelationTuples language "DWMDecodeRecord"
          [record, applyBindings bindings (decoded expectedInstruction)] ++
        (relationEnv host).tuples "DWMDecodeRecord"
          [record, applyBindings bindings (decoded expectedInstruction)] =
      [[record, decoded actualInstruction]] by
        simpa [relationEnv] using rowsExact]
  simp [argumentsMismatch]

#print axioms decode_query_empty_of_mismatch

theorem applyRuleUsing_empty_of_decode_mismatch
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (rule : RewriteRule) (term record expectedInstruction actualInstruction :
      Pattern)
    (remainingPremises : List Premise)
    (premisesStartWithDecode :
      rule.premises =
        query "DWMDecodeRecord" [v "record", decoded expectedInstruction] ::
          remainingPremises)
    (recordDecoded :
      decodeDecision host record = decoded actualInstruction)
    (matchedRecord : ∀ bindings,
      bindings ∈
        Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
          language rule term →
      bindings.lookup "record" = some record)
    (decodedShapesDisjoint : ∀ bindings,
      bindings ∈
        Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
          language rule term →
      matchPattern (decoded expectedInstruction) (decoded actualInstruction) = []) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) rule term = [] := by
  unfold applyRuleUsing
  rw [List.flatMap_eq_nil_iff]
  intro bindings membership
  rw [premisesStartWithDecode]
  have decodeEmpty := decode_query_empty_of_mismatch host bindings record
    expectedInstruction actualInstruction (matchedRecord bindings membership)
    recordDecoded (decodedShapesDisjoint bindings membership)
  have headEmpty :
      premiseStepUsing (engineBasePremises (relationEnv host)) language
        (fun _ => []) bindings
        (query "DWMDecodeRecord" [v "record", decoded expectedInstruction]) =
        [] := by
    simpa only [query, premiseStepUsing, engineBasePremises] using decodeEmpty
  simp only [premisesUsing, headEmpty, List.flatMap_nil, List.map_nil]

#print axioms applyRuleUsing_empty_of_decode_mismatch

theorem generic_record_rule_empty_of_decode_mismatch
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (rule : RewriteRule)
    (record rest nodes nextId root serviceState expectedInstruction
      actualInstruction : Pattern)
    (remainingPremises : List Premise)
    (premisesStartWithDecode :
      rule.premises =
        query "DWMDecodeRecord" [v "record", decoded expectedInstruction] ::
          remainingPremises)
    (leftExact : rule.left =
      run (recordsCons (v "record") (v "rest")) (v "nodes")
        (v "nextId") (v "root") (v "serviceState"))
    (recordDecoded :
      decodeDecision host record = decoded actualInstruction)
    (mismatchAtStart :
      matchPattern (decoded expectedInstruction) (decoded actualInstruction) = []) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) rule
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  apply applyRuleUsing_empty_of_decode_mismatch host rule
    (run (recordsCons record rest) nodes nextId root serviceState) record
    expectedInstruction actualInstruction remainingPremises
    premisesStartWithDecode recordDecoded
  · intro bindings membership
    rw [generic_record_left_match_exact rule record rest nodes nextId root
      serviceState leftExact] at membership
    simp only [List.mem_singleton] at membership
    subst bindings
    simp [inputStartBindings, Bindings.lookup]
  · intro bindings membership
    rw [generic_record_left_match_exact rule record rest nodes nextId root
      serviceState leftExact] at membership
    simp only [List.mem_singleton] at membership
    subst bindings
    exact mismatchAtStart

#print axioms generic_record_rule_empty_of_decode_mismatch

theorem generic_lifted_record_rule_empty_of_decode_mismatch
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextId root serviceState expectedInstruction
      actualInstruction : Pattern)
    (sourceInstructionExact :
      sourceInstruction? sourceRule.left = some expectedInstruction)
    (leftExact : liftLeft sourceRule.left =
      run (recordsCons (v "record") (v "rest")) (v "nodes")
        (v "nextId") (v "root") (v "serviceState"))
    (recordDecoded :
      decodeDecision host record = decoded actualInstruction)
    (mismatchAtStart :
      matchPattern (decoded expectedInstruction) (decoded actualInstruction) = [])
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  have rejected := decode_query_empty_of_mismatch host
    (inputStartBindings record rest nodes nextId root serviceState) record
    expectedInstruction actualInstruction rfl
    recordDecoded mismatchAtStart
  refine applyRuleUsing_eq_of_plan (result := none)
    (generic_record_left_match_exact _ _ _ _ _ _ _ leftExact) ?_
  rw [show (liftRewrite sourceRule unannotated).premises =
    query "DWMDecodeRecord" [v "record", decoded expectedInstruction] ::
      sourceRule.premises.map liftPremise by simp [liftRewrite, sourceInstructionExact]]
  exact .reject rejected

#print axioms generic_lifted_record_rule_empty_of_decode_mismatch

theorem input_index_fault_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern :
      Pattern)
    (expectedId actualId : Nat)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern]) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  let prior := inputDecodedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue
  have rejected : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMIndexAdvance" [v "nextId", v "id", DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) = [] := by
    refine unmatchedReply_step_eq_nil (names := ["nextId", "id"]) (values := [nextIdPattern, idPattern])
      (reply := DerivationCheckMachineLanguageDef.a "dcm:decision-index" [advancedPattern]) ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.nil))
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [indexAdvance_tuple_for_request host _ _ _ expectedId actualId nextIdDecoded idDecoded, indexAccepted]
      rfl
    · simp [matchRelationArgument, matchPattern, DerivationCheckMachineLanguageDef.decisionFault,
        DerivationCheckMachineLanguageDef.a, v]
  refine applyRuleUsing_eq_of_plan (result := none)
    (generic_record_left_match_exact (liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition)
      record rest nodes nextIdPattern root serviceStatePattern liftedInputAccept_left) ?_
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputIndexFaultTransition, sourceInstruction?,
    liftPremise, liftPattern, DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
    DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
    DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
    DerivationWordMachineLanguageDef.a]
  exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.reject rejected)

#print axioms input_index_fault_applyRule_empty

theorem input_index_fault_applyRule_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue faultPatternValue :
      Pattern)
    (expectedId actualId : Nat)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (indexFaulted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  let prior := inputDecodedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue
  have faultStep : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMIndexAdvance" [v "nextId", v "id",
        DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) =
      [("fault", faultPatternValue) :: prior] := by
    refine singleFieldReply_step_eq (names := ["nextId", "id"]) (values := [nextIdPattern, idPattern])
      (constructor := "dcm:decision-fault") (outputName := "fault") ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.nil))
    · simp [prior, inputStartBindings, inputDecodedBindings, Bindings.lookup]
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [indexAdvance_tuple_for_request host _ _ _ expectedId actualId nextIdDecoded idDecoded, indexFaulted]
      rfl
  let faultRule := liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition
  have leftShape : faultRule.left = _ := liftedInputAccept_left
  have rightShape : faultRule.right =
      halted (DerivationCheckMachineLanguageDef.outcomeFault (v "fault")) (v "nodes") := by
    simp [faultRule, liftRewrite, DerivationCheckMachineLanguageDef.inputIndexFaultTransition, liftPattern, halted,
      DerivationCheckMachineLanguageDef.halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.v,
      DerivationWordMachineLanguageDef.a, v]
  have aligned : ruleDepthAligned faultRule = true := by
    apply ruleDepthAligned_of_binderFree faultRule
    · simp [leftShape, run, recordsCons, DerivationWordMachineLanguageDef.a, v, binderFree, binderFreeList]
    · simp [rightShape, halted, DerivationCheckMachineLanguageDef.outcomeFault,
        DerivationCheckMachineLanguageDef.a, DerivationWordMachineLanguageDef.a,
        v, binderFree, binderFreeList]
  refine apply_lifted_record_fault_eq host (final := ("fault", faultPatternValue) :: prior)
    leftShape rightShape aligned ?_ ?_ ?_
  · simp [liftRewrite, DerivationCheckMachineLanguageDef.inputIndexFaultTransition, sourceInstruction?, liftPremise,
      liftPattern, DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
      DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
      DerivationWordMachineLanguageDef.a]
    exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
        (.advance faultStep (.done (("fault", faultPatternValue) :: prior)))
  · simp [prior, inputStartBindings, inputDecodedBindings, Bindings.lookup]
  · rfl

#print axioms input_index_fault_applyRule_exact

def inputIndexSuccessSourceRules : List RewriteRule := [
  DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition,
  DerivationCheckMachineLanguageDef.inputDecisionFaultTransition,
  DerivationCheckMachineLanguageDef.inputAcceptTransition
]

/-- Once index validation returns a fault, none of the later input rows can
run.  This keeps the faulting relation deterministic without rechecking later
semantic services. -/
theorem input_index_fault_excludes_later_rule
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue faultPatternValue :
      Pattern)
    (expectedId actualId : Nat)
    (membership : sourceRule ∈ inputIndexSuccessSourceRules)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (indexFaulted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue)
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  have rejected : PremisePlan (engineBasePremises (relationEnv host)) language (fun _ => [])
      (inputStartBindings record rest nodes nextIdPattern root serviceStatePattern)
      [inputDecodeQuery, advanceIndexQuery] none :=
    .advance (input_decode_premise_exact host record rest nodes nextIdPattern root
      serviceStatePattern idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.reject (indexAdvance_premise_empty_of_fault host
        (inputDecodedBindings record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue)
        nextIdPattern idPattern (v "advanced") faultPatternValue expectedId actualId
        rfl
        rfl
        nextIdDecoded idDecoded indexFaulted))
  refine apply_lifted_record_of_rejected_prefix (instruction := inputSourceInstruction) (earlier := [advanceIndexQuery])
    membership (by decide +kernel) unannotated ?_ rejected
  simp [liftRecordPremises, inputSourceInstruction, inputDecodeQuery, advanceIndexQuery,
    liftPremise, liftPattern, query, v, DerivationCheckMachineLanguageDef.a]

#print axioms input_index_fault_excludes_later_rule

theorem input_relevance_fault_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern :
      Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept") :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite
        DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  let prior := inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
  have rejected : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMRelevanceShapeDecision" [v "id", v "relevance", DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) = [] := by
    refine unmatchedReply_step_eq_nil (names := ["id", "relevance"]) (values := [idPattern, relevancePatternValue])
      (reply := DerivationCheckMachineLanguageDef.a "dcm:decision-accept") ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.nil))
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [relevanceShape_tuple_for_request host _ _ _ actualId relevance idDecoded relevanceDecoded, relevanceAccepted]
      rfl
    · simp [matchRelationArgument, matchPattern, DerivationCheckMachineLanguageDef.decisionFault,
        DerivationCheckMachineLanguageDef.a, v]
  refine applyRuleUsing_eq_of_plan (result := none)
    (generic_record_left_match_exact (liftRewrite DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition)
      record rest nodes nextIdPattern root serviceStatePattern liftedInputAccept_left) ?_
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition, sourceInstruction?,
    liftPremise, liftPattern, DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
    DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
    DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
    DerivationWordMachineLanguageDef.a]
  exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.advance (input_index_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
        expectedId actualId nextIdDecoded idDecoded indexAccepted)
      (.reject rejected))

#print axioms input_relevance_fault_applyRule_empty

theorem input_relevance_fault_applyRule_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceFaulted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite
        DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  let prior := inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
  have faultStep : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMRelevanceShapeDecision" [v "id", v "relevance",
        DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) =
      [("fault", faultPatternValue) :: prior] := by
    refine singleFieldReply_step_eq (names := ["id", "relevance"]) (values := [idPattern, relevancePatternValue])
      (constructor := "dcm:decision-fault") (outputName := "fault") ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.nil))
    · simp [prior, inputStartBindings, inputDecodedBindings, inputIndexedBindings, Bindings.lookup]
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [relevanceShape_tuple_for_request host _ _ _ actualId relevance idDecoded relevanceDecoded, relevanceFaulted]
      rfl
  let faultRule := liftRewrite DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition
  have leftShape : faultRule.left = _ := liftedInputAccept_left
  have rightShape : faultRule.right =
      halted (DerivationCheckMachineLanguageDef.outcomeFault (v "fault")) (v "nodes") := by
    simp [faultRule, liftRewrite, DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition, liftPattern, halted,
      DerivationCheckMachineLanguageDef.halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.v,
      DerivationWordMachineLanguageDef.a, v]
  have aligned : ruleDepthAligned faultRule = true := by
    apply ruleDepthAligned_of_binderFree faultRule
    · simp [leftShape, run, recordsCons, DerivationWordMachineLanguageDef.a, v, binderFree, binderFreeList]
    · simp [rightShape, halted, DerivationCheckMachineLanguageDef.outcomeFault,
        DerivationCheckMachineLanguageDef.a, DerivationWordMachineLanguageDef.a,
        v, binderFree, binderFreeList]
  refine apply_lifted_record_fault_eq host (final := ("fault", faultPatternValue) :: prior)
    leftShape rightShape aligned ?_ ?_ ?_
  · simp [liftRewrite, DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition, sourceInstruction?, liftPremise,
      liftPattern, DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
      DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
      DerivationWordMachineLanguageDef.a]
    exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
        (.advance (input_index_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
          expectedId actualId nextIdDecoded idDecoded indexAccepted)
        (.advance faultStep (.done (("fault", faultPatternValue) :: prior))))
  · simp [prior, inputStartBindings, inputDecodedBindings, inputIndexedBindings, Bindings.lookup]
  · rfl

#print axioms input_relevance_fault_applyRule_exact

def inputRelevanceSuccessSourceRules : List RewriteRule := [
  DerivationCheckMachineLanguageDef.inputDecisionFaultTransition,
  DerivationCheckMachineLanguageDef.inputAcceptTransition
]

theorem input_relevance_fault_excludes_later_rule
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (membership : sourceRule ∈ inputRelevanceSuccessSourceRules)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceFaulted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue)
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  have rejected : PremisePlan (engineBasePremises (relationEnv host)) language (fun _ => [])
      (inputStartBindings record rest nodes nextIdPattern root serviceStatePattern)
      [inputDecodeQuery, advanceIndexQuery, acceptRelevanceQuery] none :=
    .advance (input_decode_premise_exact host record rest nodes nextIdPattern root
      serviceStatePattern idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.advance (input_index_premise_exact host record rest nodes nextIdPattern root
        serviceStatePattern idPattern formulaPattern provenancePattern relevancePatternValue
        advancedPattern expectedId actualId nextIdDecoded idDecoded indexAccepted)
        (.reject (relevanceAccept_premise_empty_of_fault host
          (inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
            idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern)
          idPattern relevancePatternValue faultPatternValue actualId relevance
          rfl
          rfl
          idDecoded relevanceDecoded relevanceFaulted)))
  refine apply_lifted_record_of_rejected_prefix (instruction := inputSourceInstruction) (earlier := [advanceIndexQuery, acceptRelevanceQuery])
    membership (by decide +kernel) unannotated ?_ rejected
  simp [liftRecordPremises, inputSourceInstruction, inputDecodeQuery, advanceIndexQuery,
    acceptRelevanceQuery, liftPremise, liftPattern, query, v, DerivationCheckMachineLanguageDef.a]

#print axioms input_relevance_fault_excludes_later_rule

-- The later rows must carry both checks in their actual order.
example : inputRelevanceSuccessSourceRules.all
    (checkRecordPrefix inputSourceInstruction [advanceIndexQuery, acceptRelevanceQuery]) = true := by
  decide +kernel

example : inputRelevanceSuccessSourceRules.all
    (checkRecordPrefix inputSourceInstruction [acceptRelevanceQuery, advanceIndexQuery]) = false := by
  decide +kernel

example : checkRecordPrefix inputSourceInstruction []
    { DerivationCheckMachineLanguageDef.inputAcceptTransition with bindings := some ⟨[], []⟩ } = false := by
  decide +kernel

theorem input_decision_fault_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      nextServiceStatePattern : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState) (provenance : Provenance)
    (formula : Formula)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputAccepted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionState
          nextServiceStatePattern) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite
        DerivationCheckMachineLanguageDef.inputDecisionFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  let prior := inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
  have rejected : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMInputDecision" [v "id", v "serviceState", v "provenance", v "formula", DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) = [] := by
    refine unmatchedReply_step_eq_nil (names := ["id", "serviceState", "provenance", "formula"]) (values := [idPattern, serviceStatePattern, provenancePattern, formulaPattern])
      (reply := DerivationCheckMachineLanguageDef.decisionState nextServiceStatePattern) ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil))))
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [inputDecision_tuple_for_request host actualId _ _ _ _ _ serviceState provenance formula
        idDecoded serviceStateDecoded provenanceDecoded formulaDecoded, inputAccepted]
      rfl
    · simp [matchRelationArgument, matchPattern, DerivationCheckMachineLanguageDef.decisionFault,
        DerivationCheckMachineLanguageDef.a, v, DerivationCheckMachineLanguageDef.decisionState]
  refine applyRuleUsing_eq_of_plan (result := none)
    (generic_record_left_match_exact (liftRewrite DerivationCheckMachineLanguageDef.inputDecisionFaultTransition)
      record rest nodes nextIdPattern root serviceStatePattern liftedInputAccept_left) ?_
  simp [liftRewrite, DerivationCheckMachineLanguageDef.inputDecisionFaultTransition, sourceInstruction?,
    liftPremise, liftPattern, DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
    DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
    DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
    DerivationWordMachineLanguageDef.a]
  exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.advance (input_index_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
        expectedId actualId nextIdDecoded idDecoded indexAccepted)
      (.advance (inputRelevanceAccept_step_eq host prior idPattern relevancePatternValue actualId relevance
        rfl rfl
        idDecoded relevanceDecoded relevanceAccepted)
      (.reject rejected)))

#print axioms input_decision_fault_applyRule_empty

theorem input_decision_fault_applyRule_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState) (provenance : Provenance)
    (formula : Formula)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputFaulted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite
        DerivationCheckMachineLanguageDef.inputDecisionFaultTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  let prior := inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
  have faultStep : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMInputDecision" [v "id", v "serviceState", v "provenance", v "formula",
        DerivationCheckMachineLanguageDef.decisionFault (v "fault")]) =
      [("fault", faultPatternValue) :: prior] := by
    refine singleFieldReply_step_eq (names := ["id", "serviceState", "provenance", "formula"]) (values := [idPattern, serviceStatePattern, provenancePattern, formulaPattern])
      (constructor := "dcm:decision-fault") (outputName := "fault") ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil))))
    · simp [prior, inputStartBindings, inputDecodedBindings, inputIndexedBindings, Bindings.lookup]
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [inputDecision_tuple_for_request host actualId _ _ _ _ _ serviceState provenance formula
        idDecoded serviceStateDecoded provenanceDecoded formulaDecoded, inputFaulted]
      rfl
  let faultRule := liftRewrite DerivationCheckMachineLanguageDef.inputDecisionFaultTransition
  have leftShape : faultRule.left = _ := liftedInputAccept_left
  have rightShape : faultRule.right =
      halted (DerivationCheckMachineLanguageDef.outcomeFault (v "fault")) (v "nodes") := by
    simp [faultRule, liftRewrite, DerivationCheckMachineLanguageDef.inputDecisionFaultTransition, liftPattern, halted,
      DerivationCheckMachineLanguageDef.halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.v,
      DerivationWordMachineLanguageDef.a, v]
  have aligned : ruleDepthAligned faultRule = true := by
    apply ruleDepthAligned_of_binderFree faultRule
    · simp [leftShape, run, recordsCons, DerivationWordMachineLanguageDef.a, v, binderFree, binderFreeList]
    · simp [rightShape, halted, DerivationCheckMachineLanguageDef.outcomeFault,
        DerivationCheckMachineLanguageDef.a, DerivationWordMachineLanguageDef.a,
        v, binderFree, binderFreeList]
  refine apply_lifted_record_fault_eq host (final := ("fault", faultPatternValue) :: prior)
    leftShape rightShape aligned ?_ ?_ ?_
  · simp [liftRewrite, DerivationCheckMachineLanguageDef.inputDecisionFaultTransition, sourceInstruction?, liftPremise,
      liftPattern, DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons, DerivationCheckMachineLanguageDef.v,
      DerivationCheckMachineLanguageDef.a, DerivationCheckMachineLanguageDef.query,
      DerivationCheckMachineLanguageDef.decisionFault, query, v, decoded,
      DerivationWordMachineLanguageDef.a]
    exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
        (.advance (input_index_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
          idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
          expectedId actualId nextIdDecoded idDecoded indexAccepted)
        (.advance (inputRelevanceAccept_step_eq host prior idPattern relevancePatternValue actualId relevance
          rfl
          rfl
          idDecoded relevanceDecoded relevanceAccepted)
        (.advance faultStep (.done (("fault", faultPatternValue) :: prior)))))
  · simp [prior, inputStartBindings, inputDecodedBindings, inputIndexedBindings, Bindings.lookup]
  · rfl

#print axioms input_decision_fault_applyRule_exact

theorem input_decision_fault_excludes_accept
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextIdPattern root serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState) (provenance : Provenance)
    (formula : Formula)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputFaulted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
      (run (recordsCons record rest) nodes nextIdPattern root
        serviceStatePattern) = [] := by
  let prior := inputIndexedBindings record rest nodes nextIdPattern root serviceStatePattern
    idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
  have rejected : premiseStepWithEnv (relationEnv host) language prior
      (query "DCMInputDecision" [v "id", v "serviceState", v "provenance", v "formula", DerivationCheckMachineLanguageDef.decisionState (v "nextServiceState")]) = [] := by
    refine unmatchedReply_step_eq_nil (names := ["id", "serviceState", "provenance", "formula"]) (values := [idPattern, serviceStatePattern, provenancePattern, formulaPattern])
      (reply := DerivationCheckMachineLanguageDef.decisionFault faultPatternValue) ?_ ?_ ?_
    · exact .cons rfl (.cons rfl (.cons rfl (.cons rfl (.nil))))
    · simp only [builtinRelationTuples, relationEnv, List.nil_append, List.cons_append]
      rw [inputDecision_tuple_for_request host actualId _ _ _ _ _ serviceState provenance formula
        idDecoded serviceStateDecoded provenanceDecoded formulaDecoded, inputFaulted]
      rfl
    · simp [matchRelationArgument, matchPattern, DerivationCheckMachineLanguageDef.decisionFault,
        DerivationCheckMachineLanguageDef.a, v, DerivationCheckMachineLanguageDef.decisionState]
  refine applyRuleUsing_eq_of_plan (result := none)
    (generic_record_left_match_exact (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
      record rest nodes nextIdPattern root serviceStatePattern liftedInputAccept_left) ?_
  rw [liftedInputAccept_premises]
  exact .advance (input_decode_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded)
      (.advance (input_index_premise_exact host record rest nodes nextIdPattern root serviceStatePattern
        idPattern formulaPattern provenancePattern relevancePatternValue advancedPattern
        expectedId actualId nextIdDecoded idDecoded indexAccepted)
      (.advance (inputRelevanceAccept_step_eq host prior idPattern relevancePatternValue actualId relevance
        rfl rfl
        idDecoded relevanceDecoded relevanceAccepted)
      (.reject rejected)))

#print axioms input_decision_fault_excludes_accept

def genericNonInputSourceRules : List RewriteRule := [
  DerivationCheckMachineLanguageDef.inferIndexFaultTransition,
  DerivationCheckMachineLanguageDef.inferRelevanceFaultTransition,
  DerivationCheckMachineLanguageDef.inferParentFaultTransition,
  DerivationCheckMachineLanguageDef.inferRuleFaultTransition,
  DerivationCheckMachineLanguageDef.inferAcceptTransition,
  DerivationCheckMachineLanguageDef.dropFaultTransition,
  DerivationCheckMachineLanguageDef.dropAcceptTransition
]

theorem generic_non_input_lifted_rule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextId root serviceState id formula provenance
      relevance : Pattern)
    (membership : sourceRule ∈ genericNonInputSourceRules)
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [id, formula, provenance, relevance]))
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  simp only [genericNonInputSourceRules, List.mem_cons, List.mem_nil_iff,
    or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine generic_lifted_record_rule_empty_of_decode_mismatch host _ record
      rest nodes nextId root serviceState _ _ rfl ?_ recordDecoded ?_
    · simp [liftLeft, liftPattern,
        DerivationCheckMachineLanguageDef.inferIndexFaultTransition,
        DerivationCheckMachineLanguageDef.inferRelevanceFaultTransition,
        DerivationCheckMachineLanguageDef.inferParentFaultTransition,
        DerivationCheckMachineLanguageDef.inferRuleFaultTransition,
        DerivationCheckMachineLanguageDef.inferAcceptTransition,
        DerivationCheckMachineLanguageDef.dropFaultTransition,
        DerivationCheckMachineLanguageDef.dropAcceptTransition,
        DerivationCheckMachineLanguageDef.run,
        DerivationCheckMachineLanguageDef.instructionsCons,
        DerivationCheckMachineLanguageDef.v, DerivationCheckMachineLanguageDef.a,
        run, recordsCons, v, DerivationWordMachineLanguageDef.a]
    · simp [decoded, DerivationWordMachineLanguageDef.a,
        DerivationCheckMachineLanguageDef.a, matchPattern, matchArgs]

#print axioms generic_non_input_lifted_rule_empty

theorem malformed_record_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextId root serviceState actualInstruction : Pattern)
    (recordDecoded :
      decodeDecision host record = decoded actualInstruction) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) malformedRecordTransition
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  simp [applyRuleUsing, premisesUsing, premiseStepUsing, engineBasePremises,
    malformedRecordTransition, query, v, run, recordsCons, decoded,
    decodeRejected, DerivationWordMachineLanguageDef.a, relationEnv,
    relationTuples, recordDecoded, premiseStepWithEnv, relationQueryStep,
    builtinRelationTuples, matchRelationArgs, matchRelationArgument,
    matchPattern, matchArgs, mergeBindings, applyBindings, Bindings.lookup]

#print axioms malformed_record_applyRule_empty

theorem missing_finish_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextId root serviceState : Pattern) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.missingFinishTransition)
      (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft, liftPattern,
    DerivationCheckMachineLanguageDef.missingFinishTransition,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsNil,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v,
    run, recordsCons, recordsNil, DerivationWordMachineLanguageDef.a,
    matchPattern, matchArgs, mergeBindings]

#print axioms missing_finish_applyRule_empty

theorem duplicate_root_on_root_none_applyRule_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record rest nodes nextId serviceState : Pattern) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => [])
      (liftRewrite DerivationCheckMachineLanguageDef.duplicateRootTransition)
      (run (recordsCons record rest) nodes nextId
        DerivationCheckMachineLanguageDef.rootNone serviceState) = [] := by
  simp [applyRuleUsing, premisesUsing, premiseStepUsing, engineBasePremises,
    liftRewrite, sourceInstruction?, liftLeft, liftPattern,
    DerivationCheckMachineLanguageDef.duplicateRootTransition,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsCons,
    DerivationCheckMachineLanguageDef.rootNone,
    DerivationCheckMachineLanguageDef.rootSome,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v,
    query, v, run, recordsCons, decoded, DerivationWordMachineLanguageDef.a,
    relationEnv, relationTuples, premiseStepWithEnv,
    relationQueryStep, builtinRelationTuples, matchRelationArgs,
    matchRelationArgument, matchPattern, matchArgs, mergeBindings,
    applyBindings, Bindings.lookup]

#print axioms duplicate_root_on_root_none_applyRule_empty

theorem root_rules_on_input_record_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextId serviceState id formula provenance relevance :
      Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.rootFaultTransition,
      DerivationCheckMachineLanguageDef.rootAcceptTransition])
    (recordDecoded :
      decodeDecision host record =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [id, formula, provenance, relevance]))
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextId
        DerivationCheckMachineLanguageDef.rootNone serviceState) = [] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl
  · simp [applyRuleUsing, premisesUsing, premiseStepUsing,
      engineBasePremises, liftRewrite, sourceInstruction?, liftLeft,
      liftPattern, liftPremise,
      DerivationCheckMachineLanguageDef.rootFaultTransition,
      DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons,
      DerivationCheckMachineLanguageDef.rootNone,
      DerivationCheckMachineLanguageDef.a,
      DerivationCheckMachineLanguageDef.v,
      DerivationCheckMachineLanguageDef.query,
      query, v, run, recordsCons, decoded,
      DerivationWordMachineLanguageDef.a, relationEnv, relationTuples,
      recordDecoded, premiseStepWithEnv, relationQueryStep,
      builtinRelationTuples, matchRelationArgs, matchRelationArgument,
      matchPattern, matchArgs, mergeBindings, applyBindings, Bindings.lookup]
  · simp [applyRuleUsing, premisesUsing, premiseStepUsing,
      engineBasePremises, liftRewrite, sourceInstruction?, liftLeft,
      liftPattern, liftPremise,
      DerivationCheckMachineLanguageDef.rootAcceptTransition,
      DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons,
      DerivationCheckMachineLanguageDef.rootNone,
      DerivationCheckMachineLanguageDef.a,
      DerivationCheckMachineLanguageDef.v,
      DerivationCheckMachineLanguageDef.query,
      query, v, run, recordsCons, decoded,
      DerivationWordMachineLanguageDef.a, relationEnv, relationTuples,
      recordDecoded, premiseStepWithEnv, relationQueryStep,
      builtinRelationTuples, matchRelationArgs, matchRelationArgument,
      matchPattern, matchArgs, mergeBindings, applyBindings, Bindings.lookup]

#print axioms root_rules_on_input_record_empty

theorem finish_root_some_rules_on_root_none_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record rest nodes nextId serviceState : Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
      DerivationCheckMachineLanguageDef.finishRootFaultTransition,
      DerivationCheckMachineLanguageDef.finishVerifiedTransition])
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons record rest) nodes nextId
        DerivationCheckMachineLanguageDef.rootNone serviceState) = [] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl
  · simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft,
      liftPattern,
      DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
      DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons,
      DerivationCheckMachineLanguageDef.instructionsNil,
      DerivationCheckMachineLanguageDef.rootNone,
      DerivationCheckMachineLanguageDef.rootSome,
      DerivationCheckMachineLanguageDef.a,
      DerivationCheckMachineLanguageDef.v,
      run, recordsCons, recordsNil, DerivationWordMachineLanguageDef.a,
      matchPattern, matchArgs, mergeBindings]
  · simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft,
      liftPattern,
      DerivationCheckMachineLanguageDef.finishRootFaultTransition,
      DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons,
      DerivationCheckMachineLanguageDef.instructionsNil,
      DerivationCheckMachineLanguageDef.rootNone,
      DerivationCheckMachineLanguageDef.rootSome,
      DerivationCheckMachineLanguageDef.a,
      DerivationCheckMachineLanguageDef.v,
      run, recordsCons, recordsNil, DerivationWordMachineLanguageDef.a,
      matchPattern, matchArgs, mergeBindings]
  · simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft,
      liftPattern,
      DerivationCheckMachineLanguageDef.finishVerifiedTransition,
      DerivationCheckMachineLanguageDef.run,
      DerivationCheckMachineLanguageDef.instructionsCons,
      DerivationCheckMachineLanguageDef.instructionsNil,
      DerivationCheckMachineLanguageDef.rootNone,
      DerivationCheckMachineLanguageDef.rootSome,
      DerivationCheckMachineLanguageDef.a,
      DerivationCheckMachineLanguageDef.v,
      run, recordsCons, recordsNil, DerivationWordMachineLanguageDef.a,
      matchPattern, matchArgs, mergeBindings]

#print axioms finish_root_some_rules_on_root_none_empty

theorem finish_shape_rules_on_input_record_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextId serviceState id formula provenance relevance : Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.finishTrailingTransition,
      DerivationCheckMachineLanguageDef.finishMissingRootTransition])
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [id, formula, provenance, relevance]))
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
        nodes nextId DerivationCheckMachineLanguageDef.rootNone serviceState) =
      [] := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl
  · cases remainingRecords with
    | nil =>
        simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft,
          liftPattern,
          DerivationCheckMachineLanguageDef.finishTrailingTransition,
          DerivationCheckMachineLanguageDef.run,
          DerivationCheckMachineLanguageDef.instructionsCons,
          DerivationCheckMachineLanguageDef.a,
          DerivationCheckMachineLanguageDef.v,
          run, recordsCons, recordsPattern,
          DerivationWordMachineLanguageDef.a,
          DerivationWordMachineRelationEnv.a, matchPattern, matchArgs,
          mergeBindings]
    | cons nextRecord trailingRecords =>
        simp [applyRuleUsing, premisesUsing, premiseStepUsing,
          engineBasePremises, liftRewrite, sourceInstruction?, liftLeft,
          liftPattern,
          DerivationCheckMachineLanguageDef.finishTrailingTransition,
          DerivationCheckMachineLanguageDef.run,
          DerivationCheckMachineLanguageDef.instructionsCons,
          DerivationCheckMachineLanguageDef.a,
          DerivationCheckMachineLanguageDef.v,
          query, v, run, recordsCons, recordsPattern, decoded,
          DerivationWordMachineLanguageDef.a,
          DerivationWordMachineRelationEnv.a, relationEnv, relationTuples,
          recordDecoded, premiseStepWithEnv, relationQueryStep,
          builtinRelationTuples, matchRelationArgs, matchRelationArgument,
          matchPattern, matchArgs, mergeBindings, applyBindings,
          Bindings.lookup]
  · cases remainingRecords with
    | nil =>
        simp [applyRuleUsing, premisesUsing, premiseStepUsing,
          engineBasePremises, liftRewrite, sourceInstruction?, liftLeft,
          liftPattern,
          DerivationCheckMachineLanguageDef.finishMissingRootTransition,
          DerivationCheckMachineLanguageDef.run,
          DerivationCheckMachineLanguageDef.instructionsCons,
          DerivationCheckMachineLanguageDef.instructionsNil,
          DerivationCheckMachineLanguageDef.rootNone,
          DerivationCheckMachineLanguageDef.a,
          DerivationCheckMachineLanguageDef.v,
          query, v, run, recordsCons, recordsNil, recordsPattern, decoded,
          DerivationWordMachineLanguageDef.a,
          DerivationWordMachineRelationEnv.a, relationEnv, relationTuples,
          recordDecoded, premiseStepWithEnv, relationQueryStep,
          builtinRelationTuples, matchRelationArgs, matchRelationArgument,
          matchPattern, matchArgs, mergeBindings, applyBindings,
          Bindings.lookup]
    | cons nextRecord trailingRecords =>
        simp [applyRuleUsing, liftRewrite, sourceInstruction?, liftLeft,
          liftPattern,
          DerivationCheckMachineLanguageDef.finishMissingRootTransition,
          DerivationCheckMachineLanguageDef.run,
          DerivationCheckMachineLanguageDef.instructionsCons,
          DerivationCheckMachineLanguageDef.instructionsNil,
          DerivationCheckMachineLanguageDef.rootNone,
          DerivationCheckMachineLanguageDef.a,
          DerivationCheckMachineLanguageDef.v,
          run, recordsCons, recordsNil, recordsPattern,
          DerivationWordMachineLanguageDef.a,
          DerivationWordMachineRelationEnv.a, matchPattern, matchArgs,
          mergeBindings]

#print axioms finish_shape_rules_on_input_record_empty

private def beforeInputRows : List RewriteRule := [
  malformedRecordTransition, liftRewrite DerivationCheckMachineLanguageDef.missingFinishTransition]

private def inputRows : List RewriteRule := [
  liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition,
  liftRewrite DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition,
  liftRewrite DerivationCheckMachineLanguageDef.inputDecisionFaultTransition,
  liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition]

private def afterInputRows : List RewriteRule :=
  (DerivationCheckMachineLanguageDef.transitions.drop 5).pmap
    (fun row admitted => liftRewrite row admitted)
    (fun row member => source_transition_has_no_binding_metadata row (List.mem_of_mem_drop member))

private theorem inputRowBlocks :
    language.rewrites = beforeInputRows ++ inputRows ++ afterInputRows := rfl

private theorem selectedInputRows {α : Type} (step : RewriteRule → List α)
    (beforeEmpty : beforeInputRows.flatMap step = [])
    (afterEmpty : afterInputRows.flatMap step = []) :
    language.rewrites.flatMap step = inputRows.flatMap step := by
  simp only [inputRowBlocks, List.flatMap_append, beforeEmpty, afterEmpty,
    List.nil_append, List.append_nil]

private theorem inputRows_flatMap {α : Type} (step : RewriteRule → List α) :
    inputRows.flatMap step =
      step (liftRewrite DerivationCheckMachineLanguageDef.inputIndexFaultTransition) ++
      step (liftRewrite DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition) ++
      step (liftRewrite DerivationCheckMachineLanguageDef.inputDecisionFaultTransition) ++
      step (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition) := by
  simp only [inputRows, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem sourceRows_after_input :
    DerivationCheckMachineLanguageDef.transitions.drop 5 =
      genericNonInputSourceRules ++
        ([DerivationCheckMachineLanguageDef.duplicateRootTransition] ++
          ([DerivationCheckMachineLanguageDef.rootFaultTransition,
            DerivationCheckMachineLanguageDef.rootAcceptTransition] ++
            ([DerivationCheckMachineLanguageDef.finishTrailingTransition,
              DerivationCheckMachineLanguageDef.finishMissingRootTransition] ++
              [DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
                DerivationCheckMachineLanguageDef.finishRootFaultTransition,
                DerivationCheckMachineLanguageDef.finishVerifiedTransition]))) := rfl

/-- The tail of the authored table contributes no answers for a decoded input at an empty root. -/
private theorem afterInputRows_empty
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remaining : DerivationCheckMachineBinary.WordProgram)
    (nodes nextId serviceState id formula provenance relevance : Pattern)
    (decodedInput : decodeDecision host (wordsPattern record) =
      decoded (DerivationCheckMachineLanguageDef.a "dcm:input" [id, formula, provenance, relevance])) :
    afterInputRows.flatMap (fun rule =>
      applyRuleUsing (engineBasePremises (relationEnv host)) language (fun _ => []) rule
        (run (recordsCons (wordsPattern record) (recordsPattern remaining)) nodes nextId
          DerivationCheckMachineLanguageDef.rootNone serviceState)) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro row present
  obtain ⟨original, member, rfl⟩ := List.mem_pmap.mp present
  let admitted := source_transition_has_no_binding_metadata original (List.mem_of_mem_drop member)
  have partitioned := member
  rw [sourceRows_after_input] at partitioned
  rcases List.mem_append.mp partitioned with generic | later
  · exact generic_non_input_lifted_rule_empty host original (wordsPattern record)
      (recordsPattern remaining) nodes nextId DerivationCheckMachineLanguageDef.rootNone
      serviceState id formula provenance relevance generic decodedInput admitted
  rcases List.mem_append.mp later with duplicate | later
  · rcases List.mem_singleton.mp duplicate with rfl
    exact duplicate_root_on_root_none_applyRule_empty host (wordsPattern record)
      (recordsPattern remaining) nodes nextId serviceState
  rcases List.mem_append.mp later with root | finish
  · exact root_rules_on_input_record_empty host original (wordsPattern record)
      (recordsPattern remaining) nodes nextId serviceState id formula provenance relevance
      root decodedInput admitted
  rcases List.mem_append.mp finish with shape | linked
  · exact finish_shape_rules_on_input_record_empty host original record remaining
      nodes nextId serviceState id formula provenance relevance shape decodedInput admitted
  · exact finish_root_some_rules_on_root_none_empty host original (wordsPattern record)
      (recordsPattern remaining) nodes nextId serviceState linked admitted

/-- A decoded input record restricts the full authored transition table to the
four input rows.  This is the reusable no-invention partition: semantic input
cases need only decide which one of those four rows succeeds. -/
theorem input_record_rewriteAt_partition
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextIdPattern serviceStatePattern idPattern formulaPattern
      provenancePattern relevancePatternValue : Pattern)
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue])) :
    let source := run
      (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
      nodes nextIdPattern DerivationCheckMachineLanguageDef.rootNone
      serviceStatePattern
    rewriteAt (engineBasePremises (relationEnv host)) language 1 source =
      applyRuleUsing (engineBasePremises (relationEnv host)) language
          (fun _ => [])
          (liftRewrite
            DerivationCheckMachineLanguageDef.inputIndexFaultTransition)
          source ++
        applyRuleUsing (engineBasePremises (relationEnv host)) language
          (fun _ => [])
          (liftRewrite
            DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition)
          source ++
        applyRuleUsing (engineBasePremises (relationEnv host)) language
          (fun _ => [])
          (liftRewrite
            DerivationCheckMachineLanguageDef.inputDecisionFaultTransition)
          source ++
        applyRuleUsing (engineBasePremises (relationEnv host)) language
          (fun _ => [])
          (liftRewrite DerivationCheckMachineLanguageDef.inputAcceptTransition)
          source := by
  dsimp only
  let current := run (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
    nodes nextIdPattern DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
  let step (rule : RewriteRule) := applyRuleUsing (engineBasePremises (relationEnv host))
    language (fun _ => []) rule current
  change language.rewrites.flatMap step = _
  have beforeEmpty : beforeInputRows.flatMap step = [] := by
    simp only [beforeInputRows, step, current, List.flatMap_cons, List.flatMap_nil,
      malformed_record_applyRule_empty host _ _ _ _ _ _ _ recordDecoded,
      missing_finish_applyRule_empty, List.nil_append]
  have afterEmpty : afterInputRows.flatMap step = [] :=
    afterInputRows_empty host record remainingRecords nodes nextIdPattern serviceStatePattern
      idPattern formulaPattern provenancePattern relevancePatternValue recordDecoded
  exact (selectedInputRows step beforeEmpty afterEmpty).trans (inputRows_flatMap step)

#print axioms input_record_rewriteAt_partition

/-- An index mismatch is the unique whole-relation successor for an input
record.  Later relevance and calculus services are not consulted. -/
theorem input_index_fault_rewriteAt_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextIdPattern serviceStatePattern idPattern formulaPattern
      provenancePattern relevancePatternValue faultPatternValue : Pattern)
    (expectedId actualId : Nat)
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (indexFaulted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    rewriteAt (engineBasePremises (relationEnv host)) language 1
      (run (recordsCons (wordsPattern record)
        (recordsPattern remainingRecords)) nodes nextIdPattern
        DerivationCheckMachineLanguageDef.rootNone serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  rw [input_record_rewriteAt_partition host record remainingRecords nodes
    nextIdPattern serviceStatePattern idPattern formulaPattern
    provenancePattern relevancePatternValue recordDecoded]
  rw [input_index_fault_applyRule_exact host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue faultPatternValue
    expectedId actualId recordDecoded nextIdDecoded idDecoded indexFaulted]
  rw [input_index_fault_excludes_later_rule host
    DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue faultPatternValue
    expectedId actualId (by simp [inputIndexSuccessSourceRules]) recordDecoded
    nextIdDecoded idDecoded indexFaulted]
  rw [input_index_fault_excludes_later_rule host
    DerivationCheckMachineLanguageDef.inputDecisionFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue faultPatternValue
    expectedId actualId (by simp [inputIndexSuccessSourceRules]) recordDecoded
    nextIdDecoded idDecoded indexFaulted]
  rw [input_index_fault_excludes_later_rule host
    DerivationCheckMachineLanguageDef.inputAcceptTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue faultPatternValue
    expectedId actualId (by simp [inputIndexSuccessSourceRules]) recordDecoded
    nextIdDecoded idDecoded indexFaulted]
  simp

#print axioms input_index_fault_rewriteAt_exact

/-- An input index mismatch commutes with the semantic machine and the actual
authored word-machine relation.  The semantic machine halts before relevance
or calculus services run, and the target retains the unchanged node receipt. -/
theorem input_index_fault_semantic_square
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (remainingInstructions : List
      (Instruction Formula Rule Evidence Provenance Obligation))
    (oldNodes : List (Node Formula))
    (expectedId actualId : Nat) (formula : Formula)
    (provenance : Provenance) (relevance : RelevanceWitness)
    (serviceState : ServiceState)
    (formulaPattern provenancePattern serviceStatePattern nodesPatternValue :
      Pattern)
    (idsDiffer : actualId ≠ expectedId)
    (recordInstructionDecoded :
      DerivationCheckMachineBinary.decodeInstructionUsing?
          host.codecs.decoders record =
        some (.input actualId formula provenance relevance))
    (remainingDecoded :
      DerivationCheckMachineBinary.decodeProgramUsing?
          host.codecs.decoders remainingRecords =
        some remainingInstructions)
    (formulaEncoded : encodeFormula? host formula = some formulaPattern)
    (provenanceEncoded :
      encodeProvenance? host provenance = some provenancePattern)
    (serviceStateEncoded :
      encodeServiceState? host serviceState = some serviceStatePattern)
    (nodesEncoded : nodesPattern? host oldNodes = some nodesPatternValue) :
    let before :
        State Formula Rule Evidence Provenance Obligation ServiceState := {
      instructions := .input actualId formula provenance relevance ::
        remainingInstructions
      nodes := oldNodes
      nextId := expectedId
      root? := none
      serviceState := serviceState
    }
    let failure := Fault.badNodeId expectedId actualId
    let source := run
      (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
      nodesPatternValue (indexPattern expectedId)
      DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
    let target := halted
      (DerivationCheckMachineLanguageDef.outcomeFault (faultPattern failure))
      nodesPatternValue
    EncodesConfig host (record :: remainingRecords) (.running before) source ∧
      step? host.services (.running before) =
        some (.halted (.fault failure)) ∧
      rewriteAt (engineBasePremises (relationEnv host)) language 1 source =
        [target] ∧
      EncodesConfig host remainingRecords (.halted (.fault failure))
        target := by
  dsimp only
  have recordDecoded := decode_input_words_exact host record actualId formula provenance relevance
    formulaPattern provenancePattern formulaEncoded provenanceEncoded recordInstructionDecoded
  have indexFaulted := indexDecision_of_ne (Ne.symm idsDiffer)
  constructor
  · exact record_source_encodes_running host none DerivationCheckMachineLanguageDef.rootNone record
      remainingRecords (.input actualId formula provenance relevance) remainingInstructions
      oldNodes expectedId serviceState serviceStatePattern nodesPatternValue recordInstructionDecoded
      remainingDecoded rfl serviceStateEncoded nodesEncoded
  constructor
  · simp [step?, advance, replaceInstructions, haltFault, idsDiffer]
  constructor
  · exact input_index_fault_rewriteAt_exact host record remainingRecords
      nodesPatternValue (indexPattern expectedId) serviceStatePattern
      (indexPattern actualId) formulaPattern provenancePattern
      (relevancePattern relevance)
      (faultPattern (.badNodeId expectedId actualId)) expectedId actualId
      recordDecoded (decodeIndex_indexPattern expectedId)
      (decodeIndex_indexPattern actualId) indexFaulted
  · refine ⟨oldNodes, ?_⟩
    constructor
    simp [haltedPattern?, outcomePattern?, nodesEncoded, faultPattern,
      halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a,
      DerivationWordMachineLanguageDef.a,
      DerivationWordMachineRelationEnv.a]

#print axioms input_index_fault_semantic_square

theorem input_relevance_fault_rewriteAt_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextIdPattern serviceStatePattern idPattern formulaPattern
      provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceFaulted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    rewriteAt (engineBasePremises (relationEnv host)) language 1
      (run (recordsCons (wordsPattern record)
        (recordsPattern remainingRecords)) nodes nextIdPattern
        DerivationCheckMachineLanguageDef.rootNone serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  rw [input_record_rewriteAt_partition host record remainingRecords nodes
    nextIdPattern serviceStatePattern idPattern formulaPattern
    provenancePattern relevancePatternValue recordDecoded]
  rw [input_index_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    expectedId actualId recordDecoded nextIdDecoded idDecoded indexAccepted]
  rw [input_relevance_fault_applyRule_exact host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    faultPatternValue expectedId actualId relevance recordDecoded
    nextIdDecoded idDecoded relevanceDecoded indexAccepted relevanceFaulted]
  rw [input_relevance_fault_excludes_later_rule host
    DerivationCheckMachineLanguageDef.inputDecisionFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    faultPatternValue expectedId actualId relevance
    (by simp [inputRelevanceSuccessSourceRules]) recordDecoded nextIdDecoded
    idDecoded relevanceDecoded indexAccepted relevanceFaulted]
  rw [input_relevance_fault_excludes_later_rule host
    DerivationCheckMachineLanguageDef.inputAcceptTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    faultPatternValue expectedId actualId relevance
    (by simp [inputRelevanceSuccessSourceRules]) recordDecoded nextIdDecoded
    idDecoded relevanceDecoded indexAccepted relevanceFaulted]
  simp

#print axioms input_relevance_fault_rewriteAt_exact

theorem input_relevance_fault_semantic_square
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (remainingInstructions : List
      (Instruction Formula Rule Evidence Provenance Obligation))
    (oldNodes : List (Node Formula))
    (id : Nat) (formula : Formula) (provenance : Provenance)
    (relevance : RelevanceWitness) (serviceState : ServiceState)
    (formulaPattern provenancePattern serviceStatePattern nodesPatternValue :
      Pattern)
    (relevanceMalformed : relevance.wellFormedFor id = false)
    (recordInstructionDecoded :
      DerivationCheckMachineBinary.decodeInstructionUsing?
          host.codecs.decoders record =
        some (.input id formula provenance relevance))
    (remainingDecoded :
      DerivationCheckMachineBinary.decodeProgramUsing?
          host.codecs.decoders remainingRecords =
        some remainingInstructions)
    (formulaEncoded : encodeFormula? host formula = some formulaPattern)
    (provenanceEncoded :
      encodeProvenance? host provenance = some provenancePattern)
    (serviceStateEncoded :
      encodeServiceState? host serviceState = some serviceStatePattern)
    (nodesEncoded : nodesPattern? host oldNodes = some nodesPatternValue) :
    let before :
        State Formula Rule Evidence Provenance Obligation ServiceState := {
      instructions := .input id formula provenance relevance ::
        remainingInstructions
      nodes := oldNodes
      nextId := id
      root? := none
      serviceState := serviceState
    }
    let failure := Fault.malformedRelevance id
    let source := run
      (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
      nodesPatternValue (indexPattern id)
      DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
    let target := halted
      (DerivationCheckMachineLanguageDef.outcomeFault (faultPattern failure))
      nodesPatternValue
    EncodesConfig host (record :: remainingRecords) (.running before) source ∧
      step? host.services (.running before) =
        some (.halted (.fault failure)) ∧
      rewriteAt (engineBasePremises (relationEnv host)) language 1 source =
        [target] ∧
      EncodesConfig host remainingRecords (.halted (.fault failure))
        target := by
  dsimp only
  have recordDecoded := decode_input_words_exact host record id formula provenance relevance
    formulaPattern provenancePattern formulaEncoded provenanceEncoded recordInstructionDecoded
  have indexAccepted := indexDecision_self id
  have relevanceFaulted := relevanceDecision_of_malformed relevanceMalformed
  constructor
  · exact record_source_encodes_running host none DerivationCheckMachineLanguageDef.rootNone record
      remainingRecords (.input id formula provenance relevance) remainingInstructions
      oldNodes id serviceState serviceStatePattern nodesPatternValue recordInstructionDecoded
      remainingDecoded rfl serviceStateEncoded nodesEncoded
  constructor
  · simp [step?, advance, replaceInstructions, haltFault,
      relevanceMalformed]
  constructor
  · exact input_relevance_fault_rewriteAt_exact host record remainingRecords
      nodesPatternValue (indexPattern id) serviceStatePattern
      (indexPattern id) formulaPattern provenancePattern
      (relevancePattern relevance) (indexPattern (id + 1))
      (faultPattern (.malformedRelevance id)) id id relevance recordDecoded
      (decodeIndex_indexPattern id) (decodeIndex_indexPattern id)
      (decodeRelevance_relevancePattern relevance) indexAccepted
      relevanceFaulted
  · refine ⟨oldNodes, ?_⟩
    constructor
    simp [haltedPattern?, outcomePattern?, nodesEncoded, faultPattern,
      halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a,
      DerivationWordMachineLanguageDef.a,
      DerivationWordMachineRelationEnv.a]

#print axioms input_relevance_fault_semantic_square

theorem input_decision_fault_rewriteAt_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextIdPattern serviceStatePattern idPattern formulaPattern
      provenancePattern relevancePatternValue advancedPattern
      faultPatternValue : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState) (provenance : Provenance)
    (formula : Formula)
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputFaulted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionFault
          faultPatternValue) :
    rewriteAt (engineBasePremises (relationEnv host)) language 1
      (run (recordsCons (wordsPattern record)
        (recordsPattern remainingRecords)) nodes nextIdPattern
        DerivationCheckMachineLanguageDef.rootNone serviceStatePattern) =
      [halted
        (DerivationCheckMachineLanguageDef.outcomeFault faultPatternValue)
        nodes] := by
  rw [input_record_rewriteAt_partition host record remainingRecords nodes
    nextIdPattern serviceStatePattern idPattern formulaPattern
    provenancePattern relevancePatternValue recordDecoded]
  rw [input_index_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    expectedId actualId recordDecoded nextIdDecoded idDecoded indexAccepted]
  rw [input_relevance_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    expectedId actualId relevance recordDecoded nextIdDecoded idDecoded
    relevanceDecoded indexAccepted relevanceAccepted]
  rw [input_decision_fault_applyRule_exact host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    faultPatternValue expectedId actualId relevance serviceState provenance
    formula recordDecoded nextIdDecoded idDecoded relevanceDecoded
    serviceStateDecoded provenanceDecoded formulaDecoded indexAccepted
    relevanceAccepted inputFaulted]
  rw [input_decision_fault_excludes_accept host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    faultPatternValue expectedId actualId relevance serviceState provenance
    formula recordDecoded nextIdDecoded idDecoded relevanceDecoded
    serviceStateDecoded provenanceDecoded formulaDecoded indexAccepted
    relevanceAccepted inputFaulted]
  simp

#print axioms input_decision_fault_rewriteAt_exact

theorem input_decision_fault_semantic_square
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (remainingInstructions : List
      (Instruction Formula Rule Evidence Provenance Obligation))
    (oldNodes : List (Node Formula))
    (id : Nat) (formula : Formula) (provenance : Provenance)
    (relevance : RelevanceWitness) (serviceState : ServiceState)
    (formulaPattern provenancePattern serviceStatePattern nodesPatternValue :
      Pattern)
    (relevanceWellFormed : relevance.wellFormedFor id = true)
    (serviceRejected :
      host.services.input serviceState provenance formula = none)
    (recordInstructionDecoded :
      DerivationCheckMachineBinary.decodeInstructionUsing?
          host.codecs.decoders record =
        some (.input id formula provenance relevance))
    (remainingDecoded :
      DerivationCheckMachineBinary.decodeProgramUsing?
          host.codecs.decoders remainingRecords =
        some remainingInstructions)
    (formulaEncoded : encodeFormula? host formula = some formulaPattern)
    (provenanceEncoded :
      encodeProvenance? host provenance = some provenancePattern)
    (serviceStateEncoded :
      encodeServiceState? host serviceState = some serviceStatePattern)
    (nodesEncoded : nodesPattern? host oldNodes = some nodesPatternValue) :
    let before :
        State Formula Rule Evidence Provenance Obligation ServiceState := {
      instructions := .input id formula provenance relevance ::
        remainingInstructions
      nodes := oldNodes
      nextId := id
      root? := none
      serviceState := serviceState
    }
    let failure := Fault.inputRejected id
    let source := run
      (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
      nodesPatternValue (indexPattern id)
      DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
    let target := halted
      (DerivationCheckMachineLanguageDef.outcomeFault (faultPattern failure))
      nodesPatternValue
    EncodesConfig host (record :: remainingRecords) (.running before) source ∧
      step? host.services (.running before) =
        some (.halted (.fault failure)) ∧
      rewriteAt (engineBasePremises (relationEnv host)) language 1 source =
        [target] ∧
      EncodesConfig host remainingRecords (.halted (.fault failure))
        target := by
  dsimp only
  have recordDecoded := decode_input_words_exact host record id formula provenance relevance
    formulaPattern provenancePattern formulaEncoded provenanceEncoded recordInstructionDecoded
  have serviceStateDecoded :=
    decodeServiceState_encodeServiceState host serviceState
      serviceStatePattern serviceStateEncoded
  have formulaDecoded :=
    decodeFormula_encodeFormula host formula formulaPattern formulaEncoded
  have provenanceDecoded :=
    decodeProvenance_encodeProvenance host provenance provenancePattern
      provenanceEncoded
  have indexAccepted := indexDecision_self id
  have relevanceAccepted := relevanceDecision_of_wellFormed relevanceWellFormed
  have inputFaulted :
      inputDecision host id serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionFault
          (faultPattern (.inputRejected id)) := by
    simp [inputDecision, serviceRejected, decisionFault,
      DerivationCheckMachineLanguageDef.decisionFault,
      DerivationCheckMachineLanguageDef.a,
      DerivationWordMachineRelationEnv.a]
  constructor
  · exact record_source_encodes_running host none DerivationCheckMachineLanguageDef.rootNone record
      remainingRecords (.input id formula provenance relevance) remainingInstructions
      oldNodes id serviceState serviceStatePattern nodesPatternValue recordInstructionDecoded
      remainingDecoded rfl serviceStateEncoded nodesEncoded
  constructor
  · simp [step?, advance, replaceInstructions, haltFault,
      relevanceWellFormed, serviceRejected]
  constructor
  · exact input_decision_fault_rewriteAt_exact host record remainingRecords
      nodesPatternValue (indexPattern id) serviceStatePattern
      (indexPattern id) formulaPattern provenancePattern
      (relevancePattern relevance) (indexPattern (id + 1))
      (faultPattern (.inputRejected id)) id id relevance serviceState
      provenance formula recordDecoded (decodeIndex_indexPattern id)
      (decodeIndex_indexPattern id)
      (decodeRelevance_relevancePattern relevance) serviceStateDecoded
      provenanceDecoded formulaDecoded indexAccepted relevanceAccepted
      inputFaulted
  · refine ⟨oldNodes, ?_⟩
    constructor
    simp [haltedPattern?, outcomePattern?, nodesEncoded, faultPattern,
      halted, DerivationCheckMachineLanguageDef.outcomeFault,
      DerivationCheckMachineLanguageDef.a,
      DerivationWordMachineLanguageDef.a,
      DerivationWordMachineRelationEnv.a]

#print axioms input_decision_fault_semantic_square

/-- For an admitted input record, the whole authored one-step relation has
exactly the accepted successor.  This strengthens positive simulation to
no-invention: no fault or transition for another instruction contributes a
second reduct. -/
theorem input_accept_rewriteAt_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextIdPattern serviceStatePattern idPattern
      formulaPattern provenancePattern relevancePatternValue advancedPattern
      nextServiceStatePattern : Pattern)
    (expectedId actualId : Nat) (relevance : RelevanceWitness)
    (serviceState : ServiceState)
    (provenance : Provenance) (formula : Formula)
    (recordDecoded :
      decodeDecision host (wordsPattern record) =
        decoded (DerivationCheckMachineLanguageDef.a "dcm:input"
          [idPattern, formulaPattern, provenancePattern,
           relevancePatternValue]))
    (nextIdDecoded : decodeIndex? nextIdPattern = some expectedId)
    (idDecoded : decodeIndex? idPattern = some actualId)
    (relevanceDecoded :
      decodeRelevance? relevancePatternValue = some relevance)
    (serviceStateDecoded :
      decodeServiceState? host serviceStatePattern = some serviceState)
    (provenanceDecoded :
      decodeProvenance? host provenancePattern = some provenance)
    (formulaDecoded : decodeFormula? host formulaPattern = some formula)
    (indexAccepted :
      indexDecision expectedId actualId =
        DerivationCheckMachineLanguageDef.a "dcm:decision-index"
          [advancedPattern])
    (relevanceAccepted :
      relevanceDecision actualId relevance =
        DerivationCheckMachineLanguageDef.a "dcm:decision-accept")
    (inputAccepted :
      inputDecision host actualId serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionState
          nextServiceStatePattern) :
    rewriteAt (engineBasePremises (relationEnv host)) language 1
      (run (recordsCons (wordsPattern record)
        (recordsPattern remainingRecords)) nodes nextIdPattern
        DerivationCheckMachineLanguageDef.rootNone serviceStatePattern) =
      [run (recordsPattern remainingRecords)
        (DerivationCheckMachineLanguageDef.nodesCons
          (DerivationCheckMachineLanguageDef.node idPattern formulaPattern
            relevancePatternValue
            (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
          nodes)
        advancedPattern DerivationCheckMachineLanguageDef.rootNone
        nextServiceStatePattern] := by
  change language.rewrites.flatMap (fun rule =>
      applyRuleUsing (engineBasePremises (relationEnv host)) language
        (fun _ => []) rule
        (run (recordsCons (wordsPattern record)
          (recordsPattern remainingRecords)) nodes nextIdPattern
          DerivationCheckMachineLanguageDef.rootNone
          serviceStatePattern)) = _
  rw [show language.rewrites = transitions by rfl]
  simp only [transitions, liftedTransitions_eq_admitted_map,
    DerivationCheckMachineLanguageDef.transitions,
    List.map_attach_eq_pmap, List.pmap, List.flatMap_cons, List.flatMap_nil]
  rw [malformed_record_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
    (DerivationCheckMachineLanguageDef.a "dcm:input"
      [idPattern, formulaPattern, provenancePattern, relevancePatternValue])
    recordDecoded]
  rw [missing_finish_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern]
  rw [input_index_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    expectedId actualId recordDecoded nextIdDecoded idDecoded indexAccepted]
  rw [input_relevance_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    expectedId actualId relevance recordDecoded nextIdDecoded idDecoded
    relevanceDecoded indexAccepted relevanceAccepted]
  rw [input_decision_fault_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue advancedPattern
    nextServiceStatePattern expectedId actualId relevance serviceState
    provenance formula recordDecoded nextIdDecoded idDecoded relevanceDecoded
    serviceStateDecoded provenanceDecoded formulaDecoded indexAccepted
    relevanceAccepted inputAccepted]
  rw [input_accept_applyRule_exact host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern
    relevancePatternValue advancedPattern nextServiceStatePattern expectedId
    actualId relevance serviceState provenance formula recordDecoded
    nextIdDecoded idDecoded relevanceDecoded serviceStateDecoded
    provenanceDecoded formulaDecoded indexAccepted relevanceAccepted
    inputAccepted]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.inferIndexFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.inferRelevanceFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.inferParentFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.inferRuleFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.inferAcceptTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.dropFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [generic_non_input_lifted_rule_empty host
    DerivationCheckMachineLanguageDef.dropAcceptTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    DerivationCheckMachineLanguageDef.rootNone serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue
    (by simp [genericNonInputSourceRules]) recordDecoded]
  rw [duplicate_root_on_root_none_applyRule_empty host (wordsPattern record)
    (recordsPattern remainingRecords) nodes nextIdPattern serviceStatePattern]
  rw [root_rules_on_input_record_empty host
    DerivationCheckMachineLanguageDef.rootFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    serviceStatePattern idPattern formulaPattern provenancePattern
    relevancePatternValue (by simp) recordDecoded]
  rw [root_rules_on_input_record_empty host
    DerivationCheckMachineLanguageDef.rootAcceptTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    serviceStatePattern idPattern formulaPattern provenancePattern
    relevancePatternValue (by simp) recordDecoded]
  rw [finish_shape_rules_on_input_record_empty host
    DerivationCheckMachineLanguageDef.finishTrailingTransition record
    remainingRecords nodes nextIdPattern serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue (by simp)
    recordDecoded]
  rw [finish_shape_rules_on_input_record_empty host
    DerivationCheckMachineLanguageDef.finishMissingRootTransition record
    remainingRecords nodes nextIdPattern serviceStatePattern idPattern
    formulaPattern provenancePattern relevancePatternValue (by simp)
    recordDecoded]
  rw [finish_root_some_rules_on_root_none_empty host
    DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    serviceStatePattern (by simp)]
  rw [finish_root_some_rules_on_root_none_empty host
    DerivationCheckMachineLanguageDef.finishRootFaultTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    serviceStatePattern (by simp)]
  rw [finish_root_some_rules_on_root_none_empty host
    DerivationCheckMachineLanguageDef.finishVerifiedTransition
    (wordsPattern record) (recordsPattern remainingRecords) nodes nextIdPattern
    serviceStatePattern (by simp)]
  simp

#print axioms input_accept_rewriteAt_exact

/-- One accepted input record forms an exact operational square.  The compact
word stream decodes to the semantic instruction stream, the semantic machine
and the authored word-machine presentation take their respective steps, the
authored relation has exactly one reduct, and that reduct encodes the resulting
semantic state.  No fixture-specific evaluator normalization is involved. -/
theorem input_accept_semantic_square
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (remainingInstructions : List
      (Instruction Formula Rule Evidence Provenance Obligation))
    (oldNodes : List (Node Formula))
    (id : Nat) (formula : Formula) (provenance : Provenance)
    (relevance : RelevanceWitness)
    (serviceState nextServiceState : ServiceState)
    (formulaPattern provenancePattern serviceStatePattern
      nextServiceStatePattern nodesPatternValue : Pattern)
    (recordInstructionDecoded :
      DerivationCheckMachineBinary.decodeInstructionUsing?
          host.codecs.decoders record =
        some (.input id formula provenance relevance))
    (remainingDecoded :
      DerivationCheckMachineBinary.decodeProgramUsing?
          host.codecs.decoders remainingRecords =
        some remainingInstructions)
    (formulaEncoded : encodeFormula? host formula = some formulaPattern)
    (provenanceEncoded :
      encodeProvenance? host provenance = some provenancePattern)
    (serviceStateEncoded :
      encodeServiceState? host serviceState = some serviceStatePattern)
    (nextServiceStateEncoded :
      encodeServiceState? host nextServiceState =
        some nextServiceStatePattern)
    (nodesEncoded : nodesPattern? host oldNodes = some nodesPatternValue)
    (relevanceWellFormed : relevance.wellFormedFor id = true)
    (serviceAccepted :
      host.services.input serviceState provenance formula =
        some nextServiceState) :
    let before :
        State Formula Rule Evidence Provenance Obligation ServiceState := {
      instructions := .input id formula provenance relevance ::
        remainingInstructions
      nodes := oldNodes
      nextId := id
      root? := none
      serviceState := serviceState
    }
    let after :
        State Formula Rule Evidence Provenance Obligation ServiceState := {
      instructions := remainingInstructions
      nodes := { id, formula, relevance } :: oldNodes
      nextId := id + 1
      root? := none
      serviceState := nextServiceState
    }
    let source := run
      (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
      nodesPatternValue (indexPattern id)
      DerivationCheckMachineLanguageDef.rootNone serviceStatePattern
    let target := run (recordsPattern remainingRecords)
      (DerivationCheckMachineLanguageDef.nodesCons
        (DerivationCheckMachineLanguageDef.node (indexPattern id)
          formulaPattern (relevancePattern relevance)
          (DerivationCheckMachineLanguageDef.a "dcm:unlinked"))
        nodesPatternValue)
      (indexPattern (id + 1)) DerivationCheckMachineLanguageDef.rootNone
      nextServiceStatePattern
    EncodesConfig host (record :: remainingRecords) (.running before) source ∧
      step? host.services (.running before) = some (.running after) ∧
      rewriteAt (engineBasePremises (relationEnv host)) language 1 source =
        [target] ∧
      EncodesConfig host remainingRecords (.running after) target := by
  dsimp only
  have recordDecoded := decode_input_words_exact host record id formula provenance relevance
    formulaPattern provenancePattern formulaEncoded provenanceEncoded recordInstructionDecoded
  have serviceStateDecoded :=
    decodeServiceState_encodeServiceState host serviceState
      serviceStatePattern serviceStateEncoded
  have formulaDecoded :=
    decodeFormula_encodeFormula host formula formulaPattern formulaEncoded
  have provenanceDecoded :=
    decodeProvenance_encodeProvenance host provenance provenancePattern
      provenanceEncoded
  have indexAccepted := indexDecision_self id
  have relevanceAccepted := relevanceDecision_of_wellFormed relevanceWellFormed
  have inputAccepted :
      inputDecision host id serviceState provenance formula =
        DerivationCheckMachineLanguageDef.decisionState
          nextServiceStatePattern := by
    simp [inputDecision, serviceAccepted, nextServiceStateEncoded,
      DerivationCheckMachineLanguageDef.decisionState,
      DerivationCheckMachineLanguageDef.a,
      DerivationWordMachineRelationEnv.a]
  constructor
  · exact record_source_encodes_running host none DerivationCheckMachineLanguageDef.rootNone record
      remainingRecords (.input id formula provenance relevance) remainingInstructions
      oldNodes id serviceState serviceStatePattern nodesPatternValue recordInstructionDecoded
      remainingDecoded rfl serviceStateEncoded nodesEncoded
  constructor
  · simp [step?, advance, replaceInstructions, relevanceWellFormed,
      serviceAccepted]
  constructor
  · exact input_accept_rewriteAt_exact host record remainingRecords
      nodesPatternValue (indexPattern id) serviceStatePattern
      (indexPattern id) formulaPattern provenancePattern
      (relevancePattern relevance) (indexPattern (id + 1))
      nextServiceStatePattern id id relevance serviceState provenance formula
      recordDecoded (decodeIndex_indexPattern id) (decodeIndex_indexPattern id)
      (decodeRelevance_relevancePattern relevance) serviceStateDecoded
      provenanceDecoded formulaDecoded indexAccepted relevanceAccepted
      inputAccepted
  · constructor
    · exact remainingDecoded
    · simp [runningPattern?, nodesPattern?, nodePattern?, formulaEncoded,
        nodesEncoded, nextServiceStateEncoded, rootPattern?, linkPattern,
        DerivationCheckMachineLanguageDef.nodesCons,
        DerivationCheckMachineLanguageDef.node,
        DerivationCheckMachineLanguageDef.a,
        DerivationWordMachineRelationEnv.a]

#print axioms input_accept_semantic_square

/-- Halted terms have no authored successor.  This is structural: every
transition is rooted at `dwm:run`, so no relation query or calculus service is
consulted. -/
theorem halted_rewriteAt_exact
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (outcome nodes : Pattern) :
    rewriteAt (engineBasePremises (relationEnv host)) language 1
      (halted outcome nodes) = [] := by
  change language.rewrites.flatMap (fun rule =>
      applyRuleUsing (engineBasePremises (relationEnv host)) language
        (fun _ => []) rule (halted outcome nodes)) = []
  rw [show language.rewrites = transitions by rfl]
  simp [transitions, liftedTransitions_eq_admitted_map,
    DerivationCheckMachineLanguageDef.transitions, applyRuleUsing,
    malformedRecordTransition, liftRewrite, liftLeft, liftPattern,
    DerivationCheckMachineLanguageDef.missingFinishTransition,
    DerivationCheckMachineLanguageDef.inputIndexFaultTransition,
    DerivationCheckMachineLanguageDef.inputRelevanceFaultTransition,
    DerivationCheckMachineLanguageDef.inputDecisionFaultTransition,
    DerivationCheckMachineLanguageDef.inputAcceptTransition,
    DerivationCheckMachineLanguageDef.inferIndexFaultTransition,
    DerivationCheckMachineLanguageDef.inferRelevanceFaultTransition,
    DerivationCheckMachineLanguageDef.inferParentFaultTransition,
    DerivationCheckMachineLanguageDef.inferRuleFaultTransition,
    DerivationCheckMachineLanguageDef.inferAcceptTransition,
    DerivationCheckMachineLanguageDef.dropFaultTransition,
    DerivationCheckMachineLanguageDef.dropAcceptTransition,
    DerivationCheckMachineLanguageDef.duplicateRootTransition,
    DerivationCheckMachineLanguageDef.rootFaultTransition,
    DerivationCheckMachineLanguageDef.rootAcceptTransition,
    DerivationCheckMachineLanguageDef.finishTrailingTransition,
    DerivationCheckMachineLanguageDef.finishMissingRootTransition,
    DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
    DerivationCheckMachineLanguageDef.finishRootFaultTransition,
    DerivationCheckMachineLanguageDef.finishVerifiedTransition,
    DerivationCheckMachineLanguageDef.run,
    DerivationCheckMachineLanguageDef.instructionsNil,
    DerivationCheckMachineLanguageDef.instructionsCons,
    DerivationCheckMachineLanguageDef.rootNone,
    DerivationCheckMachineLanguageDef.rootSome,
    DerivationCheckMachineLanguageDef.a,
    DerivationCheckMachineLanguageDef.v,
    run, halted, recordsNil, recordsCons,
    DerivationWordMachineLanguageDef.a, v, matchPattern]

#print axioms halted_rewriteAt_exact

end Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation
