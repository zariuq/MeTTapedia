import Mettapedia.Languages.HOLLight.SourceProfile
import Mettapedia.Languages.HOLLight.SourceProfileModels
import Mettapedia.Languages.HOLLight.RecursiveSpaceSourceReadback
import Mettapedia.Languages.HOLLight.IndexedFamilyModels
import Mettapedia.Languages.HOLLight.IndexedConstructorDefinitions
import Mettapedia.Languages.HOLLight.RegisteredReplayComposition
import Mettapedia.Languages.HOLLight.RecursiveSpaceTypeInstantiation
import Mettapedia.Languages.HOLLight.IndexedConstructorGuardSource
import Mettapedia.Languages.HOLLight.VectorContainerGuardInterpretation

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Lean
open Mettapedia.Logic
open DefinitionAdapters SignatureFormation ProofExecution ExportReplay

/-!
# Indexed HOL source export qualification

This untrusted source adapter expands numbered type and term nodes into the
existing source syntax. Every proof and definition is checked by the registered
HOL receiver. A separately supplied source profile fixes the primitive basis
and permitted axioms; the proof document cannot extend that policy.

The partial functions decode finite input graphs and reject non-earlier syntax
edges. They add no theorem or checker authority. Successful runs qualify the
selected inputs and receiver artifact, with no implementation-refinement claim.
-/
namespace IndexedHOLExport

structure Input where
  types : Array Json
  terms : Array Json
  events : Array Json

structure Reading where
  input : Input
  types : Array (Option Ty)
  terms : Array (Option SourceTerm)
  registered : ExportReplay.State
  symbols : ExportCodec.Symbols
  sourceConclusions : Std.TreeMap Nat SourceTerm := {}
  axioms : List Sequent := []
  refusalChecks : Nat := 0

abbrev Read := StateT Reading (Except String)

def fail {A : Type} (message : String) : Read A := throw message

def jsonNat (value : Json) : Read Nat :=
  match value.getNat? with
  | .ok value => pure value
  | .error error => fail error

def jsonText (value : Json) : Read String :=
  match value.getStr? with
  | .ok value => pure value
  | .error error => fail error

def jsonArray (value : Json) : Read (Array Json) :=
  match value.getArr? with
  | .ok value => pure value
  | .error error => fail error

def field (value : Json) (key : String) : Read Json :=
  match value.getObjVal? key with
  | .ok value => pure value
  | .error error => fail error

def arrayAt (values : Array Json) (index : Nat) : Read Json :=
  match values[index]? with
  | some value => pure value
  | none => fail s!"missing array position {index}"

def option {A : Type} (value : Option A) (message : String) : Read A :=
  match value with
  | some value => pure value
  | none => fail message

partial def sourceType (index : Nat) : Read Ty := do
  let state ← get
  if let some cached := state.types[index]?.join then return cached
  let row ← jsonArray (← option state.input.types[index]? s!"missing type {index}")
  let tag ← jsonText (← arrayAt row 0)
  let name ← jsonText (← arrayAt row 1)
  let type ← if tag == "var" then pure (Ty.var (Name.global name)) else do
    unless tag == "op" do fail s!"bad type tag {tag}"
    let operator ← option (List.lookup name state.symbols.operators) s!"unregistered type {name}"
    let arguments ← jsonArray (← arrayAt row 2)
    let arguments ← arguments.toList.mapM fun argument => do
      let child ← jsonNat argument
      unless child < index do fail s!"non-earlier type edge {index}->{child}"
      sourceType child
    pure (.op operator arguments)
  modify fun (state : Reading) => { state with types := state.types.set! index (some type) }
  return type

partial def sourceTerm (index : Nat) : Read SourceTerm := do
  let state ← get
  if let some cached := state.terms[index]?.join then return cached
  let row ← jsonArray (← option state.input.terms[index]? s!"missing term {index}")
  let tag ← jsonText (← arrayAt row 0)
  let term ← match tag with
    | "var" | "const" => do
      let name ← jsonText (← arrayAt row 1)
      let type ← sourceType (← jsonNat (← arrayAt row 2))
      if tag == "var" then pure (.var (Name.global name) type) else do
        let constant ← option (List.lookup name state.symbols.constants) s!"unregistered constant {name}"
        pure (.const constant type)
    | "app" => do
      let left ← jsonNat (← arrayAt row 1)
      let right ← jsonNat (← arrayAt row 2)
      unless left < index && right < index do fail s!"non-earlier application edge {index}"
      return .app (← sourceTerm left) (← sourceTerm right)
    | "abs" => do
      let binder ← jsonNat (← arrayAt row 1)
      let body ← jsonNat (← arrayAt row 2)
      unless binder < index && body < index do fail s!"non-earlier abstraction edge {index}"
      match ← sourceTerm binder with
      | .var name type => return .abs name type (← sourceTerm body)
      | _ => fail s!"non-variable binder arrayAt {index}"
    | _ => fail s!"bad term tag {tag}"
  modify fun (state : Reading) => { state with terms := state.terms.set! index (some term) }
  return term

def canonical (index : Nat) : Read CanonicalTerm := do
  option (← sourceTerm index).check s!"ill-typed term {index}"

def checked (index : Nat) : Read CheckedSourceTerm := do
  option (ExportReplay.checkedSource? (← sourceTerm index)) s!"ill-typed source {index}"

def claim (value : Json) : Read (Nat × Sequent × SourceTerm) := do
  let id ← jsonNat (← field value "id")
  let hypotheses ← jsonArray (← field value "hypotheses")
  let hypotheses ← hypotheses.toList.mapM fun item => do canonical (← jsonNat item)
  let conclusionId ← jsonNat (← field value "conclusion")
  let source ← sourceTerm conclusionId
  let conclusion ← canonical conclusionId
  let sequent ← option (Sequent.ofObjectTerms? hypotheses conclusion) s!"non-Boolean claim {id}"
  return (id,sequent,source)

def parent (source : Nat) : Read (Nat × Theorem) := do
  let state ← get
  let address ← option state.registered.addresses[source]? s!"missing parent {source}"
  let fact ← option state.registered.registered.cache[address]? s!"missing cached parent {source}"
  return (address,fact)

def finitePolicy (allowed : List Sequent) : AxiomPolicy := fun sequent => sequent ∈ allowed
instance (allowed : List Sequent) : DecidablePred (finitePolicy allowed) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ allowed))

def receiveEvent (source : Json) : Read Unit := do
  let rule ← jsonText (← field source "rule")
  let serial ← jsonNat (← field source "event")
  let payload ← jsonArray (← field source "payload")
  let parents ← jsonArray (← field source "parents")
  let sourceParents ← parents.toList.mapM jsonNat
  let inputs ← sourceParents.mapM parent
  let witnesses := ExportReplay.instanceCertificates (← get).registered.registered.context.signature
  let outputs ← jsonArray (← field source "outputs")
  let origin := ("indexed-hol-source-export",serial)
  if rule == "TYPE_DECLARATION" then
    let name ← jsonText (← arrayAt payload 0)
    let arity ← jsonNat (← arrayAt payload 1)
    let context := (← get).registered.registered.context
    let operator : TypeOp := .mk (sourceOperatorName (Name.global name)) .undefined
    unless context.signature.typeOperators operator == some arity do
      fail s!"primitive type is outside selected basis: {name}"
    unless outputs.isEmpty && sourceParents.isEmpty do fail "primitive declaration has proof outputs or parents"
  else if rule == "CONSTANT_DECLARATION" then
    let name ← jsonText (← arrayAt payload 0)
    let type ← sourceType (← jsonNat (← arrayAt payload 1))
    let context := (← get).registered.registered.context
    let constant : Const := .mk (Name.global name) .undefined
    unless ((context.signature.constants constant).map (fun schema => schema.same type)).getD false do
      fail s!"primitive constant is outside selected basis: {name}"
    unless outputs.isEmpty && sourceParents.isEmpty do fail "primitive declaration has proof outputs or parents"
  else if rule == "DEFINITION" then
    let equation ← sourceTerm (← jsonNat (← arrayAt payload 0))
    let (name, body) ← match equation with
      | .app (.app (.const constant _) (.var name _)) body =>
        if constant.same Const.equality then pure (name,body) else fail "definition head is not equality"
      | _ => fail "malformed definition equation"
    let state ← get
    let defined ← option (admitConstantInTheory state.registered.registered.context witnesses name body)
      s!"constant admission refused at {serial}"
    modify fun (state : Reading) => { state with symbols := { state.symbols with
      constants := (name.component,defined.output.constant) :: state.symbols.constants } }
    let claims ← outputs.toList.mapM claim
    let event : Event := ⟨claims.map (·.1), [],
      .constant origin name body (ExportReplay.instanceCertificates defined.context.signature),
      claims.map (·.2.1)⟩
    let state ← get
    let after ← option (ExportReplay.apply (finitePolicy state.axioms) state.registered event)
      s!"registered definition replay refused at {serial}"
    modify fun _ => { state with
      registered := after
      sourceConclusions := ExportCodec.addConclusions state.sourceConclusions event.sourceIds (claims.map (·.2.2)) }
  else if rule == "TYPE_DEFINITION" then
    let state ← get
    let (address,existence) ← option inputs.head? "missing type existence parent"
    let parentId ← option sourceParents.head? "missing type existence address"
    let existenceSource ← option state.sourceConclusions[parentId]? "missing existence source"
    let predicate ← match existenceSource with
      | .app predicate _ => pure predicate
      | _ => fail "existence source is not an application"
    let typeName ← jsonText (← arrayAt payload 0)
    let absName ← jsonText (← arrayAt payload 1)
    let repName ← jsonText (← arrayAt payload 2)
    let request : TypeOperatorDefinitionRequest :=
      ⟨sourceOperatorName (Name.global typeName), Name.global absName, Name.global repName,
       sortedParameters predicate, predicate, existence⟩
    let defined ← option (admitSourceTypeInTheory state.registered.registered.context witnesses request)
      s!"type admission refused at {serial}: {typeName}"
    modify fun (state : Reading) => { state with symbols :=
      ⟨(typeName,defined.core.output.typeOperator) :: state.symbols.operators,
       (absName,defined.core.output.abstractionConstant) ::
       (repName,defined.core.output.representationConstant) :: state.symbols.constants⟩ }
    let claims ← outputs.toList.mapM claim
    let event : Event := ⟨claims.map (·.1), sourceParents,
      .typeDefinition origin request address (ExportReplay.instanceCertificates defined.context.signature),
      claims.map (·.2.1)⟩
    let state ← get
    let wrongClaim : Sequent := ⟨∅,CanonicalTerm.free ⟨Name.global "forged_type_definition_conclusion",Ty.bool⟩⟩
    let changedClaim : Event := { event with claims := wrongClaim :: event.claims.drop 1 }
    unless (ExportReplay.apply (finitePolicy state.axioms) state.registered changedClaim).isNone do
      fail s!"forged type conclusion accepted: {typeName}"
    let missingParent : Event := { event with sourceParents := [] }
    unless (ExportReplay.apply (finitePolicy state.axioms) state.registered missingParent).isNone do
      fail s!"missing type existence parent accepted: {typeName}"
    let after ← option (ExportReplay.apply (finitePolicy state.axioms) state.registered event)
      s!"registered type replay refused at {serial}: {typeName}"
    unless (admitSourceTypeInTheory after.registered.context
        (ExportReplay.instanceCertificates after.registered.context.signature) request).isNone do
      fail s!"repeated type declaration accepted: {typeName}"
    modify fun _ => { state with
      refusalChecks := state.refusalChecks + 3
      registered := after
      sourceConclusions := ExportCodec.addConclusions state.sourceConclusions event.sourceIds (claims.map (·.2.2)) }
  else
    let request ← match rule with
      | "REFL" => pure (.inference (.refl (← canonical (← jsonNat (← arrayAt payload 0)))))
      | "BETA" => pure (.inference (.beta (← checked (← jsonNat (← arrayAt payload 0)))))
      | "ASSUME" => pure (.inference (.assume (← canonical (← jsonNat (← arrayAt payload 0)))))
      | "TRANS" | "MK_COMB" | "EQ_MP" | "DEDUCT_ANTISYM_RULE" => do
        let first ← option inputs[0]? "missing left premise"
        let second ← option inputs[1]? "missing right premise"
        let inference := if rule == "TRANS" then InferenceRequest.trans first.2 second.2
          else if rule == "MK_COMB" then .mkComb first.2 second.2
          else if rule == "EQ_MP" then .eqMp first.2 second.2
          else .deductAntisym first.2 second.2
        pure (.inference inference)
      | "ABS" => do
        let premise ← option inputs.head? "missing abstraction premise"
        match ← sourceTerm (← jsonNat (← arrayAt payload 0)) with
        | .var name type => pure (.inference (.abs ⟨name,type⟩ premise.2))
        | _ => fail "bad abstraction binder"
      | "INST_TYPE" => do
        let premise ← option inputs.head? "missing type substitution premise"
        let entries ← payload.toList.mapM fun entry => do
          let row ← jsonArray entry
          pure (← sourceType (← jsonNat (← arrayAt row 0)), ← sourceType (← jsonNat (← arrayAt row 1)))
        pure (.inference (.instType entries premise.2))
      | "INST" => do
        let premise ← option inputs.head? "missing term substitution premise"
        let entries ← payload.toList.mapM fun entry => do
          let row ← jsonArray entry
          pure (← checked (← jsonNat (← arrayAt row 0)), ← sourceTerm (← jsonNat (← arrayAt row 1)))
        pure (.inference (.inst entries premise.2))
      | "AXIOM" => do
        let conclusion ← canonical (← jsonNat (← arrayAt payload 0))
        let sequent : Sequent := ⟨∅,conclusion⟩
        pure (RuleRequest.axiom sequent)
      | _ => fail s!"unsupported event {rule} at {serial}"
    let state ← get
    let actual ← option (request.check (finitePolicy state.axioms)) s!"primitive check refused {rule} at {serial}"
    let claims ← outputs.toList.mapM claim
    let node : Receipt := ⟨actual,request,inputs.map (·.1),origin⟩
    let event : Event := ⟨claims.map (·.1),sourceParents,.proof node witnesses,claims.map (·.2.1)⟩
    let state ← get
    let after ← option (ExportReplay.apply (finitePolicy state.axioms) state.registered event)
      s!"registered replay refused {rule} at {serial}"
    modify fun _ => { state with
      registered := after
      sourceConclusions := ExportCodec.addConclusions state.sourceConclusions event.sourceIds (claims.map (·.2.2)) }

end IndexedHOLExport

open IndexedHOLExport

def carrierIndices (state : Reading) (path : String) : IO RecursiveSpaceSourceReadback.CacheIndices := do
  let json ← match Json.parse (← IO.FS.readFile path) with
    | .ok json => pure json
    | .error error => throw (IO.userError error)
  let address (key : String) : IO Nat := do
    let id ← match (json.getObjVal? key).bind Json.getNat? with
      | .ok id => pure id
      | .error error => throw (IO.userError error)
    match state.registered.addresses[id]? with
    | some index => pure index
    | none => throw (IO.userError s!"carrier root {key}, source {id}, is absent")
  return ⟨
    ← address "successorSeparation", ← address "successorInjective", ← address "naturalInduction",
    ← address "constructorSeparation", ← address "constructorInjective", ← address "recursiveInduction"⟩

def qualifyCarrierReadings (state : Reading) (commands : List Registered.Command) (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked) (path : String) : IO Unit := do
  let indices ← carrierIndices state path
  let operations ← match RecursiveSpaceSourceReadback.operations? state.symbols with
    | some operations => pure operations
    | none => throw (IO.userError "source carrier operation table is incomplete")
  let views := [
    ("NOT_SUC",indices.successorSeparation,operations.natural.successorSeparation),
    ("SUC_INJ",indices.successorInjective,operations.natural.successorInjective),
    ("num_INDUCTION",indices.naturalInduction,operations.natural.induction),
    ("CONSTR_BOT",indices.constructorSeparation,operations.recursive.constructorSeparation),
    ("CONSTR_INJ",indices.constructorInjective,operations.recursive.constructorInjective),
    ("CONSTR_IND",indices.recursiveInduction,operations.recursive.induction)]
  for (name,index,formula) in views do
    unless (ExactFormulaReadback.read? checked index formula).isSome do
      throw (IO.userError s!"exact source reading refused for {name} at cache {index}")
    IO.println s!"carrier reading: {name}; cache {index}; exact registered formula"
  unless (RecursiveSpaceSourceReadback.read? operations checked indices).isSome do
    throw (IO.userError "combined carrier readings refused")
  let roots ← match IndexedFamilyModels.receive? operations commands checked accepted indices with
    | some roots => pure roots
    | none => throw (IO.userError "indexed-family source input refused")
  IO.println s!"indexed-family input: checked roots; payload parameter {roots.parameter.component}"
  let refuse (label : String) (accepted : Bool) : IO Unit :=
    if accepted then throw (IO.userError s!"carrier negative control accepted: {label}")
    else IO.println s!"carrier refusal: {label}"
  refuse "wrong induction cache entry" (RecursiveSpaceSourceReadback.read? operations checked
    {indices with naturalInduction := indices.constructorSeparation}).isSome
  refuse "missing cache entry" (RecursiveSpaceSourceReadback.read? operations checked
    {indices with recursiveInduction := checked.cache.size}).isSome
  refuse "changed payload type" (RecursiveSpaceSourceReadback.read?
    {operations with payload := .var (Name.global "B")} checked indices).isSome
  refuse "same-name numeral with changed declaration identity" (RecursiveSpaceSourceReadback.read?
    {operations with numeral := .mk (Name.global "NUMERAL") .undefined} checked indices).isSome
  refuse "same-name successor with changed declaration identity" (RecursiveSpaceSourceReadback.read?
    {operations with successor := .mk (Name.global "SUC") .undefined} checked indices).isSome
  refuse "same-name bottom with changed declaration identity" (RecursiveSpaceSourceReadback.read?
    {operations with bottom := .mk (Name.global "BOTTOM") .undefined} checked indices).isSome
  refuse "same-name constructor with changed declaration identity" (RecursiveSpaceSourceReadback.read?
    {operations with construct := .mk (Name.global "CONSTR") .undefined} checked indices).isSome
  let bareZero := {operations.natural with zero := (.const (.constant operations.zero operations.number rfl))}
  refuse "erased numeral wrapper" (ExactFormulaReadback.read? checked indices.successorSeparation
    bareZero.successorSeparation).isSome
  IO.println "carrier contract: 6 exact cached root readings; 8 separating refusals; source replay correspondence applicable"

def encodedName (name : Mettapedia.Languages.OpenTheory.Name) : Json :=
  toJson [toJson name.namespaceComponents, toJson name.component]

partial def encodedType : Ty → Json
  | .var name => toJson [toJson "var", encodedName name]
  | .op (.mk name _) arguments =>
      toJson [toJson "op", encodedName name, toJson (arguments.map encodedType)]

def encodedSource : SourceTerm → Json
  | .var name type => toJson [toJson "var", encodedName name, encodedType type]
  | .const (.mk name _) type => toJson [toJson "const", encodedName name, encodedType type]
  | .app function argument => toJson [toJson "app", encodedSource function, encodedSource argument]
  | .abs name type body => toJson [toJson "abs", encodedName name, encodedType type, encodedSource body]

def encodedTypeInstanceFacts (state : Reading) (before after : Registered.State)
    (indices : RecursiveSpaceSourceReadback.CacheIndices) : IO (Array Json) := do
  let labels := ["NOT_SUC", "SUC_INJ", "num_INDUCTION", "CONSTR_BOT", "CONSTR_INJ", "CONSTR_IND"]
  let sources := [indices.successorSeparation, indices.successorInjective, indices.naturalInduction,
    indices.constructorSeparation, indices.constructorInjective, indices.recursiveInduction]
  let mut facts : Array Json := #[]
  for ((label, parent), ordinal) in (labels.zip sources).zipIdx do
    let index := before.cache.size + ordinal
    let some output := after.cache[index]? | throw (IO.userError "missing instantiated root")
    let some input := before.cache[parent]? | throw (IO.userError "missing original root")
    unless output.sequent.hyp.card == 0 && output.axioms == input.axioms do
      throw (IO.userError "instantiation changed the root assumptions")
    let mut axiomMask := 0
    for (commitment, bit) in state.axioms.zipIdx do
      if commitment ∈ output.axioms then axiomMask := axiomMask + 2 ^ bit
    unless output.axioms.card == (state.axioms.filter fun commitment => commitment ∈ output.axioms).length do
      throw (IO.userError "unlisted instantiated-root dependency")
    facts := facts.push (Json.mkObj [
      ("name", toJson label), ("parent", toJson parent), ("index", toJson index),
      ("conclusion", encodedSource (PrimitiveTransport.checkedSource output.sequent.concl).source),
      ("hypotheses", toJson ([] : List Json)), ("axiomMask", toJson axiomMask)])
  return facts

def qualifyFunctionPayload (state : Reading) (commands : List Registered.Command)
    (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked)
    (carrierRoots path : String) : IO Unit := do
  let indices ← carrierIndices state carrierRoots
  let operations ← match RecursiveSpaceSourceReadback.operations? state.symbols with
    | some operations => pure operations
    | none => throw (IO.userError "function payload requires source operations")
  let payload := RecursiveSpaceTypeInstantiation.constructorPayload
    [[], [operations.number, operations.payload]]
  let entries := [(Name.global "A", payload)]
  let result ← match RecursiveSpaceTypeInstantiation.instantiate?
      SourceProfileModels.policy checked operations indices entries with
    | some result => pure result
    | none => throw (IO.userError "function-payload root instantiation refused")
  let instantiated := RecursiveSpaceTypeInstantiation.Operations.instantiate operations
    (RecursiveSpaceTypeInstantiation.effectiveTypes entries)
  unless instantiated.payload.same payload && result.after.cache.size == checked.cache.size + 6 &&
      result.commands.length == 6 do
    throw (IO.userError "function-payload instantiation changed its interface")
  have extendedAccepted := result.full_replay _ commands accepted
  unless (IndexedFamilyModels.receive? instantiated (commands ++ result.commands)
      result.after extendedAccepted result.indices).isNone do
    throw (IO.userError "variable-only payload adapter accepted a function payload")
  let facts ← encodedTypeInstanceFacts state checked result.after indices
  let refuse (label : String) (sourceIndices : RecursiveSpaceSourceReadback.CacheIndices)
      (ops : RecursiveSpaceSourceReadback.Operations)
      (maplets : List (Mettapedia.Languages.OpenTheory.Name × Ty)) : IO Unit := do
    unless (RecursiveSpaceTypeInstantiation.instantiate?
        SourceProfileModels.policy checked ops sourceIndices maplets).isNone do
      throw (IO.userError s!"function-payload negative control accepted: {label}")
    IO.println s!"function-payload refusal: {label}"
  refuse "missing cache entry" {indices with recursiveInduction := checked.cache.size} operations entries
  refuse "wrong induction root" {indices with naturalInduction := indices.constructorSeparation} operations entries
  refuse "changed constructor identity" indices
    {operations with construct := .mk (Name.global "CONSTR") .undefined} entries
  refuse "unused undeclared replacement type" indices operations
    (entries ++ [(Name.global "Unused", .op (.mk (Name.global "undeclaredPayloadType") .undefined) [])])
  IO.FS.writeFile path (Json.mkObj [
    ("signature", toJson ([[], [encodedType operations.number, encodedType operations.payload]] : List (List Json))),
    ("payload", encodedType payload), ("space", encodedType instantiated.space),
    ("entries", toJson (entries.map fun (name, type) => toJson [encodedName name, encodedType type])),
    ("facts", .arr facts), ("beforeCache", toJson checked.cache.size),
    ("afterCache", toJson result.after.cache.size),
    ("modelCommandCount", toJson (commands.length + result.commands.length)),
    ("refusals", toJson (5 : Nat)), ("exactReadings", toJson true),
    ("assumptionsPreserved", toJson true)]).pretty
  IO.println "function payload: six registered type instances; exact formula readings; assumptions preserved; five refusals"

def qualifyConstructorDefinitions (state : Reading) (commands : List Registered.Command)
    (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked)
    (carrierRoots path : String) : IO Unit := do
  let operations ← match RecursiveSpaceSourceReadback.operations? state.symbols with
    | some operations => pure operations
    | none => throw (IO.userError "constructor indices require the source operation table")
  let resultBody := IndexedConstructorDefinitions.vectorResultSource
    operations.number.toHOL operations.payload.toHOL operations.natural.successor
  let childBody := IndexedConstructorDefinitions.vectorChildSource
    operations.number.toHOL operations.payload.toHOL
  let resultName := Name.global "indexedVectorResultIndex"
  let childName := Name.global "indexedVectorChildIndex"
  let expected := Ty.function operations.number (Ty.function operations.payload operations.number)
  let mut current := checked
  let mut definitions : Array Json := #[]
  let mut additions : List Registered.Command := []
  for (name, body) in [(resultName, resultBody), (childName, childBody)] do
    unless (body.inferType.map (fun actual => actual.same expected)).getD false do
      throw (IO.userError s!"generated constructor index has a wrong source type: {name.component}")
    let after ← match IndexedConstructorDefinitions.define? SourceProfileModels.policy current
        ("constructor-index-definition", definitions.size) name body with
      | some after => pure after
      | none => throw (IO.userError s!"source definition refused: {name.component}")
    unless after.cache.size == current.cache.size + 1 do
      throw (IO.userError "constant definition did not append exactly one theorem")
    let output ← match after.cache[after.cache.size - 1]? with
      | some output => pure output
      | none => throw (IO.userError "missing generated definition equation")
    unless output.axioms.card == 0 && output.sequent.hyp.card == 0 do
      throw (IO.userError "generated definition acquired assumptions")
    unless (IndexedConstructorDefinitions.define? SourceProfileModels.policy after
        ("constructor-index-repeated", 0) name body).isNone do
      throw (IO.userError "repeated constructor-index name accepted")
    definitions := definitions.push (Json.mkObj [
      ("name", encodedName name), ("body", encodedSource body),
      ("type", encodedType expected),
      ("conclusion", encodedSource (PrimitiveTransport.checkedSource output.sequent.concl).source),
      ("hypotheses", toJson ([] : List Json)), ("axiomCount", toJson (0 : Nat))])
    additions := additions ++ [IndexedConstructorDefinitions.command current
      ("constructor-index-definition", definitions.size - 1) name body]
    current := after
  let reject (label : String) (body : SourceTerm) : IO Unit := do
    unless (IndexedConstructorDefinitions.define? SourceProfileModels.policy current
        (label, 0) (Name.global "invalidConstructorIndex") body).isNone do
      throw (IO.userError s!"invalid constructor-index definition accepted: {label}")
    IO.println s!"constructor-index refusal: {label}"
  reject "free variable" (.var (Name.global "unboundLength") operations.number)
  reject "undeclared constant" (.const (.mk (Name.global "undeclaredLength") .undefined) operations.number)
  reject "ill-typed application" (.app childBody childBody)
  let some resultChecked := resultBody.check | throw (IO.userError "generated result body is untyped")
  let some childChecked := childBody.check | throw (IO.userError "generated child body is untyped")
  unless !resultChecked.same childChecked do
    throw (IO.userError "result and child index definitions collapsed")
  let extended : {after : Registered.State //
      Registered.replayFrom SourceProfileModels.policy checked additions = some after} ←
    match replayed : Registered.replayFrom SourceProfileModels.policy checked additions with
    | some after => pure ⟨after, replayed⟩
    | none => throw (IO.userError "constructor definition suffix replay refused")
  unless theoremListStructuralSame extended.val.cache.toList current.cache.toList do
    throw (IO.userError "constructor definition replay changed the theorem cache")
  have extendedAccepted := Registered.replayFrom_append_accepted SourceProfileModels.policy
    accepted extended.property
  qualifyCarrierReadings state (commands ++ additions) extended.val extendedAccepted carrierRoots
  IO.FS.writeFile path (Json.mkObj [
    ("definitions", .arr definitions), ("beforeCache", toJson checked.cache.size),
    ("afterCache", toJson current.cache.size), ("refusals", toJson (5 : Nat)),
    ("modelCommandCount", toJson (commands.length + additions.length)),
    ("extendedRootsChecked", toJson true),
    ("sourceTypesExact", toJson true), ("resultAndChildDistinct", toJson true)]).pretty
  IO.println s!"constructor index definitions: {definitions.size}; exact source types; empty assumptions; five refusals"

def qualifyConstructorGuards (state : Reading) (commands : List Registered.Command)
    (checked : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some checked)
    (carrierRoots path : String)
    (sourcePayload : RecursiveSpaceSourceReadback.Operations → Ty := IndexedConstructorGuardSource.payload)
    (sourceDefinitions : RecursiveSpaceSourceReadback.Operations →
      List (Mettapedia.Languages.OpenTheory.Name × SourceTerm) := IndexedConstructorGuardSource.definitions)
    (interpretVectorFamily : Bool := false) : IO Unit := do
  let indices ← carrierIndices state carrierRoots
  let operations ← match RecursiveSpaceSourceReadback.operations? state.symbols with
    | some operations => pure operations
    | none => throw (IO.userError "guard definitions require the source operation table")
  let entries := [(Name.global "A", sourcePayload operations)]
  let result ← match RecursiveSpaceTypeInstantiation.instantiate?
      SourceProfileModels.policy checked operations indices entries with
    | some result => pure result
    | none => throw (IO.userError "guard payload instantiation refused")
  let mut current := result.after
  let mut additions : List Registered.Command := []
  let mut definitions : Array Json := #[]
  let mut installedConstants : Array Const := #[]
  for (name, body) in sourceDefinitions operations do
    let some type := body.inferType | throw (IO.userError s!"untyped guard body: {name.component}")
    let after ← match IndexedConstructorDefinitions.define? SourceProfileModels.policy current
        ("constructor-guard-definition", definitions.size) name body with
      | some after => pure after
      | none => throw (IO.userError s!"guard definition refused: {name.component}")
    unless after.cache.size == current.cache.size + 1 do
      throw (IO.userError "guard definition did not append exactly one theorem")
    let some output := after.cache[current.cache.size]? | throw (IO.userError "guard definition has no equation")
    let some (left, _) := output.sequent.concl.destEquality? | throw (IO.userError "guard definition is not an equality")
    let .const constant _ := left.term | throw (IO.userError "guard definition has no constant head")
    installedConstants := installedConstants.push constant
    unless output.axioms.card == 0 && output.sequent.hyp.card == 0 do
      throw (IO.userError "guard definition acquired assumptions")
    unless (IndexedConstructorDefinitions.define? SourceProfileModels.policy after
        ("guard-repeated", 0) name body).isNone do
      throw (IO.userError "repeated guard definition name accepted")
    additions := additions ++ [IndexedConstructorDefinitions.command current
      ("constructor-guard-definition", definitions.size) name body]
    definitions := definitions.push (Json.mkObj [
      ("name", encodedName name), ("body", encodedSource body), ("type", encodedType type),
      ("conclusion", encodedSource (PrimitiveTransport.checkedSource output.sequent.concl).source),
      ("hypotheses", toJson ([] : List Json)), ("axiomCount", toJson (0 : Nat))])
    current := after
  let extended : {after : Registered.State //
      Registered.replayFrom SourceProfileModels.policy result.after additions = some after} ←
    match replayed : Registered.replayFrom SourceProfileModels.policy result.after additions with
    | some after => pure ⟨after, replayed⟩
    | none => throw (IO.userError "guard definition suffix replay refused")
  unless theoremListStructuralSame extended.val.cache.toList current.cache.toList do
    throw (IO.userError "guard definition replay changed the theorem cache")
  let readings ← match RecursiveSpaceSourceReadback.read?
      (RecursiveSpaceTypeInstantiation.Operations.instantiate operations
        (RecursiveSpaceTypeInstantiation.effectiveTypes entries)) extended.val result.indices with
    | some readings => pure readings
    | none => throw (IO.userError "guard definitions changed the source-root readings")
  let received : RecursiveSpaceTypeInstantiation.Result SourceProfileModels.policy checked operations entries :=
    ⟨result.commands ++ additions, extended.val,
      Registered.replayFrom_append_accepted SourceProfileModels.policy result.replayed extended.property,
      result.indices, readings⟩
  let modelInput : {after : Registered.State // Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) (commands ++ received.commands) = some after} :=
    ⟨received.after, received.full_replay _ commands accepted⟩
  let instanceFacts ← encodedTypeInstanceFacts state checked result.after indices
  let mut fields : List (String × Json) := [
    ("definitions", .arr definitions), ("beforeCache", toJson result.after.cache.size),
    ("instanceEntries", toJson (entries.map fun (name, type) => toJson [encodedName name, encodedType type])),
    ("instanceFacts", .arr instanceFacts), ("sourceCache", toJson checked.cache.size),
    ("afterCache", toJson modelInput.val.cache.size), ("typeInstances", toJson result.commands.length),
    ("modelCommandCount", toJson (commands.length + received.commands.length)),
    ("exactRootReadings", toJson true), ("repeatedNamesRefused", toJson definitions.size)]
  if interpretVectorFamily then
    let signature := VectorContainerGuardSource.signature operations
    let some shapeConstant := installedConstants[0]? | throw (IO.userError "shape definition absent")
    let some activeConstant := installedConstants[1]? | throw (IO.userError "activity definition absent")
    let some edgeConstant := installedConstants[5]? | throw (IO.userError "edge definition absent")
    let shape : HOL.ClosedTerm Symbol (signature.number.arr (signature.payload.arr .prop)) :=
      .const (.constant shapeConstant (ReverseTranslation.reverseTy _) (ReverseTranslation.toHOL_reverseTy _))
    let active : HOL.ClosedTerm Symbol (signature.payload.arr (signature.number.arr .prop)) :=
      .const (.constant activeConstant (ReverseTranslation.reverseTy _) (ReverseTranslation.toHOL_reverseTy _))
    let edge : HOL.ClosedTerm Symbol (signature.payload.arr (signature.number.arr (signature.space.arr .prop))) :=
      .const (.constant edgeConstant (ReverseTranslation.reverseTy _) (ReverseTranslation.toHOL_reverseTy _))
    let roots : IndexedConstructorDefinitions.GuardIndices :=
      ⟨result.after.cache.size, result.after.cache.size + 1, result.after.cache.size + 5⟩
    let some guards := IndexedConstructorDefinitions.readGuards? modelInput.val roots signature shape active edge |
      throw (IO.userError "installed guard equations do not read as their generated bodies")
    have _meaning : ∀ (other : TypeFamilySemantics.OperatorFamilies.{0}) (assignment : TypeFamilySemantics.Assignment.{0}),
        HOL.RecursiveSpacePredicate.Signature.denotes
          ((SourceProfileModels.sourceReplayFrame (commands ++ received.commands) modelInput.val modelInput.property).frame.model other assignment)
          (HOL.PredicateFixedPoint.least (signature.withGuards shape active edge).operator) =
        HOL.RecursiveSpacePredicate.Signature.denotes
          ((SourceProfileModels.sourceReplayFrame (commands ++ received.commands) modelInput.val modelInput.property).frame.model other assignment)
          (HOL.PredicateFixedPoint.least signature.operator) :=
      fun other assignment => guards.least_denote
        (SourceProfileModels.sourceReplayFrame (commands ++ received.commands) modelInput.val modelInput.property).frame other assignment
    unless (IndexedConstructorDefinitions.readGuards? modelInput.val
        {roots with shape := roots.active} signature shape active edge).isNone do
      throw (IO.userError "swapped guard equation accepted")
    unless (IndexedConstructorDefinitions.readGuards? modelInput.val
        {roots with edge := modelInput.val.cache.size} signature shape active edge).isNone do
      throw (IO.userError "missing guard equation accepted")
    let payloadEvidence : PLift (sourcePayload operations = VectorContainerGuardSource.payload operations) ←
      if same : Ty.same (sourcePayload operations) (VectorContainerGuardSource.payload operations) = true then
        pure ⟨(Ty.same_eq_true_iff _ _).mp same⟩
      else throw (IO.userError "Vector family payload differs from the generated payload")
    let some compatible := VectorContainerGuardSource.compatible? operations |
      throw (IO.userError "Vector type instance changes the number or payload interpretation")
    have familyReadings : RecursiveSpaceSourceReadback.Readings
        (VectorContainerGuardSource.instanceOperations operations) modelInput.val := by
      simpa only [entries, payloadEvidence.down, VectorContainerGuardSource.instanceOperations] using readings
    have _family : ∀ (other : TypeFamilySemantics.OperatorFamilies.{0}) (assignment : TypeFamilySemantics.Assignment.{0})
        (tree : (VectorContainerGuardSource.ReceivedFamily.carrierReading operations
          (commands ++ received.commands) modelInput.val modelInput.property other assignment compatible familyReadings).Tree),
        (HOL.RecursiveSpacePredicate.Signature.denotes
          ((SourceProfileModels.sourceReplayFrame (commands ++ received.commands) modelInput.val modelInput.property).frame.model other assignment)
          (HOL.PredicateFixedPoint.least (signature.withGuards shape active edge).operator)
          ((VectorContainerGuardSource.ReceivedFamily.carrierReading operations
            (commands ++ received.commands) modelInput.val modelInput.property other assignment compatible familyReadings).trees tree)).down ↔
        Mettapedia.TypeTheory.IndexedPolynomial.RecursiveSpaceRepresentation.Mapped.FamilyValid
          Mettapedia.GSLT.LanguageDef.IndexedVectorContainerFamilyModel.presentation
          Mettapedia.TypeTheory.IndexedPositiveContainer.VectorControl.environment
          (VectorContainerGuardSource.ReceivedFamily.carrierReading operations
            (commands ++ received.commands) modelInput.val modelInput.property other assignment compatible familyReadings).payloadMap tree :=
      fun other assignment tree => VectorContainerGuardSource.ReceivedFamily.installed_member_iff operations
        (commands ++ received.commands) modelInput.val modelInput.property other assignment compatible familyReadings
        shape active edge guards tree
    unless (VectorContainerGuardSource.compatible? {operations with number := .var (Name.global "A")}).isNone do
      throw (IO.userError "number-changing payload instance accepted")
    unless (VectorContainerGuardSource.compatible? {operations with payload := Ty.bool}).isNone do
      throw (IO.userError "wrong source payload parameter accepted")
    fields := fields ++ [("interpretedGuardEquations", toJson ([guards.shapeEquation.fact, guards.activeEquation.fact, guards.edgeEquation.fact].length)),
      ("guardEquationRoots", toJson [roots.shape, roots.active, roots.edge]),
      ("wrongGuardEquationRefused", toJson true), ("missingGuardEquationRefused", toJson true),
      ("wholeFamilyRecognition", toJson true), ("numberChangingInstanceRefused", toJson true),
      ("wrongPayloadParameterRefused", toJson true)]
    IO.println "installed Vector guards: exact whole-family recognition in returned source model; four boundary refusals"
  IO.FS.writeFile path (Json.mkObj fields).pretty
  IO.println s!"constructor guards: {definitions.size} source definitions; exact extended replay and root readings; empty defining assumptions"

def main (arguments : List String) : IO UInt32 := do
  let path ← match arguments[0]? with
    | some path => pure path
    | none => IO.eprintln "usage: hol_light_indexed_export.lean INPUT.json PROFILE.json [EVENT_LIMIT] [CARRIER_ROOTS.json] [CONSTRUCTOR_DEFINITIONS.json] [FUNCTION_PAYLOAD.json] [GUARD_DEFINITIONS.json] [CONTAINER_GUARDS.json]"; return 2
  let profilePath ← match arguments[1]? with
    | some path => pure path
    | none => IO.eprintln "usage: hol_light_indexed_export.lean INPUT.json PROFILE.json [EVENT_LIMIT] [CARRIER_ROOTS.json] [CONSTRUCTOR_DEFINITIONS.json] [FUNCTION_PAYLOAD.json] [GUARD_DEFINITIONS.json] [CONTAINER_GUARDS.json]"; return 2
  let json ← match Json.parse (← IO.FS.readFile path) with
    | .ok value => pure value
    | .error error => throw (IO.userError error)
  let getArray (key : String) : IO (Array Json) :=
    match (json.getObjVal? key).bind Json.getArr? with
    | .ok value => pure value
    | .error error => throw (IO.userError error)
  let schema := ((json.getObjVal? "schema").bind Json.getNat?).toOption
  unless schema == some 1 do throw (IO.userError "unsupported indexed source schema")
  let input : Input := ⟨← getArray "types", ← getArray "terms", ← getArray "events"⟩
  let count := (arguments[2]?.bind String.toNat?).getD input.events.size
  let profileJson ← match Json.parse (← IO.FS.readFile profilePath) with
    | .ok value => pure value
    | .error error => throw (IO.userError error)
  let profile ← match SourceProfile.load? SourceProfile.primitiveBasis profileJson with
    | some profile => pure profile
    | none => throw (IO.userError "selected source profile refused")
  let mut state : Reading := ⟨input,Array.replicate input.types.size none,
    Array.replicate input.terms.size none,profile.initial.received,
    profile.initial.symbols,{},profile.commitments,0⟩
  for i in [:min count input.events.size] do
    match (receiveEvent (getElem! input.events i)).run state with
    | .ok (_,after) => state := after
    | .error error => IO.eprintln s!"event {i}: {error}"; return 1
    if i % 1000 == 0 then IO.println s!"accepted {i+1} registered events; {state.registered.registered.cache.size} theorem outputs"
  IO.println s!"accepted {min count input.events.size} registered events; {state.registered.registered.cache.size} theorem outputs; {state.axioms.length} explicit axioms"
  if profile.commitments == SourceProfileModels.commitments then
    let commands := state.registered.registered.receipts.toList.map (·.command)
    let checked : {result : Registered.State // Registered.replayFrom SourceProfileModels.policy
        (Registered.empty SourceProfile.primitiveContext) commands = some result} ←
      match replayed : Registered.replayFrom SourceProfileModels.policy
        (Registered.empty SourceProfile.primitiveContext) commands with
      | some checked => pure ⟨checked,replayed⟩
      | none => throw (IO.userError "source-model registered replay refused")
    unless theoremListStructuralSame checked.val.cache.toList state.registered.registered.cache.toList do
      throw (IO.userError "source-model replay changed the received theorem cache")
    IO.println s!"model contract: exact source policy; {commands.length} registered commands; complete theorem-cache readback"
    if let some carrierRoots := arguments[3]? then
      qualifyCarrierReadings state commands checked.val checked.property carrierRoots
    if let some definitionsPath := arguments[4]? then
      let some carrierRoots := arguments[3]? |
        throw (IO.userError "constructor definition qualification requires the carrier root manifest")
      qualifyConstructorDefinitions state commands checked.val checked.property carrierRoots definitionsPath
    if let some payloadPath := arguments[5]? then
      let some carrierRoots := arguments[3]? |
        throw (IO.userError "function-payload qualification requires the carrier root manifest")
      qualifyFunctionPayload state commands checked.val checked.property carrierRoots payloadPath
    if let some guardsPath := arguments[6]? then
      let some carrierRoots := arguments[3]? |
        throw (IO.userError "guard qualification requires the carrier root manifest")
      qualifyConstructorGuards state commands checked.val checked.property carrierRoots guardsPath
    if let some containerGuardsPath := arguments[7]? then
      let some carrierRoots := arguments[3]? |
        throw (IO.userError "container-guard qualification requires the carrier root manifest")
      qualifyConstructorGuards state commands checked.val checked.property carrierRoots containerGuardsPath
        VectorContainerGuardSource.payload VectorContainerGuardSource.definitions
        true
  else
    if arguments[3]?.isSome then
      throw (IO.userError "carrier correspondence requires the interpreted source profile")
    IO.println "model contract: selected profile differs from the interpreted source profile"
  if count >= input.events.size then
    let roots ← match (json.getObjVal? "roots").bind Json.getArr? with
      | .ok roots => pure roots
      | .error error => throw (IO.userError error)
    for root in roots do
      let id := ((root.getObjVal? "id").bind Json.getNat?).toOption.getD 0
      let name := ((root.getObjVal? "name").bind Json.getStr?).toOption.getD "<missing>"
      let address ← match state.registered.addresses[id]? with
        | some address => pure address
        | none => throw (IO.userError s!"root {name} is absent")
      let actual ← match state.registered.registered.cache[address]? with
        | some actual => pure actual
        | none => throw (IO.userError s!"root {name} has no theorem")
      let mut mask := 0
      for commitment in state.axioms.zipIdx do
        if commitment.1 ∈ actual.axioms then mask := mask + 2 ^ commitment.2
      unless actual.axioms.card == (state.axioms.filter fun commitment => commitment ∈ actual.axioms).length do
        throw (IO.userError s!"root {name} has an unlisted dependency")
      let firstForged : Sequent := ⟨∅,CanonicalTerm.free ⟨Name.global "forged_retained_root",Ty.bool⟩⟩
      let forged : Sequent := if actual.sequent.concl.same firstForged.concl then
        ⟨∅,CanonicalTerm.free ⟨Name.global "forged_retained_root_alternative",Ty.bool⟩⟩ else firstForged
      unless (ExportReplay.root? state.registered id forged).isNone do
        throw (IO.userError s!"changed root conclusion accepted for {name}")
      IO.println s!"root {name}; source id {id}; axiom mask {mask}; forged conclusion refused"
    let candidates : List Sequent := (List.range (state.axioms.length + 1)).map fun index =>
      ⟨∅,CanonicalTerm.free ⟨Name.global s!"unlisted_export_axiom_{index}",Ty.bool⟩⟩
    let unlisted ← match candidates.find? (fun candidate => candidate ∉ state.axioms) with
      | some candidate => pure candidate
      | none => throw (IO.userError "failed to select a fresh refusal control")
    unless ((RuleRequest.axiom unlisted).check (finitePolicy state.axioms)).isNone do
      throw (IO.userError "unlisted axiom was accepted")
    IO.println s!"unlisted axiom refused under separately selected policy; {state.refusalChecks} type-definition refusal checks; {state.registered.registered.receipts.size} registered commands"
  return 0
