module

import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.OperandTrace
import Std.Data.String.ToNat
import all Init.Data.Repr
import all Init.Data.String.Basic

/-! # Operand dataflow in the original C bodies

Read bindings and tests from the parsed C blocks, using the checked name
inventory. Comparing with the scheduled trace retains the source of each
field, the order of the fields and the operation on the branch.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.BodyValidation

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
open PrivateCalls.RuleC.DriverSyntax (Definition Route Driver askName)
open PrivateCalls.RuleC (SymbolTable Constructor)
open PrivateCalls.RuleC.ReplyLoops (directDefinitions directClauses readModeBlocks readDirectBlocks readDirectLayout
  directSignature readSearch storeReference recordField nodeTag word publication tupleReplyGuard tupleReturn
  trailingLabel exhaustedGuard termArray constTermArray closedMiss ContextEdit opensContext readScopedCall
  opensFrame readScopeFrame scopedReturn)
open PrivateCalls.Execution.ClauseSchedule (Operation)
open PrivateCalls.RuleC.OperandTrace (form number input symbol natural bound construct child replyField result saved scopeName)
open PrivateCalls.Execution.ClauseSchedule (Clause Mode ScopeChange Verified)

abbrev Locals := List (Name × SExpr)

inductive Step where
  | binding (value : SExpr)
  | action (operation : Operation)
  | freshFrame (rule names : Nat)
  deriving DecidableEq, Repr

structure Plan where
  steps : Array Step := #[]
  replyWidths : Array Nat := #[]
  savedWidths : Array (Option Nat) := #[]
  savedOrigins : Array SExpr := #[]
  nodeWidths : List (SExpr × Nat) := []
  scopeOwner : Option Name := none

def Plan.origin (plan : Plan) (expression : SExpr) : SExpr :=
  match expression with
  | .list [.atom "saved", .atom raw] => (raw.toNat?.bind (fun index => plan.savedOrigins[index]?)).getD expression
  | _ => expression

def constructorWidth : SExpr → Option Nat
  | .list (.atom "construct" :: .atom _ :: fields) => some fields.length
  | .list [.atom "lambda", _] => some 1
  | _ => none

def Plan.nodeWidth (plan : Plan) (expression : SExpr) : Option Nat :=
  (plan.nodeWidths.lookup (plan.origin expression)).orElse (fun _ => constructorWidth expression)

def Plan.replyWidth (plan : Plan) : SExpr → Option Nat
  | .list [.atom "result", .atom raw] => do
    let index ← raw.toNat?
    plan.replyWidths[index]?
  | .list [.atom "saved", .atom raw] => do
    let index ← raw.toNat?
    plan.savedWidths[index]?.join
  | _ => none

def Plan.checkReads (plan : Plan) : SExpr → Except String Unit
  | .list [.atom "child", subject, .atom field] => do
      plan.checkReads subject
      let some arity := plan.nodeWidth subject | throw "C child read lacks a constructor guard"
      let some index := field.toNat? | throw "invalid C child index"
      unless index < arity do throw "C child index is outside the guarded constructor"
  | .list [.atom "reply-field", reply, .atom count, .atom field] => do
      let some arity := count.toNat? | throw "invalid C result field width"
      let some index := field.toNat? | throw "invalid C result field index"
      unless arity > 1 && plan.replyWidth reply == some arity do
        throw "C result field uses a different width or a word without a tuple guard"
      unless index < arity do throw "C result field index is outside the guarded tuple"
  | .list fields => fields.attach.forM fun item => plan.checkReads item.val
  | .atom _ => pure ()
termination_by value => sizeOf value
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem item.property)
  all_goals simp_wf
  all_goals omega

private theorem Plan.checkedChild {plan : Plan} {subject : SExpr} {field : String}
    (checked : plan.checkReads (.list [.atom "child", subject, .atom field]) = .ok ()) :
    ∃ index arity, field.toNat? = some index ∧ plan.nodeWidth subject = some arity ∧ index < arity := by
  cases prior : plan.checkReads subject with
  | error why => simp [Plan.checkReads, prior, bind, Except.bind] at checked
  | ok _ =>
    simp only [Plan.checkReads, prior, bind, Except.bind] at checked
    cases width : plan.nodeWidth subject with
    | none => simp [width] at checked
    | some arity =>
      cases decoded : field.toNat? with
      | none => simp [width, decoded] at checked
      | some index =>
        by_cases inside : index < arity
        · exact ⟨index, arity, rfl, rfl, inside⟩
        · simp [width, decoded, inside] at checked

def Plan.add (plan : Plan) (operation : Operation) : Except String Plan := do
  let checked ← operation.mapOperands fun expression => do
    plan.checkReads expression
    return expression
  let nodeWidths := match checked with
    | .tag subject _ arity => (plan.origin subject,arity) :: plan.nodeWidths
    | _ => plan.nodeWidths
  return {plan with steps := plan.steps.push (.action checked), nodeWidths}

def Plan.invoke (plan : Plan) (search : Bool) (name : String) (args : List SExpr) (width : Nat)
    (edits : List ScopeChange := []) :
    Except String (Plan × SExpr) := do
  let next ← plan.add (Operation.invoke search name args edits)
  return ({next with replyWidths := plan.replyWidths.push width}, result plan.replyWidths.size)

def Plan.bind (plan : Plan) (value : SExpr) : Except String (Plan × SExpr) := do
  plan.checkReads value
  let reference := saved plan.savedWidths.size
  let origin := match value with
    | .list [.atom "input", .atom _] | .list [.atom "result", .atom _] | .list [.atom "saved", .atom _] =>
      plan.origin value
    | _ => reference
  let nodeWidths := match constructorWidth value with
    | some width => (origin,width) :: plan.nodeWidths
    | none => plan.nodeWidths
  let next := {plan with
    steps := plan.steps.push (.binding value)
    savedWidths := plan.savedWidths.push (plan.replyWidth value)
    savedOrigins := plan.savedOrigins.push origin
    nodeWidths}
  return (next, reference)

def expand (bindings : Array SExpr) : SExpr → Except String SExpr
  | .list [.atom "saved", .atom slot] => do
      let some index := slot.toNat? | throw "invalid saved C operand index"
      let some expression := bindings[index]? | throw "C operand refers outside its earlier declarations"
      return expression
  | .list fields => return .list (← fields.attach.mapM fun field => expand bindings field.val)
  | value => pure value
termination_by value => sizeOf value
decreasing_by
  have smaller := List.sizeOf_lt_of_mem field.property
  simp_wf
  omega

/-- Project the parsed instructions to the operand comparison used by
the independent clause checker. Only this reading substitutes locals. -/
def inline (steps : List Step) : Except String (List Operation) := do
  let (_, trace) ← steps.foldlM (fun (bindings, operations) step => do
    match step with
    | .binding value => return (bindings.push (← expand bindings value), operations)
    | .action operation => return (bindings, operations.push (← operation.mapOperands (expand bindings)))
    | .freshFrame _ names => return (bindings, operations.push (.scopeFrame names)))
    ((#[] : Array SExpr), (#[] : Array Operation))
  return trace.toList

def constructor (names : SymbolTable) (macroName : Name) : Except String Constructor :=
  match names.constructors.find? (·.macroName == macroName) with
  | some constructor => .ok constructor
  | none => .error s!"unknown native constructor {String.ofList macroName}"

def reference (names : SymbolTable) (locals : Locals) (name : Name) : Except String SExpr :=
  match locals.lookup name with
  | some value => .ok value
  | none => match names.symbols.lookup name with
    | some label => .ok (symbol label)
    | none => .error s!"unbound C operand {String.ofList name}"

def ordinal (value : CExpr) : Except String Nat :=
  match word value with | some index => .ok index | none => .error "expected a native operand ordinal"

def termLiteral (value : CExpr) (make : Nat → SExpr) : Except String SExpr := do
  let index ← ordinal value
  if index < 2 ^ 29 then return make index else throw "immediate term exceeds its payload width"

def makeNode (names : SymbolTable) (macroName : Name) (fields : List SExpr) : Except String SExpr := do
  let row ← constructor names macroName
  unless row.arity == fields.length do throw "constructor call disagrees with its native field count"
  return construct row.label fields

/-- Read the operands accepted by the private-call body checker. -/
def readOperand (names : SymbolTable) (locals : List (Name × SExpr)) : CExpr → Except String SExpr
  | .identifier name => reference names locals name
  | .call ['T','B','_','I','N','T'] [.binary .sub
      (.call ['T','B','_','I','N','T','_','V','A','L'] [value]) (.unsignedInteger 1)] =>
    return form "predecessor" [← readOperand names locals value]
  | .call ['T','B','_','I','N','T'] [value] => termLiteral value natural
  | .call ['T','B','_','B','V','A','R'] [value] => termLiteral value bound
  | .call ['t','b','_','i','n','t','_','c','h','e','c','k','e','d'] [.binary .add
      (.cast type (.call ['T','B','_','I','N','T','_','V','A','L'] [value])) (.unsignedInteger 1)] => do
    unless type.name == "uint64_t".toList && type.pointers == 0 do throw "successor uses a different word width"
    return form "successor" [← readOperand names locals value]
  | .call callee (store :: args) => do
    unless storeReference store do throw "term primitive refers to another arena"
    match String.ofList callee, args with
    | "tb_kid", [parent,index] => return child (← readOperand names locals parent) (← ordinal index)
    | "tb_result_field", [reply,arity,index] =>
      return replyField (← readOperand names locals reply) (← ordinal arity) (← ordinal index)
    | "tb_match_miller1", [value] => return form "abstraction-body" [← readOperand names locals value]
    | "tb_mk_lam", [body] => return form "lambda" [← readOperand names locals body]
    | "tb_open1", [body,argument] => return form "open" [← readOperand names locals body,← readOperand names locals argument]
    | "tb_close1", [name,body] => return form "close" [← readOperand names locals name,← readOperand names locals body]
    | "tb_intern", [.identifier macroName,width,.unsignedInteger 0,.unsignedInteger 0,.aggregate type fields] => do
      unless type.name == constTermArray && type.pointers == 0 && word width == some fields.length do
        throw "spilled constructor uses a different array or field count"
      makeNode names macroName (← fields.attach.mapM fun field => readOperand names locals field.val)
    | name, .identifier macroName :: fields => do
      unless (name == "tb_mk1" && fields.length == 1) || (name == "tb_mk2" && fields.length == 2) ||
          (name == "tb_mk3" && fields.length == 3) do
        throw s!"unexpected C operand primitive {name}"
      makeNode names macroName (← fields.attach.mapM fun field => readOperand names locals field.val)
    | name, _ => throw s!"unsupported C operand primitive {name}"
  | _ => throw "unrecognized C operand expression"
termination_by value => sizeOf value
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem field.property)
  all_goals simp_wf
  all_goals omega

def arguments (names : SymbolTable) (locals : Locals) : List CExpr → Except String (List SExpr)
  | .identifier ['c','t','x'] :: args => args.mapM (readOperand names locals)
  | _ => throw "C judgment call changes its runtime context"

def scopeOperands (names : SymbolTable) (locals : Locals) : ContextEdit → Except String ScopeChange
  | .assume family route inputs outputs =>
    return .assume family route.name (← inputs.mapM (readOperand names locals)) (← outputs.mapM (readOperand names locals))
  | .reset families => pure (.reset families)

def operandTest (stem : String) (names : SymbolTable) (signatures : List Mode) (locals : Locals)
    (trace : Plan) : CExpr → Except String Plan
  | .binary .or (.unary .not (.call ['T','B','_','I','S','_','N','O','D','E'] [value]))
      (.binary .ne field (.identifier macroName)) => do
    let some index := nodeTag field | throw "constructor discriminator does not read a node tag"
    let subject ← readOperand names locals value
    unless subject == (← readOperand names locals index) do throw "node test and constructor tag inspect different operands"
    let tag ← constructor names macroName
    trace.add (.tag subject tag.label tag.arity)
  | .binary .or (.unary .not (.call ['T','B','_','I','S','_','I','N','T'] [value]))
      (.binary .eq (.call ['T','B','_','I','N','T','_','V','A','L'] [payload]) (.unsignedInteger 0)) => do
    let subject ← readOperand names locals value
    unless subject == (← readOperand names locals payload) do throw "integer test reads another operand's payload"
    trace.add (.positive subject)
  | .binary .or (.unary .not available) (.unary .not (.call callee [owner,subject])) => do
    unless callee == closedMiss && recordField available "ctx".toList "rel_closed_miss".toList true &&
        recordField owner "ctx".toList "host_ud".toList true do throw "miss probe uses a different callback or owner"
    trace.add (.host (← readOperand names locals subject))
  | .binary .eq value (.identifier ['T','B','_','N','O','N','E']) => do
    trace.add (.present (← readOperand names locals value))
  | .binary .eq left right => do
    trace.add (.test false (← readOperand names locals left) (← readOperand names locals right))
  | .binary .ne left right => do
    trace.add (.test true (← readOperand names locals left) (← readOperand names locals right))
  | .unary .not (.call callee inputs) => do
    let mode ← directSignature stem signatures (String.ofList callee)
    let values ← arguments names locals inputs
    unless mode.outputs == 0 && values.length == mode.inputs do throw "Boolean direct guard has a different signature"
    return (← trace.invoke false mode.name values mode.outputs).1
  | _ => throw "unrecognized C operand test"

def save (locals : Locals) (name : Name) (value : SExpr) : Except String Locals := do
  if (locals.lookup name).isSome then throw "a C operand overwrites an earlier local"
  return (name,value) :: locals

def declare (stem : String) (names : SymbolTable) (signatures : List Mode) (locals : Locals)
    (trace : Plan) (target : Option Name) (type : CType) (name : Name) (value : CExpr)
    (remaining : List CStatement) (edits : List ScopeChange := []) : Except String (Locals × Plan × List CStatement) := do
  match value with
  | .call callee inputs =>
    if (String.ofList callee).startsWith (stem ++ "_fn_ask_") then
      let judgment ← directSignature stem signatures (String.ofList callee)
      let values ← arguments names locals inputs
      unless type.pointers == 0 && values.length == judgment.inputs do throw "direct result call has a different signature"
      if judgment.outputs = 0 then
        let .branch (.unary .not (.identifier tested)) [.jump failed] [] :: rest := remaining
          | throw "scoped predicate call lacks its Boolean result guard"
        unless !edits.isEmpty && type.name == "bool".toList && tested == name && target == some failed do
          throw "scoped predicate tests a different result or failure label"
        let (next,_) ← trace.invoke false judgment.name values 0 edits
        return (locals,next,rest)
      unless type.name == "TbTerm".toList do throw "direct result call has the wrong native result type"
      let rest ← if judgment.outputs > 1 then do
          let guard :: rest := remaining | throw "direct tuple call lacks its result guard"
          unless tupleReplyGuard target name judgment.outputs guard do
            throw "direct tuple call tests a different result, width or failure label"
          pure rest
        else pure remaining
      let (next,result) ← trace.invoke false judgment.name values judgment.outputs edits
      return (← save locals name result,next,rest)
    else
      unless edits.isEmpty do throw "C scope surrounds a term operation"
      let (next, reference) ← trace.bind (← readOperand names locals value)
      return (← save locals name reference,next,remaining)
  | _ =>
    unless edits.isEmpty do throw "C scope surrounds a non-call value"
    let (next, reference) ← trace.bind (← readOperand names locals value)
    return (← save locals name reference,next,remaining)

def outValues (names : SymbolTable) (locals : Locals) : List CStatement → Except String (List SExpr)
  | .declare _ _ (.call ['t','b','_','p','a','c','k','_','r','e','s','u','l','t','s']
      [_,_,.aggregate _ fields]) :: _ => fields.mapM (readOperand names locals)
  | [.effect (.call _ [_,_,.identifier ['T','B','_','M','E','M','O','_','O','K']])] => pure []
  | [.effect (.call _ [_,_,value])] => return [← readOperand names locals value]
  | _ => throw "invalid packed C return operands"

def walk (stem : String) (names : SymbolTable) (routes : List Route) (signatures : List Mode)
    (singles : List Name) (inputs arity : Nat) (tabled : Bool) :
    Nat → Option Name → Bool → Locals → Plan → List CStatement → Except String Plan
  | 0, _, _, _, _, _ => throw "C operand trace exceeded its finite syntax"
  | fuel + 1, target, inLoop, locals, trace, code => do
    let terminal := if inLoop then match code with
      | guard :: rest => if exhaustedGuard target guard then rest else []
      | [] => []
      else code
    if let some frame := trace.scopeOwner then
      if let some fields := scopedReturn singles arity target frame tabled terminal then
        return ← trace.add (.scopedReturn (← fields.mapM (readOperand names locals)))
    let plainReturn := trace.scopeOwner.isNone || arity == 0
    if plainReturn && tabled && publication singles arity target terminal then
      return ← trace.add (.returned (← outValues names locals terminal))
    if plainReturn && !tabled && arity > 1 then
      if let some fields := tupleReturn singles arity target code then
        return ← trace.add (.returned (← fields.mapM (readOperand names locals)))
    if (code.head?.map opensFrame).getD false then
      unless !inLoop && trace.scopeOwner.isNone do throw "repeated or misplaced C scope frame"
      let fresh ← readScopeFrame inputs code
      let named ← fresh.slots.zipIdx.foldlM (fun localEnv (name,slot) => save localEnv name (scopeName slot)) locals
      let started := {trace with
        scopeOwner := some fresh.owner
        steps := trace.steps.push (.freshFrame fresh.rule fresh.slots.length)}
      return ← walk stem names routes signatures singles inputs arity tabled fuel target inLoop named started fresh.remaining
    let (edits,code) ← if (code.head?.map opensContext).getD false then do
      let called ← readScopedCall routes target code
      let scope ← called.edits.mapM (scopeOperands names locals)
      pure (scope,called.invocation :: called.following)
      else pure ([],code)
    match code with
    | [.declare type vector (.call link args),loop,cleanup] =>
      if type.name == "TbList".toList && tabled then
        let frame ← readSearch stem routes singles vector link args loop cleanup
        let values ← frame.arguments.mapM (readOperand names locals)
        unless target != some frame.retry do throw "C reply loop reuses its enclosing failure label"
        let (next,reply) ← trace.invoke true frame.site.mode values frame.site.outputs edits
        let saved ← save locals frame.candidate reply
        walk stem names routes signatures singles inputs arity tabled fuel (some frame.retry) true saved next frame.body
      else
        let (saved,next,rest) ← declare stem names signatures locals trace target type vector (.call link args) [loop,cleanup] edits
        walk stem names routes signatures singles inputs arity tabled fuel target inLoop saved next rest
    | .declare type name value :: rest => do
      let (saved,next,remaining) ← declare stem names signatures locals trace target type name value rest edits
      walk stem names routes signatures singles inputs arity tabled fuel target inLoop saved next remaining
    | .branch condition [.jump failed] [] :: rest => do
      unless edits.isEmpty && target == some failed do throw "C operand guard uses another failure label"
      let next ← operandTest stem names signatures locals trace condition
      walk stem names routes signatures singles inputs arity tabled fuel target inLoop locals next rest
    | .effect (.cast type (.identifier name)) :: rest => do
      unless type.name == "void".toList && (locals.lookup name).isSome do throw "discarded unknown C operand"
      walk stem names routes signatures singles inputs arity tabled fuel target inLoop locals trace rest
    | [.return (some value)] =>
      if tabled then throw "tabled C clause returned through a direct function"
      else if !plainReturn then throw "C fresh result bypasses its scope guard"
      else if arity == 0 then trace.add (.returned [])
      else if arity == 1 then trace.add (.returned [← readOperand names locals value])
      else throw "direct tuple return lacks its ordered pack"
    | _ => throw "unexpected statement while reading the C operand trace"

def planBlock (stem : String) (names : SymbolTable) (routes : List Route) (signatures : List Mode)
    (singles : List Name) (inputs outputs fuel : Nat) (tabled : Bool) (statements : List CStatement) :
    Except String (List Step) := do
  let (target,body) := trailingLabel statements
  let locals := ((PrivateCalls.RuleC.DriverSyntax.forwarded inputs).map String.toList).zip
    ((List.range inputs).map input)
  let trace ← walk stem names routes signatures singles inputs outputs tabled fuel target false locals {} body
  return trace.steps.toList

def traceBlock (stem : String) (names : SymbolTable) (routes : List Route) (signatures : List Mode)
    (singles : List Name) (inputs outputs fuel : Nat) (tabled : Bool) (statements : List CStatement) :
    Except String (List Operation) := do
  inline (← planBlock stem names routes signatures singles inputs outputs fuel tabled statements)

def readTablePlans (stem : String) (names : SymbolTable) (definitions : List Definition) (routes : List Route)
    (signatures : List Mode) (route : Route) : Except String (List (List Step)) := do
  let (fuel,bodies) ← readModeBlocks stem definitions route
  let singles := (directDefinitions stem definitions).map (·.name.toList)
  bodies.mapM (fun block =>
    planBlock stem names routes signatures singles route.inputs route.outputs fuel true block.statements)

def readTable (stem : String) (names : SymbolTable) (definitions : List Definition) (routes : List Route)
    (signatures : List Mode) (route : Route) : Except String (List (List Operation)) := do
  (← readTablePlans stem names definitions routes signatures route).mapM inline

def readHelperPlans (stem : String) (names : SymbolTable) (definitions : List Definition) (signatures : List Mode) (clauses : List Clause)
    (definition : Definition) : Except String (List (List Step)) := do
  let bodies ← readDirectBlocks stem definitions signatures clauses definition
  let singles := (directDefinitions stem definitions).map (·.name.toList)
  let signature ← directSignature stem signatures definition.name
  bodies.mapM (fun block => planBlock stem names [] signatures singles signature.inputs signature.outputs
    (definition.body.length + 1) false block.statements)

def readScopedHelperPlans (stem : String) (names : SymbolTable) (definitions : List Definition)
    (routes : List Route) (signatures : List Mode) (clauses : List Clause) (definition : Definition) :
    Except String (List (List Step)) := do
  let bodies ← readDirectLayout stem signatures clauses definition
  let signature ← directSignature stem signatures definition.name
  let singles := (directDefinitions stem definitions).map (·.name.toList)
  bodies.mapM (fun block => planBlock stem names routes signatures singles signature.inputs signature.outputs
    (definition.body.length + 1) false block.statements)

def readHelper (stem : String) (names : SymbolTable) (definitions : List Definition) (signatures : List Mode) (clauses : List Clause)
    (definition : Definition) : Except String (List (List Operation)) := do
  (← readHelperPlans stem names definitions signatures clauses definition).mapM inline

def tableClauses (clauses : List Clause) (route : Route) : List Clause :=
  clauses.filter (·.mode == route.name)

abbrev Agreement (clauses : List Clause) (operations : List (List Operation)) : Prop :=
  List.Forall₂ (fun clause trace => PrivateCalls.RuleC.OperandTrace.scheduled clause = .ok trace) clauses operations

def difference (expected actual : List Operation) : String :=
  match ((expected.zip actual).zipIdx).find? (fun ((left,right),_) => left != right) with
  | some ((left,right),index) => s!"at operation {index}, expected {repr left}, got {repr right}"
  | none => s!"expected {expected.length} operations, got {actual.length}"

def compare : (clauses : List Clause) → (operations : List (List Operation)) →
    Except String (PLift (Agreement clauses operations))
  | [], [] => pure ⟨List.Forall₂.nil⟩
  | clause :: later, trace :: traces => do
    match read : PrivateCalls.RuleC.OperandTrace.scheduled clause with
    | .error reason => throw s!"{clause.label}: {reason}"
    | .ok expected =>
      if exactTrace : expected = trace then
        let rest ← compare later traces
        return ⟨.cons (read.trans (congrArg Except.ok exactTrace)) rest.down⟩
      else throw s!"{clause.label}: {difference expected trace}"
  | _, _ => throw "C operand trace omits or repeats a clause"

structure Checked {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (header : String) where
  names : SymbolTable
  named : PrivateCalls.RuleC.SymbolTable.read stem header driver.definitions = .ok names
  control : PrivateCalls.RuleC.ReplyLoops.Checked driver verified
  tabled : ∀ route ∈ driver.routes, ∃ operations,
    readTable stem names driver.definitions driver.routes driver.signatures route = .ok operations ∧
    Agreement (tableClauses verified.compiled route) operations
  direct : ∀ definition ∈ directDefinitions stem driver.definitions, ∃ operations,
    readHelper stem names driver.definitions driver.signatures verified.compiled definition = .ok operations ∧
    Agreement (directClauses stem verified.compiled definition) operations

theorem Checked.tabledPlans {stem source paper schedule header : String} {driver : Driver stem source paper}
    {verified : Verified paper schedule} (checked : Checked driver verified header)
    {route : Route} (registered : route ∈ driver.routes) {plans : List (List Step)}
    (parsed : readTablePlans stem checked.names driver.definitions driver.routes driver.signatures route = .ok plans) :
    ∃ traces, plans.mapM inline = .ok traces ∧ Agreement (tableClauses verified.compiled route) traces := by
  obtain ⟨traces, read, agrees⟩ := checked.tabled route registered
  exact ⟨traces, by simpa only [readTable, parsed, bind, Except.bind] using read, agrees⟩

theorem Checked.directPlans {stem source paper schedule header : String} {driver : Driver stem source paper}
    {verified : Verified paper schedule} (checked : Checked driver verified header)
    {definition : Definition} (registered : definition ∈ directDefinitions stem driver.definitions)
    {plans : List (List Step)}
    (parsed : readHelperPlans stem checked.names driver.definitions driver.signatures verified.compiled definition = .ok plans) :
    ∃ traces, plans.mapM inline = .ok traces ∧ Agreement (directClauses stem verified.compiled definition) traces := by
  obtain ⟨traces, read, agrees⟩ := checked.direct definition registered
  exact ⟨traces, by simpa only [readHelper, parsed, bind, Except.bind] using read, agrees⟩

def checkEach {α : Type} (read : α → Except String (List (List Operation)))
    (clauses : α → List Clause) : (items : List α) →
    Except String (PLift (∀ item ∈ items, ∃ trace, read item = .ok trace ∧ Agreement (clauses item) trace))
  | [] => pure ⟨by simp⟩
  | item :: rest => do
    match found : read item with
    | .error reason => throw reason
    | .ok trace =>
      let same ← compare (clauses item) trace
      let later ← checkEach read clauses rest
      return ⟨by
        intro it member
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨trace,found,same.down⟩
        · exact later.down it inRest⟩

structure CheckedScopePlans {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (header : String) where
  names : SymbolTable
  named : PrivateCalls.RuleC.SymbolTable.read stem header driver.definitions = .ok names
  tabled : List (Route × List (List Step))
  direct : List (Definition × List (List Step))
  tabledRoutes : tabled.map Prod.fst = driver.routes
  directDefinitions : direct.map Prod.fst = PrivateCalls.RuleC.ReplyLoops.directDefinitions stem driver.definitions
  tabledAgreement : ∀ pair ∈ tabled, ∃ operations,
    readTablePlans stem names driver.definitions driver.routes driver.signatures pair.1 = .ok pair.2 ∧
    pair.2.mapM inline = .ok operations ∧ Agreement (tableClauses verified.compiled pair.1) operations
  directAgreement : ∀ pair ∈ direct, ∃ operations,
    readScopedHelperPlans stem names driver.definitions driver.routes driver.signatures verified.compiled pair.1 = .ok pair.2 ∧
    pair.2.mapM inline = .ok operations ∧ Agreement (directClauses stem verified.compiled pair.1) operations
  freshIdentities : (((tabled.flatMap Prod.snd ++ direct.flatMap Prod.snd).flatten).filterMap fun step =>
    match step with | .freshFrame rule _ => some rule | _ => none).Nodup

def checkedPlans {α : Type} (read : α → Except String (List (List Step))) (clauses : α → List Clause) :
    (items : List α) → Except String {program : List (α × List (List Step)) //
      program.map Prod.fst = items ∧ ∀ pair ∈ program, ∃ operations,
        read pair.1 = .ok pair.2 ∧ pair.2.mapM inline = .ok operations ∧ Agreement (clauses pair.1) operations}
  | [] => pure ⟨[],by simp⟩
  | item :: rest => do
    match parsed : read item with
    | .error reason => throw reason
    | .ok plans =>
      match projected : plans.mapM inline with
      | .error reason => throw reason
      | .ok operations =>
        let agreed ← compare (clauses item) operations
        let later ← checkedPlans read clauses rest
        return ⟨(item,plans) :: later.val, by
          refine ⟨by simp [later.property.1],?_⟩
          intro pair member
          rcases List.mem_cons.mp member with rfl | inRest
          · exact ⟨operations,parsed,projected,agreed.down⟩
          · exact later.property.2 pair inRest⟩

/-- Compare the emitted body with the authored schedule while retaining
the actual context envelope and each emitted fresh-frame identity. -/
def checkScopePlans {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (header : String) : Except String (CheckedScopePlans driver verified header) := do
  match named : PrivateCalls.RuleC.SymbolTable.read stem header driver.definitions with
  | .error reason => throw reason
  | .ok names =>
    let tabled ← checkedPlans (readTablePlans stem names driver.definitions driver.routes driver.signatures)
      (tableClauses verified.compiled) driver.routes
    let direct ← checkedPlans (readScopedHelperPlans stem names driver.definitions driver.routes driver.signatures verified.compiled)
      (directClauses stem verified.compiled) (directDefinitions stem driver.definitions)
    if unique : (((tabled.val.flatMap Prod.snd ++ direct.val.flatMap Prod.snd).flatten).filterMap fun step =>
        match step with | .freshFrame rule _ => some rule | _ => none).Nodup then
      return ⟨names,named,tabled.val,direct.val,tabled.property.1,direct.property.1,tabled.property.2,direct.property.2,unique⟩
    else throw "two C clauses use the same local-scope frame identity"

def check {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (header : String) : Except String (Checked driver verified header) := do
  if driver.routes.any (·.assumptionOffset.isSome) then
    throw "assumed input publication requires a context-aware body interpreter"
  let control ← PrivateCalls.RuleC.ReplyLoops.check driver verified
  match named : PrivateCalls.RuleC.SymbolTable.read stem header driver.definitions with
  | .error reason => throw reason
  | .ok names =>
    let tabled ← checkEach (readTable stem names driver.definitions driver.routes driver.signatures)
      (tableClauses verified.compiled) driver.routes
    let direct ← checkEach (readHelper stem names driver.definitions driver.signatures verified.compiled)
      (directClauses stem verified.compiled) (directDefinitions stem driver.definitions)
    return ⟨names,named,control.down,tabled.down,direct.down⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.BodyValidation
