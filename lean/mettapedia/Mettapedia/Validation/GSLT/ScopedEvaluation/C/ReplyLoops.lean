module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.DriverSyntax
public import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule

/-! # Reply iteration in the emitted private evaluator

Recognize the emitted C statements for a tabled clause. Each reply vector is
obtained from its named relation, traversed in index order, charged before
reading a candidate, and released when its loop exits. A failed match jumps
to that loop's retry label. The publication checks the packed result and
never runs after a denied charge in a surrounding loop.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.ReplyLoops

open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
open PrivateCalls.RuleC.DriverSyntax (Definition Route Driver askName bodyCode readBody forwarded)
open PrivateCalls.Execution.ClauseSchedule (Clause Verified)

def termArray : Name := "RuleC_TermArray".toList
def constTermArray : Name := "RuleC_ConstTermArray".toList
def familyArray : Name := "RuleC_FamilyArray".toList
def closedMiss : Name := "RuleC_ClosedMiss".toList

/-- Retain the role of the two array compound literal declarators and the
receiver of the closed-miss callback in the admitted C AST. The aliases
are reserved by the reader and cannot occur in the input token stream. -/
def normalize : List Token → List Token
  | .punctuation ['('] :: .identifier ['T','b','T','e','r','m'] ::
      .punctuation ['['] :: .punctuation [']'] :: .punctuation [')'] :: .punctuation ['{'] :: rest =>
    .punctuation ['('] :: .identifier termArray :: .punctuation [')'] :: .punctuation ['{'] :: normalize rest
  | .punctuation ['('] :: .identifier ['c','o','n','s','t'] :: .identifier ['T','b','T','e','r','m'] ::
      .punctuation ['['] :: .punctuation [']'] :: .punctuation [')'] :: .punctuation ['{'] :: rest =>
    .punctuation ['('] :: .identifier constTermArray :: .punctuation [')'] :: .punctuation ['{'] :: normalize rest
  | .punctuation ['('] :: .identifier ['c','o','n','s','t'] :: .identifier ['u','i','n','t','3','2','_','t'] ::
      .punctuation ['['] :: .punctuation [']'] :: .punctuation [')'] :: .punctuation ['{'] :: rest =>
    .punctuation ['('] :: .identifier familyArray :: .punctuation [')'] :: .punctuation ['{'] :: normalize rest
  | .identifier ['c','t','x'] :: .punctuation ['-','>'] :: .identifier field :: .punctuation ['('] :: rest =>
    if field = "rel_closed_miss".toList then .identifier closedMiss :: .punctuation ['('] :: normalize rest
    else .identifier "ctx".toList :: .punctuation ['-','>'] :: .identifier field ::
      .punctuation ['('] :: normalize rest
  | token :: rest => token :: normalize rest
  | [] => []

def caseBlocks : Nat → List Token → Option (List Token × List Token)
  | 0, _ => none
  | _ + 1, .identifier ['b','r','e','a','k'] :: .punctuation [';'] :: rest =>
    some ([.identifier "break".toList,.punctuation [';']],rest)
  | fuel + 1, .punctuation ['{'] :: rest => do
    let (body,next) ← (readBody 1 [] rest).toOption
    let (later,after) ← caseBlocks fuel next
    return (.punctuation ['{'] :: body ++ .punctuation ['}'] :: later,after)
  | _ + 1, _ => none

/-- RuleC places each clause in its own block, followed by the case break.
Group exactly that sequence for the statement reader and retain the inner
blocks. The added grouping has no declarations of its own. -/
def groupCases : Nat → List Token → List Token
  | 0, tokens => tokens
  | _ + 1, [] => []
  | fuel + 1, .identifier ['c','a','s','e'] :: selector :: .punctuation [':'] :: rest =>
    match rest with
    | .punctuation ['{'] :: _ =>
        match caseBlocks fuel rest with
        | some (body,after) =>
          [.identifier "case".toList,selector,.punctuation [':'],.punctuation ['{']] ++
            groupCases fuel body ++ .punctuation ['}'] :: groupCases fuel after
        | none => .identifier "case".toList :: selector :: .punctuation [':'] :: groupCases fuel rest
    | _ => .identifier "case".toList :: selector :: .punctuation [':'] :: groupCases fuel rest
  | fuel + 1, first :: rest => first :: groupCases fuel rest

def readStatements (stem : String) (body : List Token) : Except String (List CStatement) := do
  unless ![termArray,constTermArray,familyArray,closedMiss].any (fun name => body.contains (.identifier name)) do
    throw "generated C uses a reserved reader token"
  let encoded := normalize (groupCases (body.length + 1) body) ++ [.punctuation ['}']]
  let types := [termArray,constTermArray,familyArray] ++ ([stem ++ "_Ctx", "TbTerm", "TbList", "void",
    "uint64_t", "uint32_t", "uint16_t", "uint8_t", "bool"].map String.toList)
  let some (parsed,[]) := statements? (2 * encoded.length + 4) types encoded
    | throw "cannot parse the complete generated C statements"
  return parsed

def named (expr : CExpr) (name : Name) : Bool :=
  match expr with | .identifier actual => actual == name | _ => false

def recordField (expr : CExpr) (record field : Name) (pointer : Bool) : Bool :=
  match expr with
  | .field (.identifier owner) member through => owner == record && member == field && through == pointer
  | _ => false

def nodeTag (value : CExpr) : Option CExpr := do
  let .field (.index (.field state ['n','o','d','e','s'] false) index) ['t','a','g'] false := value | none
  if recordField state "ctx".toList "S".toList true then some index else none

def storeReference : CExpr → Bool
  | .unary .address expr => recordField expr "ctx".toList "S".toList true
  | _ => false

def exhausted : CExpr → Bool
  | .field state ['e','x','h','a','u','s','t','e','d'] false => recordField state "ctx".toList "S".toList true
  | _ => false

def readsElement (expr : CExpr) (array element : Name) : Bool :=
  match expr with
  | .index source (.identifier index) => recordField source array "items".toList false && index == element
  | _ => false

def width (type : CType) (name : String) : Bool := type.name == name.toList && type.pointers == 0

def testTick : CStatement → Bool
  | .branch (.unary .not (.call f [store])) [.break] [] => f == "tb_work_tick".toList && storeReference store
  | _ => false

def helperTick (returnsBool : Bool) : CStatement → Bool
  | .branch (.unary .not (.call f [store])) [.return (some failed)] [] =>
    f == "tb_work_tick".toList && storeReference store &&
      (match failed with
      | .bool false => returnsBool
      | .identifier ['T','B','_','N','O','N','E'] => !returnsBool
      | _ => false)
  | _ => false

def jumpTo (target : Option Name) : CStatement → Option CExpr
  | .branch condition [.jump name] [] => if target == some name then some condition else none
  | _ => none

def nullCheck (name : Name) : CExpr → Bool
  | .binary .eq (.identifier value) (.identifier ['T','B','_','N','O','N','E']) => value == name
  | _ => false

def word : CExpr → Option Nat
  | .decimal value | .unsignedInteger value => some value
  | _ => none

def tupleCheck (name : Name) (arity : Nat) : CExpr → Bool
  | .unary .not (.call f [store,.identifier value,.unsignedInteger count]) =>
    f == "tb_has_results".toList && storeReference store && value == name && count == arity
  | _ => false

def successCheck (name : Name) : CExpr → Bool
  | .binary .ne (.identifier value) (.identifier ['T','B','_','M','E','M','O','_','O','K']) => value == name
  | _ => false

def resultCheck (name : Name) (arity : Nat) : CExpr → Bool :=
  match arity with | 0 => successCheck name | 1 => nullCheck name | _ => tupleCheck name arity

def tupleReplyGuard (target : Option Name) (name : Name) (arity : Nat) (statement : CStatement) : Bool :=
  ((jumpTo target statement).map (tupleCheck name arity)).getD false

theorem tupleReplyGuard_exact {target : Option Name} {name : Name} {arity : Nat} {statement : CStatement}
    (checked : tupleReplyGuard target name arity statement = true) :
    ∃ store label, storeReference store = true ∧ target = some label ∧
      statement = .branch (.unary .not (.call "tb_has_results".toList [store,.identifier name,.unsignedInteger arity]))
        [.jump label] [] := by
  unfold tupleReplyGuard jumpTo at checked
  split at checked
  next condition label =>
    by_cases destination : target = some label
    · simp only [beq_iff_eq, destination, ite_true, Option.map_some, Option.getD_some] at checked
      unfold tupleCheck at checked
      split at checked
      next function store value count =>
        simp only [Bool.and_eq_true, beq_iff_eq] at checked
        obtain ⟨⟨⟨rfl, ambient⟩, rfl⟩, rfl⟩ := checked
        exact ⟨store, label, ambient, destination, rfl⟩
      next => contradiction
    · simp [destination] at checked
  next => contradiction

def exhaustedGuard (target : Option Name) (statement : CStatement) : Bool :=
  ((jumpTo target statement).map exhausted).getD false

def numericLocal (kind : Char) (name : Name) : Bool :=
  match name with | first :: rest => first == kind && (decimalChars? rest).isSome | _ => false

def termPrimitive (name : Name) : Bool := (#["TB_INT", "TB_INT_VAL", "TB_IS_INT", "TB_BVAR",
    "TB_BVAR_VAL", "TB_IS_BVAR", "TB_IS_NODE", "TB_IS_SYM", "TB_SYM", "tb_kid", "tb_result_field",
    "tb_has_results",
    "tb_mk_lam", "tb_mk_lam_lift", "tb_mk1", "tb_mk2", "tb_mk3", "tb_intern", "tb_open1", "tb_close1",
    "tb_int_checked", "tb_match_miller1", "tb_match_lam_const", "tb_match_lam_text"].map String.toList).contains name

/-- Exclude a hidden scheduler operation in an operand expression. Local
deterministic calls and construction of ordinary terms stay available. -/
def operand (singles : List Name) (expr : CExpr) (host : Bool) : Bool :=
  match expr with
  | .identifier _ | .decimal _ | .unsignedInteger _ | .bool _ | .null => true
  | .unary op term => (op == .not || op == .address || op == .negate) && operand singles term host
  | .cast _ term | .castPointeeConst _ term | .field term _ _ => operand singles term host
  | .binary _ left right | .index left right => operand singles left host && operand singles right host
  | .aggregate type items => (type.name == termArray || type.name == constTermArray) &&
      items.attach.all (fun item => operand singles item.val host)
  | .call f args => (termPrimitive f || singles.contains f || (host && f == closedMiss)) &&
      args.attach.all (fun arg => operand singles arg.val host)
  | _ => false
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have small := List.sizeOf_lt_of_mem item.property
    omega
  · have small := List.sizeOf_lt_of_mem arg.property
    omega

def ordinary (singles : List Name) (target : Option Name) (host : Bool) : CStatement → Bool
  | .declare type name value => width type "TbTerm" && (numericLocal 't' name || numericLocal 'v' name) &&
      operand singles value host
  | .effect (.cast type (.identifier name)) => width type "void" && numericLocal 'v' name
  | .branch condition [.jump name] [] => target == some name && !exhausted condition && operand singles condition host
  | _ => false

def indexedCount (arity : Nat) (expr : CExpr) : Bool := word expr == some arity

def yieldsLocal (value : Name) (call : CStatement) : Bool :=
  match call with
  | .effect (.call f [calls,.identifier ['e','n','t','r','y'],argument]) =>
    f == "tb_call_yield".toList && recordField calls "ctx".toList "calls".toList true &&
      named argument value
  | _ => false

def packedFields (singles : List Name) (arity : Nat) (target : Option Name)
    (build guard : CStatement) : Option (Name × List CExpr) := do
  let .declare type name (.call f [store,count,.aggregate array fields]) := build | none
  if width type "TbTerm" && name == "result".toList && f == "tb_pack_results".toList &&
      storeReference store && indexedCount arity count && width array "RuleC_TermArray" &&
      fields.length == arity && fields.all (fun field => operand singles field false) &&
      ((jumpTo target guard).map (nullCheck name)).getD false then
    some (name,fields)
  else none

/-- A direct tuple return uses the same pack and failure guard as a
publication, then returns the exact packed local. -/
def tupleReturn (singles : List Name) (arity : Nat) (target : Option Name) : List CStatement → Option (List CExpr)
  | [build, guard, .return (some value)] => do
    let (name, fields) ← packedFields singles arity target build guard
    if named value name then some fields else none
  | _ => none

private theorem packedFields_length {singles : List Name} {arity : Nat} {target : Option Name}
    {build guard : CStatement} {name : Name} {fields : List CExpr}
    (checked : packedFields singles arity target build guard = some (name,fields)) : fields.length = arity := by
  unfold packedFields at checked
  split at checked
  next type localName function store count array values =>
    split at checked
    next condition =>
      simp only [Option.some.injEq, Prod.mk.injEq] at checked
      rcases checked with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at condition
      exact condition.1.1.2
    next => contradiction
  next => contradiction

theorem tupleReturn_width {singles : List Name} {arity : Nat} {target : Option Name}
    {code : List CStatement} {fields : List CExpr}
    (checked : tupleReturn singles arity target code = some fields) : fields.length = arity := by
  unfold tupleReturn at checked
  split at checked
  next build guard value =>
    cases read : packedFields singles arity target build guard with
    | none => simp [read] at checked
    | some result =>
      obtain ⟨name, values⟩ := result
      simp only [read, bind, Option.bind_some] at checked
      split at checked
      · cases checked
        exact packedFields_length read
      · contradiction
  next => contradiction

def publication (singles : List Name) (arity : Nat) (target : Option Name) : List CStatement → Bool
  | [build, guard, sent] => ((packedFields singles arity target build guard).map (fun packed => yieldsLocal packed.1 sent)).getD false
  | [.effect (.call f [calls,.identifier ['e','n','t','r','y'],value])] =>
    f == "tb_call_yield".toList && recordField calls "ctx".toList "calls".toList true &&
      if arity = 0 then named value "TB_MEMO_OK".toList else arity == 1 && operand singles value false
  | _ => false

def scopeGuard (frame candidate : Name) : CExpr → Bool
  | .unary .not (.call f [store,value,owner]) => f == "tb_scope_returns".toList && storeReference store &&
    named value candidate && named owner frame
  | _ => false

/-- A result containing a local name cannot cross the return of its own
fresh frame. Read the result and the exact guard before publication. -/
def scopedReturn (singles : List Name) (arity : Nat) (target : Option Name) (frame : Name)
    (tabled : Bool) (statements : List CStatement) : Option (List CExpr) := do
  let result := "result".toList
  let properReturn (statement : CStatement) :=
    if tabled then yieldsLocal result statement
    else match statement with | .return (some value) => named value result | _ => false
  if arity = 1 then
    let [.declare type name value, guard, sent] := statements | none
    let some (.binary .or nullTest escape) := jumpTo target guard | none
    if width type "TbTerm" && name == result && operand singles value false && nullCheck result nullTest &&
        scopeGuard frame result escape && properReturn sent then some [value] else none
  else if arity > 1 then
    let [build,null,guard,sent] := statements | none
    let (_,fields) ← packedFields singles arity target build null
    if ((jumpTo target guard).map (scopeGuard frame result)).getD false && properReturn sent then
      some fields else none
  else none

def currentContext (expr : CExpr) : Bool := recordField expr "ctx".toList "context".toList true

def contextArguments (count : Nat) (value : CExpr) : Option (List CExpr) :=
  match value with
  | .null => if count = 0 then some [] else none
  | .aggregate type fields => if type.name == constTermArray && type.pointers == 0 && fields.length == count then
      some fields else none
  | _ => none

inductive ContextEdit where
  | assume (family : Nat) (route : Route) (inputs outputs : List CExpr)
  | reset (families : List Nat)

structure ScopedCall where
  edits : List ContextEdit
  invocation : CStatement
  following : List CStatement

def opensContext : CStatement → Bool
  | .declare type _ origin => width type "TbTerm" && currentContext origin
  | _ => false

def readContextEdit (routes : List Route) (target : Option Name) (context : Name) :
    CStatement → Except String (Option ContextEdit)
  | .assign destination (.call f [store, prior, .aggregate type values, count]) => do
    unless f == "tb_context_reset".toList && storeReference store && named destination context &&
        named prior context && type.name == familyArray && type.pointers == 0 && !values.isEmpty &&
        word count == some values.length do throw "invalid C scope reset"
    let some families := values.mapM word | throw "non-numeric assumption family in C scope reset"
    return some (.reset families)
  | .branch (.unary .not (.call f [store, .unary .address destination, family, mode, count, input, result])) [.jump failed] [] => do
    unless f == "tb_context_with".toList && target == some failed && storeReference store &&
        named destination context do throw "C scope addition writes another context or takes a different failure path"
    let some familyId := word family | throw "non-numeric C assumption family"
    let some modeId := word mode | throw "non-numeric C assumption mode"
    let some called := routes.find? (·.id == modeId) | throw "unknown C assumption target mode"
    let some offset := called.assumptionOffset | throw "C scope addition targets an unassumed judgment"
    let some width := word count | throw "non-numeric C assumption key width"
    unless width + offset == called.inputs do throw "C assumption key has the wrong semantic width"
    let some inputs := contextArguments width input | throw "invalid ordered C assumption operands"
    let outputs ← match called.outputs with
      | 0 => if named result "TB_MEMO_OK".toList then pure [] else throw "invalid C zero-output assumption"
      | 1 => pure [result]
      | n => do
        let .call pack [arena, count, .aggregate type fields] := result | throw "C assumption tuple has no checked layout"
        unless pack == "tb_pack_results".toList && storeReference arena && word count == some n &&
            type.name == constTermArray && type.pointers == 0 && fields.length == n do
          throw "C assumption tuple has another field count or arena"
        pure fields
    return some (.assume familyId called inputs outputs)
  | _ => pure none

def contextEdits (routes : List Route) (target : Option Name) (context : Name) :
    List CStatement → Except String (List ContextEdit × List CStatement)
  | [] => pure ([],[])
  | statement :: rest => do
    let some edit ← readContextEdit routes target context statement | return ([],statement :: rest)
    let (later,after) ← contextEdits routes target context rest
    return (edit :: later,after)

/-- A context is built in a private local, installed around exactly one
judgment call, and restored before its result is inspected. -/
def readScopedCall (routes : List Route) (target : Option Name) (code : List CStatement) : Except String ScopedCall := do
  let .declare type context original :: rest := code | throw "missing C context local"
  unless width type "TbTerm" && currentContext original do throw "C scope starts from a different context"
  let (edits,tail) ← contextEdits routes target context rest
  let .declare savedType saved before :: .assign install value :: invocation :: .assign restore old :: after := tail
    | throw "C scoped call lacks a matched save, installation or restoration"
  unless !edits.isEmpty && width savedType "TbTerm" && saved != context && currentContext before &&
      currentContext install && named value context && currentContext restore && named old saved do
    throw "C scoped call reinstalls a different caller context"
  let .declare _ _ (.call _ _) := invocation | throw "C scope contains something besides a single judgment invocation"
  return ⟨edits,invocation,after⟩

structure ScopeFrame where
  rule : Nat
  owner : Name
  slots : List Name
  remaining : List CStatement

def opensFrame : CStatement → Bool
  | .declare _ _ (.call f _) => f == "tb_scope_frame".toList
  | _ => false

def scopeSlots (frame : Name) (ordinal : Nat) : List CStatement → Except String (List Name × List CStatement)
  | [] => pure ([],[])
  | (.declare type name (.call f [arena, owner, slot])) :: .effect (.cast castType mention) :: rest =>
    if f == "tb_scope_name".toList then do
      unless width type "TbTerm" && storeReference arena && named owner frame && word slot == some ordinal &&
          width castType "void" && named mention name do throw "C scope uses a different fresh-name slot or frame"
      let (later,remaining) ← scopeSlots frame (ordinal+1) rest
      return (name :: later,remaining)
    else pure ([], .declare type name (.call f [arena, owner, slot]) :: .effect (.cast castType mention) :: rest)
  | statements => pure ([],statements)

def readScopeFrame (arity : Nat) (code : List CStatement) : Except String ScopeFrame := do
  let .declare type frame (.call f [arena,ctx,rule,count,arguments]) :: rest := code | throw "missing C scope frame"
  let some identity := word rule | throw "C scope frame lacks a rule identity"
  let some key := contextArguments arity arguments | throw "C scope frame lacks the full entry key"
  unless width type "TbTerm" && f == "tb_scope_frame".toList && storeReference arena && currentContext ctx &&
      identity < 2 ^ 32 && word count == some arity &&
      (key.zip (forwarded arity)).all (fun (operand,name) => named operand name.toList) do
    throw "C scope frame uses a different context or ordered input key"
  let (slots,remaining) ← scopeSlots frame 0 rest
  unless !slots.isEmpty && (frame :: slots).Nodup do throw "missing or repeated C fresh-name local"
  return ⟨identity,frame,slots,remaining⟩

structure Site where
  mode : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, Repr

def trailingLabel (statements : List CStatement) : Option Name × List CStatement :=
  match statements.reverse with
  | .empty :: .label name :: rest => (some name,rest.reverse)
  | _ => (none,statements)

def counterReads (array name : Name) : CExpr → Bool
  | .binary .lt (.identifier counter) length => counter == name && recordField length array "len".toList false
  | _ => false

def counterIncrements (name : Name) : CExpr → Bool
  | .unary .increment (.identifier counter) => counter == name
  | _ => false

def frees (name : Name) : CStatement → Bool
  | .effect (.call f [.unary .address (.identifier array)]) => f == "tb_list_free".toList && array == name
  | _ => false

structure SearchLoop where
  site : Site
  retry : Name
  candidate : Name
  arguments : List CExpr
  body : List CStatement

def readSearch (stem : String) (routes : List Route) (singles : List Name)
    (vector : Name) (callee : Name) (args : List CExpr) (loop cleanup : CStatement) :
    Except String SearchLoop := do
  let some called := routes.find? (fun route => (askName stem route.name).toList == callee)
    | throw "the reply loop calls a function outside the checked mode table"
  let .identifier ['c','t','x'] :: arguments := args | throw "reply loop passes the wrong runtime context"
  unless arguments.length == called.inputs && arguments.all (fun argument => operand singles argument false) do
    throw "reply loop has the wrong operand width or an extra runtime action"
  let .forLoop counter index initial condition increment body := loop | throw "reply read has no ordered loop"
  unless width counter "uint32_t" && word initial == some 0 && counterReads vector index condition &&
      counterIncrements index increment && frees vector cleanup do
    throw "reply iteration changes its bounds, increment or cleanup"
  let (target,statements) := trailingLabel body
  let some retry := target | throw "reply loop lacks a local retry label"
  let tick :: .declare type candidate value :: guard :: rest := statements
    | throw "reply loop lacks its candidate charge or tuple layout test"
  unless testTick tick && width type "TbTerm" && readsElement value vector index &&
      ((jumpTo target guard).map (resultCheck candidate called.outputs)).getD false do
    throw "reply iteration does not charge and read the selected candidate before matching"
  return ⟨⟨called.name,called.inputs,called.outputs⟩,retry,candidate,arguments,rest⟩

def control (stem : String) (routes : List Route) (singles : List Name) (arity : Nat) :
    Nat → Option Name → Bool → List CStatement → Except String (List Site)
  | 0, _, _, _ => throw "C clause control consumed its finite syntax budget"
  | fuel + 1, target, inside, code => do
    if !inside && publication singles arity target code then return []
    let statement :: rest := code | throw "generated C clause has no publication"
    if inside && exhaustedGuard target statement && publication singles arity target rest then return []
    if let .declare type vector (.call callee args) := statement then
      if width type "TbList" then
        let [loop, cleanup] := rest | throw "incomplete reply loop in the generated C clause"
        let frame ← readSearch stem routes singles vector callee args loop cleanup
        unless target != some frame.retry do throw "a nested candidate shares its enclosing failure label"
        return frame.site :: (← control stem routes singles arity fuel (some frame.retry) true frame.body)
    unless ordinary singles target true statement do throw "unexpected statement in the generated C clause"
    control stem routes singles arity fuel target inside rest

def rule (stem : String) (routes : List Route) (singles : List Name) (arity fuel : Nat)
    (statements : List CStatement) : Except String (List Site) := do
  let (target,body) := trailingLabel statements
  control stem routes singles arity fuel target false body

/-- Recover the operand of the native short-circuit node test. -/
def nodeTest : CExpr → Option Name
  | .call ['T','B','_','I','S','_','N','O','D','E'] [.identifier name] => some name
  | _ => none

/-- The guarded branch dereferences the same operand whose node bit it tests. -/
def taggedTest (expression : CExpr) : Option (Name × CExpr) := do
  let .binary .and test (.binary .eq selector label) := expression | none
  let operand ← nodeTest test
  let some (.identifier base) := nodeTag selector | none
  if operand == base then some (operand,label) else none

inductive CaseCondition where
  | branch (test : CExpr) (taken : Bool)
  | project (target subject : Name) (index : Nat)
  | selected (selector label : CExpr)
  | otherwise (selector : CExpr) (labels : List CExpr)

structure ClauseBlock where
  path : List CaseCondition
  statements : List CStatement

def guardedSelector (path : List CaseCondition) (selector : CExpr) : Bool :=
  match nodeTag selector with
  | none => true
  | some (.identifier operand) => path.any fun
    | .branch test true => nodeTest test == some operand || ((taggedTest test).map Prod.fst) == some operand
    | _ => false
  | some _ => false

def beforeBreak (statements : List CStatement) : Except String (List CStatement) :=
  match statements.reverse with
  | .break :: earlier => pure earlier.reverse
  | _ => throw "generated switch case can fall through to another clause"

def ruleBlocks : Nat → List CaseCondition → List CStatement → Except String (List ClauseBlock)
  | _, _, [] => pure []
  | 0, _, _ => throw "C dispatch exhausted its finite syntax budget"
  | fuel + 1, path, statement :: rest => do
    match statement with
    | .declare type target (.call ['t','b','_','k','i','d'] [store,.identifier subject,index]) =>
      unless width type "TbTerm" && storeReference store do throw "invalid dispatcher child binding"
      let some ordinal := word index | throw "dispatcher child index is not a native ordinal"
      unless ordinal < 2 ^ 32 do throw "dispatcher child index exceeds its native width"
      let children ← ruleBlocks fuel (.project target subject ordinal :: path) rest
      if children.isEmpty then throw "dispatcher child binding has no clause path" else return children
    | statement =>
      let rules ← match statement with
        | .block statements => pure [⟨path.reverse,statements⟩]
        | .branch condition yes no => do
          unless (nodeTest condition).isSome || (taggedTest condition).isSome do
            throw "unsupported C head discriminator"
          pure ((← ruleBlocks fuel (.branch condition true :: path) yes) ++
            (← ruleBlocks fuel (.branch condition false :: path) no))
        | .switch selector branches otherwise => do
          unless operand [] selector false do throw "constructor dispatch has a runtime action"
          unless guardedSelector path selector do throw "constructor switch reads an unchecked node tag"
          let cases ← branches.mapM (fun (label,body) => do
            ruleBlocks fuel (.selected selector label :: path) (← beforeBreak body))
          let tail ← if otherwise.isEmpty then pure [] else
            ruleBlocks fuel (.otherwise selector (branches.map Prod.fst) :: path) (← beforeBreak otherwise)
          pure (cases.flatten ++ tail)
        | .empty => pure []
        | _ => throw "unexpected statement outside an emitted rule block"
      return rules ++ (← ruleBlocks fuel path rest)

def directDefinitions (stem : String) (definitions : List Definition) : List Definition :=
  definitions.filter fun f => f.name.startsWith (stem ++ "_fn_ask_") && f.result.name != "TbList".toList

def readModeBlocks (stem : String) (definitions : List Definition) (owner : Route) :
    Except String (Nat × List ClauseBlock) := do
  let defn ← Definition.lookup definitions s!"{stem}_derive_{owner.id}"
  let body ← bodyCode stem owner defn
  let statements ← readStatements stem body
  let fuel := body.length + 1
  return (fuel,← ruleBlocks fuel [] statements)

def readMode (stem : String) (definitions : List Definition) (routes : List Route) (owner : Route) :
    Except String (List (List Site)) := do
  let (fuel,blocks) ← readModeBlocks stem definitions owner
  let singles := (directDefinitions stem definitions).map (·.name.toList)
  blocks.mapM (fun block => rule stem routes singles owner.outputs fuel block.statements)

def directDefault (returnsBool : Bool) : CStatement → Bool
  | .return (some (.bool false)) => returnsBool
  | .return (some (.identifier ['T','B','_','N','O','N','E'])) => !returnsBool
  | _ => false

def directRule (singles : List Name) (arity : Nat) (statements : List CStatement) : Bool :=
  let (target,body) := trailingLabel statements
  if arity > 1 then
    match body.reverse with
    | returned :: guard :: build :: earlier =>
      (tupleReturn singles arity target [build, guard, returned]).isSome && earlier.all (ordinary singles target false)
    | _ => false
  else
    match body.reverse with
    | .return (some result) :: earlier =>
      (if arity = 0 then match result with | .bool true => true | _ => false
       else operand singles result false) && earlier.all (ordinary singles target false)
    | _ => false

def directClauses (stem : String) (clauses : List Clause) (definition : Definition) : List Clause :=
  clauses.filter fun clause => askName stem clause.mode == definition.name

def directSignature (stem : String) (signatures : List PrivateCalls.Execution.ClauseSchedule.Mode) (callee : String) :
    Except String PrivateCalls.Execution.ClauseSchedule.Mode := do
  let [mode] := signatures.filter (fun mode => !mode.nondet && askName stem mode.name == callee) |
    throw s!"no unique authored direct signature for {callee}"
  unless mode.outputs < 256 do throw s!"direct result width exceeds its native tuple field for {callee}"
  return mode

theorem directSignature_qualifies {stem : String} {signatures : List PrivateCalls.Execution.ClauseSchedule.Mode}
    {callee : String} {mode : PrivateCalls.Execution.ClauseSchedule.Mode}
    (read : directSignature stem signatures callee = .ok mode) :
    mode ∈ signatures ∧ mode.nondet = false ∧ askName stem mode.name = callee ∧ mode.outputs < 256 := by
  unfold directSignature at read
  split at read
  next candidate found =>
    by_cases fits : candidate.outputs < 256
    · simp [fits] at read
      have same := Except.ok.inj (show Except.ok candidate = .ok mode from read)
      subst candidate
      have present : mode ∈ signatures.filter (fun item => !item.nondet && askName stem item.name == callee) := by
        simp [found]
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at present
      exact ⟨present.1, present.2.1, present.2.2, fits⟩
    · simp [fits] at read
  next => contradiction

/-- Read the paid entry, clause blocks and typed default of a direct helper. -/
def readDirectLayout (stem : String) (signatures : List PrivateCalls.Execution.ClauseSchedule.Mode)
    (clauses : List Clause)
    (definition : Definition) : Except String (List ClauseBlock) := do
  let signature ← directSignature stem signatures definition.name
  let returnsBool := signature.outputs == 0
  unless width definition.result (if returnsBool then "bool" else "TbTerm") do throw "invalid direct judgment result type"
  let runtime :: parameters := definition.parameters | throw "direct judgment lacks a runtime context"
  unless runtime.parameter.name == "ctx".toList && runtime.parameter.type.name == (stem ++ "_Ctx").toList &&
      runtime.parameter.type.pointers == 1 && !runtime.pointeeConst &&
      parameters.all (fun port => width port.parameter.type "TbTerm" && !port.pointeeConst) &&
      parameters.map (·.parameter.name) == (forwarded signature.inputs).map String.toList do
    throw "invalid direct judgment input ports"
  let expected := directClauses stem clauses definition
  unless expected.all (fun clause => clause.inputs.length == signature.inputs && clause.outputs.length == signature.outputs) do
    throw "direct judgment signature disagrees with its clauses"
  let statements ← readStatements stem definition.body
  let tick :: entered := statements | throw "direct judgment has no initial charge"
  unless helperTick returnsBool tick do throw "direct judgment does not charge before selecting a clause"
  let default_ :: swapped := entered.reverse | throw "direct judgment lacks a default return"
  unless directDefault returnsBool default_ do throw "wrong direct default return"
  ruleBlocks (definition.body.length + 1) [] swapped.reverse

/-- Direct calls pay once on entry, then select a matching return or the
typed default. They cannot open a reply loop or publish into a table. -/
def readDirectBlocks (stem : String) (definitions : List Definition) (signatures : List PrivateCalls.Execution.ClauseSchedule.Mode)
    (clauses : List Clause) (definition : Definition) : Except String (List ClauseBlock) := do
  let signature ← directSignature stem signatures definition.name
  let blocks ← readDirectLayout stem signatures clauses definition
  let singles := (directDefinitions stem definitions).map (·.name.toList)
  unless blocks.all (fun block => directRule singles signature.outputs block.statements) do
    throw "direct clause bypasses its local return or contains a table operation"
  return blocks

def readDirect (stem : String) (definitions : List Definition) (signatures : List PrivateCalls.Execution.ClauseSchedule.Mode)
    (clauses : List Clause)
    (definition : Definition) : Except String Nat :=
  (readDirectBlocks stem definitions signatures clauses definition).map List.length

def compiledSites (clauses : List Clause) (owner : Route) : List (List Site) :=
  (clauses.filter (·.mode == owner.name)).map fun clause =>
    (clause.scheduled.filter (·.kind == .search)).map fun pre =>
      ⟨pre.predicate,pre.inputs.length,pre.outputs.length⟩

structure Checked {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) : Prop where
  controls : ∀ route ∈ driver.routes,
    readMode stem driver.definitions driver.routes route = .ok (compiledSites verified.compiled route)
  direct : ∀ definition ∈ directDefinitions stem driver.definitions,
    readDirect stem driver.definitions driver.signatures verified.compiled definition =
      .ok (directClauses stem verified.compiled definition).length

def checkRoutes {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) : (routes : List Route) → Except String (PLift (∀ route ∈ routes,
      readMode stem driver.definitions driver.routes route = .ok (compiledSites verified.compiled route)))
  | [] => pure ⟨by simp⟩
  | route :: rest => do
    match seen : readMode stem driver.definitions driver.routes route with
    | .error reason => throw s!"{route.name}: {reason}"
    | .ok actual =>
      if agrees : actual = compiledSites verified.compiled route then
        let later ← checkRoutes driver verified rest
        return ⟨by
          intro member present
          rcases List.mem_cons.mp present with same | inRest
          · subst member
            exact seen.trans (congrArg Except.ok agrees)
          · exact later.down member inRest⟩
      else throw s!"{route.name}: C reply sites disagree with the complete ordered clause schedule"

def checkDirect {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) : (definitions : List Definition) →
    Except String (PLift (∀ definition ∈ definitions,
      readDirect stem driver.definitions driver.signatures verified.compiled definition =
        .ok (directClauses stem verified.compiled definition).length))
  | [] => pure ⟨by simp⟩
  | definition :: rest => do
    match actual : readDirect stem driver.definitions driver.signatures verified.compiled definition with
    | .error reason => throw s!"{definition.name}: {reason}"
    | .ok count =>
      if complete : count = (directClauses stem verified.compiled definition).length then
        let later ← checkDirect driver verified rest
        return ⟨by
          intro member present
          rcases List.mem_cons.mp present with same | inRest
          · subst member
            exact actual.trans (congrArg Except.ok complete)
          · exact later.down member inRest⟩
      else throw s!"{definition.name}: C omits or repeats a direct clause"

def check {stem source paper schedule : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) : Except String (PLift (Checked driver verified)) := do
  let evidence ← checkRoutes driver verified driver.routes
  let helpers ← checkDirect driver verified (directDefinitions stem driver.definitions)
  return ⟨⟨evidence.down,helpers.down⟩⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.ReplyLoops
