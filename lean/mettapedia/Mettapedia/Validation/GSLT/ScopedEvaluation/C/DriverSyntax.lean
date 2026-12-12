module

public import Mettapedia.Tools.Formats.GSLT.ClauseSchedule
public import Mettapedia.Tools.Formats.GSLT.CTranslationUnit
import all Batteries.Data.Except
public import Batteries.Data.Except

/-! # Source validation of RuleC's private-call routing

Read the generated translation unit with the native C lexer. Compare the
complete query driver and table wrappers against the control protocol, and
match every selected body and its incoming ports to the authored inventory.
The recorded clause schedule and the C source have separate inputs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverSyntax

open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
open PrivateCalls.Execution.ClauseSchedule (TableMode tableModes)

def askName (stem name : String) : String := stem ++ "_fn_ask_" ++ name.replace "-" "_"

def modeName (stem : String) (mode : Nat) : String := s!"{stem}_derive_{mode}"

def forwarded (arity : Nat) : List String := (List.range arity).map fun index => s!"a{index}"

structure Route where
  id : Nat
  name : String
  inputs : Nat
  outputs : Nat
  assumptionOffset : Option Nat := none
  deriving DecidableEq, Repr

def packedArgs (arity : Nat) : String :=
  if arity = 0 then "NULL" else "(TbTerm[]){" ++ String.intercalate ", " (forwarded arity) ++ "}"

def readWrapper (stem : String) (mode : TableMode) (definition : Definition) : Except String Route := do
  unless definition.name = askName stem mode.name && definition.result = ctype "TbList" &&
      definition.parameters = parameter (stem ++ "_Ctx") "ctx" 1 ::
        (forwarded mode.inputs).map (parameter "TbTerm" ·) do
    throw s!"wrong input ports in the table wrapper for {mode.name}"
  let start := [ident "return",ident (stem ++ "_query"),.punctuation ['('],ident "ctx",.punctuation [',']]
  unless definition.body.take start.length = start do throw s!"{mode.name} does not call the table driver"
  let some number := definition.body[start.length]? | throw "missing native graph mode"
  let some id := nativeUInt number | throw "native graph mode is not a representable unsigned word"
  let expected ← tokens s!"return {stem}_query(ctx, {id}u, {mode.inputs}u, {packedArgs mode.inputs});"
  unless definition.body = expected do throw s!"{mode.name} changes the ordered forwarded operands"
  return ⟨id,mode.name,mode.inputs,mode.outputs,mode.assumptionOffset⟩

def inputsText (route : Route) : String :=
  "(void)ctx; (void)entry;\n" ++
    (route.assumptionOffset.map fun offset => s!"tb_context_answers(&ctx->S, ctx->calls, entry, {offset}u);\n").getD "" ++
    String.intercalate "\n" ((List.range route.inputs).map fun index =>
      s!"TbTerm a{index} = entry->inputs[{index}]; (void)a{index};")

def bodyCode (stem : String) (route : Route) (definition : Definition) : Except String (List Token) := do
  unless definition.name = modeName stem route.id && definition.result = ctype "void" &&
      definition.parameters = [parameter (stem ++ "_Ctx") "ctx" 1, parameter "TbCallEntry" "entry" 1] do
    throw s!"wrong C body signature for {route.name}"
  let initial ← tokens (inputsText route)
  unless definition.body.take initial.length = initial do
    throw s!"{route.name} reads different native input slots or assumption offset"
  return definition.body.drop initial.length

def caseText (stem : String) (route : Route) : String :=
  s!"case {route.id}: {modeName stem route.id}(ctx, entry); break;"

/-- The native driver tests exhaustion before polling, charges before setting
the active entry, and selects the matched mode. In a context-bearing program
the selected context is installed for the call and the saved one restored. -/
def driverText (stem : String) (withContext : Bool) (routes : List Route) : String :=
  "TbTerm context = " ++ (if withContext then "ctx->context;" else "TB_NONE;") ++ "
  if (ctx->calls) {
    TbCallEntry *entry = tb_call_request(ctx->calls, mode, arity, args, context);
    return tb_list_copy(&entry->answers);
  }
  TbCallTable table = {0};
  ctx->calls = &table;
  TbCallEntry *root = tb_call_request(&table, mode, arity, args, context);
  TbCallEntry *entry;
  while (!ctx->S.exhausted && (entry = tb_call_poll(&table))) {
    if (!tb_work_tick(&ctx->S)) break;
    table.active = entry;
  " ++ (if withContext then "ctx->context = entry->context;" else "") ++ "
    switch (entry->mode) {" ++ String.intercalate "\n" (routes.map (caseText stem)) ++ "}
  }
  ctx->calls = NULL;" ++ (if withContext then "ctx->context = context;" else "") ++ "
  return tb_call_finish(&table, root);"

def driverParameters (stem : String) : List CQualifiedParameter :=
  [parameter (stem ++ "_Ctx") "ctx" 1, parameter "uint32_t" "mode", parameter "uint32_t" "arity",
    parameter "TbTerm" "args" 1 true]

structure Driver (stem source paper : String) where
  definitions : List Definition
  signatures : List PrivateCalls.Execution.ClauseSchedule.Mode
  modes : List TableMode
  code : Definition
  contextual : Bool
  routes : List Route
  sourceRead : readSource stem source = .ok definitions
  signatureRead : PrivateCalls.Execution.ClauseSchedule.modeSignatures paper = .ok signatures
  independent : tableModes paper = .ok modes
  lookup : Definition.lookup definitions (stem ++ "_query") = .ok code
  signature : code.result = ctype "TbList" ∧ code.parameters = driverParameters stem
  checkedBody : tokens (driverText stem contextual routes) = .ok code.body
  unique : (routes.map Route.id).Nodup
  wrappers : List.Forall₂ (fun mode route => ∃ definition ∈ definitions,
    readWrapper stem mode definition = .ok route) modes routes
  bodies : ∀ route ∈ routes, ∃ definition ∈ definitions, ∃ body, bodyCode stem route definition = .ok body

theorem find_live {definitions : List Definition} {name : String} {definition : Definition}
    (found : Definition.lookup definitions name = .ok definition) : definition ∈ definitions := by
  unfold Definition.lookup at found
  cases same : definitions.find? (·.name == name) with
  | none => simp [same] at found
  | some member =>
      have equality : member = definition := by simpa [same] using found
      exact equality ▸ List.mem_of_find?_eq_some same

def readRoutes (stem : String) (definitions : List Definition) (modes : List TableMode) :
    Except String {routes : List Route // List.Forall₂ (fun mode route => ∃ definition ∈ definitions,
      readWrapper stem mode definition = .ok route) modes routes} :=
  match modes with
  | [] => pure ⟨[],.nil⟩
  | mode :: rest => do
      match found : Definition.lookup definitions (askName stem mode.name) with
      | .error reason => throw reason
      | .ok definition =>
        match checked : readWrapper stem mode definition with
        | .error reason => throw reason
        | .ok route =>
          let ⟨tail, authorities⟩ ← readRoutes stem definitions rest
          return ⟨route :: tail,.cons ⟨definition,find_live found,checked⟩ authorities⟩

def readBodySlots (stem : String) (definitions : List Definition) (routes : List Route) :
    Except String (PLift (∀ route ∈ routes, ∃ definition ∈ definitions, ∃ body,
      bodyCode stem route definition = .ok body)) :=
  match routes with
  | [] => pure ⟨by simp⟩
  | route :: rest => do
      match found : Definition.lookup definitions (modeName stem route.id) with
      | .error reason => throw reason
      | .ok definition =>
        match checked : bodyCode stem route definition with
        | .error reason => throw reason
        | .ok body =>
          let later ← readBodySlots stem definitions rest
          return ⟨by
            intro candidate member
            rcases List.mem_cons.mp member with rfl | inRest
            · exact ⟨definition,find_live found,body,checked⟩
            · exact later.down candidate inRest⟩

def checkDriver (stem source paper : String) (contextual : Bool := false) :
    Except String (Driver stem source paper) := do
  match sourceRead : readSource stem source, written : PrivateCalls.Execution.ClauseSchedule.modeSignatures paper with
  | .error reason, _ | _, .error reason => throw reason
  | .ok definitions, .ok signatures =>
    let modes := PrivateCalls.Execution.ClauseSchedule.selectTableModes signatures
    let contextual := contextual || modes.any (·.assumptionOffset.isSome)
    have independent : tableModes paper = .ok modes := by simp only [tableModes, written, Except.map, modes]
    match found : Definition.lookup definitions (stem ++ "_query") with
    | .error reason => throw reason
    | .ok code =>
      let ⟨routes,wrappers⟩ ← readRoutes stem definitions modes
      let bodies ← readBodySlots stem definitions routes
      if signature : code.result = ctype "TbList" ∧ code.parameters = driverParameters stem then
        if shared : tokens (driverText stem contextual routes) = .ok code.body then
          if unique : (routes.map Route.id).Nodup then
            return ⟨definitions,signatures,modes,code,contextual,routes,sourceRead,written,independent,found,signature,shared,
              unique,wrappers,bodies.down⟩
          else throw "two authored modes select the same native branch"
        else throw "generated C query driver differs from the private-call protocol"
      else throw "generated C query driver has the wrong signature"

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.DriverSyntax
