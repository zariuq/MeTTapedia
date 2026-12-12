module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule
public import Lean.Data.Json.Parser

/-! # Syntax of authored clauses and compiled schedules -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Lean (Json)

def unescapeQuoted : List Char → Except String (List Char)
  | [] => pure []
  | ['\\'] => throw "unfinished escape in authored private evaluator literal"
  | '\\' :: escape :: rest => do
    let decoded ← match escape with
      | 'n' => pure '\n'
      | 't' => pure '\t'
      | '"' | '\\' => pure escape
      | _ => throw "unsupported escape in authored private evaluator literal"
    return decoded :: (← unescapeQuoted rest)
  | first :: rest => return first :: (← unescapeQuoted rest)

def authoredLiterals : SExpr → Except String SExpr
  | .atom token => do
    if token == "@native-scope-slot" then throw "reserved private scope-slot syntax"
    match token.toList with
    | '"' :: quoted =>
      let '"' :: reversed := quoted.reverse | throw "unterminated authored private evaluator literal"
      return quotedSymbol (String.ofList (← unescapeQuoted reversed.reverse))
    | _ => pure (.atom token)
  | .list fields => return .list (← fields.attach.mapM fun child => authoredLiterals child.val)
termination_by value => sizeOf value
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

def readTerm (wire : Json) : Except String SExpr := do
  match wire with
  | .str atom => pure (.atom atom)
  | .arr fields => return .list (← fields.attach.mapM fun child => readTerm child.val).toList
  | .obj fields => do
    match fields.toList with
    | [("string", .str text)] => return quotedSymbol text
    | [("name", slot)] => return scopedName (← slot.getNat?)
    | _ => throw "unsupported operand in compiled private evaluator clause"
  | _ => throw "unsupported operand in compiled private evaluator clause"
termination_by sizeOf wire
decreasing_by
  have smaller := Array.sizeOf_lt_of_mem child.property
  simp_wf
  omega

def readTerms (wire : Json) : Except String (List SExpr) := do
  (← wire.getArr?).toList.mapM readTerm

def readScopeChange (wire : Json) : Except String ScopeChange := do
  match (← wire.getArr?).toList with
  | [.str "with",family,.str judgment,inputs,outputs] =>
    return .assume (← family.getNat?) judgment (← readTerms inputs) (← readTerms outputs)
  | [.str "reset",families] =>
    return .reset (← (← families.getArr?).toList.mapM Json.getNat?)
  | _ => throw "unsupported compiled context change"

def readPremise (fields : List Json) : Except String Premise := do
  match fields with
  | [.str "check",ordinal,.arr #[.str op,left,right]] =>
    unless op == "=" || op == "/=" do throw "guard outside the private evaluator's comparison fragment"
    return ⟨.check,← ordinal.getNat?,op,[← readTerm left,← readTerm right],[],[]⟩
  | [.str kind,ordinal,.str predicate,input,output] =>
    let tag ← match kind with
      | "host" => if predicate == "closed-miss" then pure Kind.host else throw "unknown host probe"
      | "call" => pure .call
      | "search" => pure .search
      | "close" => pure .close
      | _ => throw "unsupported compiled premise"
    return ⟨tag,← ordinal.getNat?,predicate,← readTerms input,← readTerms output,[]⟩
  | [.str kind,ordinal,.str predicate,input,output,changes] =>
    let tag ← match kind with
      | "call" => pure Kind.call
      | "search" => pure Kind.search
      | _ => throw "a scoped premise must call a judgment"
    let scope ← (← changes.getArr?).toList.mapM readScopeChange
    return ⟨tag,← ordinal.getNat?,predicate,← readTerms input,← readTerms output,scope⟩
  | _ => throw "unsupported compiled premise"

def readHeader (fields : List Json) : Except String Clause := do
  let [.str "clause",.str label,.str mode,inputs,checks,reads,calls,absent,take,make,ask,fresh] := fields
    | throw "expected compiled clause header"
  let other ← [absent,take,make,ask].mapM Json.getNat?
  unless other.all (· == 0) do throw s!"{label}: compiled body outside the private evaluator's inference fragment"
  return ⟨label,mode,← readTerms inputs,← checks.getNat?,← reads.getNat?,← calls.getNat?,[],[],← fresh.getNat?⟩

def readSchedule (text : String) : Except String (List Clause) := do
  let mut clauses := #[]
  let mut current : Option Clause := none
  let mut premises := #[]
  for line in text.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let fields := (← (← Json.parse line).getArr?).toList
    match current with
    | none => current := some (← readHeader fields)
    | some clause =>
      match fields with
      | [.str "return",output] =>
        clauses := clauses.push {clause with scheduled := premises.toList,outputs := ← readTerms output}
        current := none
        premises := #[]
      | _ => premises := premises.push (← readPremise fields)
  unless current.isNone do throw "compiled schedule ends inside a clause"
  return clauses.toList

def readModesAndClauses (paper : String) : Except String (List Mode × List Family × List WrittenClause) := do
  let rows ← (Algorithms.MeTTa.Simple.Parser.parseSExprProgramWithDetailed MeTTailCore.MeTTaSyntax.he paper)
    |>.mapError (·.render)
  let mut modes : Array Mode := #[]
  let mut families : Array Family := #[]
  let mut clauses : Array WrittenClause := #[]
  let mut restrictFamilies : List String := []
  for (_, row) in rows do
    match row with
    | .list (.atom "mode" :: .atom name :: .list (.atom "in" :: inputs) :: rest) =>
      let outputArity := (rest.findSome? fun
        | .list (.atom "out" :: outputs) => some outputs.length
        | _ => none).getD 0
      modes := modes.push ⟨name,inputs.length,outputArity,rest.contains (.atom "nondet"),none⟩
      if rest.any (fun
        | .list (.atom "memo" :: _) | .list (.atom "via" :: _) => true
        | _ => false) then
        restrictFamilies := name :: restrictFamilies
    | .list [.atom "family", .atom name, .atom judgment] =>
      families := families.push ⟨name,judgment⟩
    | .list (.atom "infer" :: .atom label :: body) =>
      let .list (.atom mode :: arguments) :: .atom "---" :: prems := body.reverse
        | throw s!"{label}: expected inference conclusion"
      let premises ← prems.reverse.mapM authoredLiterals
      let arguments ← arguments.mapM authoredLiterals
      clauses := clauses.push ⟨label,premises,mode,arguments⟩
    | .list [.atom "native-binder", .atom "lam"] => pure ()
    | .list (.atom header :: _) =>
      unless ["store","prefix","host-rel","signature"].contains header do
        throw s!"{header}: declaration outside the private evaluator's inference fragment"
    | _ => throw "expected a private evaluator declaration"
  unless (modes.toList.map (·.name)).Nodup do throw "duplicate judgment in private evaluator"
  unless (families.toList.map (·.name)).Nodup do throw "duplicate assumption family"
  for family in families do
    unless modes.any (·.name == family.judgment) do throw s!"{family.name}: unknown family judgment {family.judgment}"
    if restrictFamilies.contains family.judgment then
      throw s!"{family.name}: a family judgment needs a context-keyed inference table"
  let promoted := modes.toList.map fun mode =>
    if families.any (·.judgment == mode.name) then {mode with nondet := true, assumptionOffset := some 0} else mode
  return (promoted,families.toList,clauses.toList)

/-- Derive native input and output widths from the authored declarations,
including modes without clauses and the added lexical depth input. -/
def modeSignatures (paper : String) : Except String (List Mode) := do
  let (modes,_,rules) ← readModesAndClauses paper
  let opening := openingModes modes rules
  return modes.map fun mode =>
    let depthPort := if opening.contains mode.name then 1 else 0
    {mode with inputs := mode.inputs + depthPort, assumptionOffset := mode.assumptionOffset.map (· + depthPort)}

def tableModes (paper : String) : Except String (List TableMode) :=
  (modeSignatures paper).map selectTableModes

def authoredPlans (paper : String) : Except String (List Clause) := do
  let (modes,families,rules) ← readModesAndClauses paper
  unless (rules.map (·.label)).Nodup do throw "duplicate authored rule label"
  rules.mapM (clausePlan modes families (openingModes modes rules))

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule
