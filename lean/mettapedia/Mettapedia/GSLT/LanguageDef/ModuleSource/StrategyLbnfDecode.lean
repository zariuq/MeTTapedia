module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Standalone and module-local evaluation syntax trees -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named

open LanguageDef.ModuleSource.LbnfDecode (node list token)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def sourceName (a : Atom) : Except String String :=
  match node a with
  | .ok ("Identifier",[n]) | .ok ("QuotedIdentifier",[n]) => token n
  | .ok ("FocusIdentifier",[]) => .ok "Focus"
  | _ => token a

def theoryPath (a : Atom) : Except String String := do
  match node a with
  | .ok ("TheoryName",[ns]) => return String.intercalate "." (← (← list ns).mapM sourceName)
  | _ => token a

def required (a : Atom) : Except String Bool := do
  match ← node a with
  | ("Wildcard",[]) => return false
  | ("Required",[]) => return true
  | ("LocalRequired",[word]) =>
    unless (← token word) = "Value" do throw "expected Value or _ in a value pattern"
    return true
  | _ => throw "expected Value or _ in a value pattern"

def valueHead (a : Atom) : Except String (String × List Bool) := do
  match ← node a with
  | ("NullaryValue",[n]) => return (← sourceName n,[])
  | ("HeadValue",[n,args]) => return (← sourceName n,← (← list args).mapM required)
  | _ => throw "expected a value head"

def fieldName (a : Atom) : Except String String := do
  match ← node a with
  | ("FieldName",[n]) => sourceName n
  | _ => throw "expected a field name"

def sequenceRow (a : Atom) : Except String (String × List String) := do
  match ← node a with
  | ("Seq",[n,args]) => return (← sourceName n, ← (← list args).mapM fieldName)
  | _ => throw "expected an ordered constructor row"

def focusMark (a : Atom) : Except String Focus.Mark := do
  match ← node a with
  | ("Hole",[]) => return .hole
  | ("Settled",[]) => return .value
  | ("AnyField",[]) => return .wildcard
  | _ => throw "expected a hole, Value or wildcard"

def contextRow (a : Atom) : Except String (String × List Focus.Mark) := do
  match ← node a with
  | ("Context",[n,args]) => return (← sourceName n,← (← list args).mapM focusMark)
  | _ => throw "expected a one-hole context"

/-- Read a tree in the public LBNF strategy-block grammar. -/
def decodeStrategy (a : Atom) : Except String StrategyBlock := do
  match ← node a with
  | ("NamedStrategy",[n,theory_,vs,ss]) =>
    return .ofPatterns (← sourceName n) (← theoryPath theory_) (← (← list vs).mapM valueHead) (.seq (← (← list ss).mapM sequenceRow))
  | ("FocusStrategy",[n,theory_,vs,rs]) =>
    return .ofPatterns (← sourceName n) (← theoryPath theory_) (← (← list vs).mapM valueHead) (.focus (← (← list rs).mapM contextRow))
  | _ => throw "expected a Strategy block"

/-- Read a block of named sequential directives. -/
def decode (a : Atom) : Except String Block := do
  match ← decodeStrategy a with
  | .named b => return b
  | _ => throw "expected a head-value named sequential directive"

def localOrder (a : Atom) : Except String (String × List String) := do
  match ← node a with
  | ("LocalSeq",[keyword,n,fields]) =>
    unless (← token keyword) = "seq" do throw "expected seq in Eval"
    return (← sourceName n,← (← list fields).mapM fieldName)
  | _ => throw "expected a seq directive in Eval"

def localMark (a : Atom) : Except String Focus.Mark := do
  match ← node a with
  | ("LocalGuard",[guard_]) =>
    unless (← token guard_) = "Value" do throw "expected Value in Focus"
    return .value
  | _ => focusMark a

def localContext (a : Atom) : Except String (String × List Focus.Mark) := do
  match ← node a with
  | ("Context",[n,args]) => return (← sourceName n,← (← list args).mapM localMark)
  | _ => throw "expected a one-hole clause in Focus"

def visitItem (v : Atom) : Except String (String × Option String × Bool) := do
  match ← node v with
  | ("PlainVisit",[n]) =>
    let key ← sourceName n
    return (key,none,key == "root" && (← node n).1 == "Identifier")
  | ("UsingVisit",[n,m]) => return (← sourceName n,some (← sourceName m),false)
  | _ => throw "malformed local field visit"

def wordItem (a : Atom) : Except String (LocalStrategy.Item String String) := do
  match ← node a with
  | ("WordVisit",[v]) =>
    let (key,mode,isRoot) ← visitItem v
    return if isRoot then .root else .field key mode
  | ("WordGuard",[v,cond,f,is_,h]) =>
    let (key,mode,_) ← visitItem v
    let k ← token cond
    unless (k == "when" || k == "unless") && (← token is_) == "is" do
      throw "a conditional field visit requires when or unless, a field, is, and a constructor"
    return .guarded ⟨← sourceName f,← sourceName h,k == "when"⟩ key mode
  | _ => throw "malformed local strategy item"

def wordRow (a : Atom) : Except String (String × List (LocalStrategy.Item String String)) := do
  match ← node a with
  | ("LocalWord",[head,items]) => return (← sourceName head,← (← list items).mapM wordItem)
  | _ => throw "malformed constructor strategy"

def fallbackItem (a : Atom) : Except String LocalStrategy.FallbackItem := do
  match ← node a with
  | ("FallbackSimple",[keyword]) =>
    match ← token keyword with
    | "root" => return .root
    | "demanded" => return .demanded false
    | _ => throw "a fallback word uses root, demanded or demanded(root)"
  | ("FallbackRetry",[keyword,attempt]) =>
    unless (← token keyword) == "demanded" && (← token attempt) == "root" do
      throw "a fallback word uses root, demanded or demanded(root)"
    return .demanded true
  | _ => throw "malformed fallback item"

def wordDirectives (finish : LocalStrategy.Completion) (entries : List Atom) : Except String Directives := do
  let mut rows := []
  let mut fallback := none
  for entry in entries do
    match ← node entry with
    | ("FallbackWord",[items]) =>
      if fallback.isSome then throw "a strategy may have only one fallback word"
      fallback := some (← (← list items).mapM fallbackItem)
    | _ => rows := (← wordRow entry) :: rows
  return .words finish rows.reverse fallback

def givenRow (a : Atom) : Except String Given := do
  match ← node a with
  | ("NullaryValue",[n]) => return ⟨← sourceName n,[]⟩
  | ("HeadValue",[n,fields]) =>
    let args ← (← list fields).mapM fun field => do
      match ← node field with
      | ("LocalRequired",[x]) => return some (← token x)
      | ("Wildcard",[]) => return none
      | _ => throw "expected a given field or _"
    return ⟨← sourceName n,args⟩
  | _ => throw "expected a judgment in Given"

def questionInstruction (a : Atom) : Except String Instruction := do
  match ← node a with
  | ("FallbackSimple",[x]) => return .word (← token x)
  | ("WordVisit",[visit]) =>
    let ("PlainVisit",[word]) ← node visit | throw "a question strategy requires plain words"
    return .word (← sourceName word)
  | ("WordUnits",[x]) =>
    let some n := (← token x).toNat? | throw "expected a natural number of units"
    return .units n
  | _ => throw "expected a plain word or an allowance"

def questionRow (a : Atom) : Except String (Option String × List Instruction) := do
  match ← node a with
  | ("LocalWord",[head,items]) => return (some (← sourceName head), ← (← list items).mapM questionInstruction)
  | ("FallbackWord",[items]) => return (none, ← (← list items).mapM questionInstruction)
  | _ => throw "expected a question strategy row"

def digit (a : Atom) : Except String DigitForm := do
  match ← node a with
  | ("DigitTerm",[x]) => return .term (← sourceName x)
  | ("DigitHead",[x]) => return .head (← sourceName x)
  | _ => throw "expected a digit declaration"

def computedArgument (a : Atom) : Except String Operand := do
  match ← node a with
  | ("ArgumentFound",[]) => return .found
  | ("ArgumentKnown",[x]) => return .known (← token x)
  | ("ArgumentPattern",[name,xs]) =>
    let fields ← (← list xs).mapM fun x => do
      let ("PatternVariable",[v]) ← node x | throw "expected a field of an arithmetic pattern"
      token v
    return .pattern (← sourceName name) fields
  | _ => throw "expected an argument of a computed judgment"

def calculation (a : Atom) : Except String Calculation := do
  let ("ComputedBy",[head,args,by_,op]) ← node a | throw "expected an arithmetic row"
  unless (← token by_) == "by" do throw "expected by"
  return ⟨← sourceName head, ← (← list args).mapM computedArgument, ← sourceName op⟩

def questionBlock (name target heads rows : Atom) (numbers : Option Arithmetic) :
    Except String StrategyBlock := do
  let plan := QuestionPlan.mk (← (← list heads).mapM givenRow) numbers (← (← list rows).mapM questionRow)
  return .structural (← sourceName name) (← theoryPath target) [] (.questions plan)

def decodeAttached (a : Atom) : Except String StrategyBlock := do
  match ← node a with
  | ("NormalWords",[keyword,n,for_,target,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" do throw "invalid Strategy header"
    return .structural (← sourceName n) (← theoryPath target) [] (← wordDirectives .normalForm (← list rows))
  | ("ValuedWords",[keyword,n,for_,target,values_,heads,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" do
      throw "invalid Strategy header"
    if (← token values_) = "Given" then return ← questionBlock n target heads rows none
    unless (← token values_) = "Value" do throw "expected Value or Given"
    return .structural (← sourceName n) (← theoryPath target) (← (← list heads).mapM valueHead)
      (← wordDirectives .declaredValue (← list rows))
  | ("NumberWords",[keyword,n,for_,target,given_,heads,digits_,digits,arithmetic_,calculations,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" do throw "invalid Strategy header"
    unless (← token given_) = "Given" ∧ (← token digits_) = "Digits" ∧ (← token arithmetic_) = "Arithmetic" do
      throw "expected Given, Digits and Arithmetic"
    let numbers := Arithmetic.mk (← (← list digits).mapM digit) (← (← list calculations).mapM calculation)
    questionBlock n target heads rows (some numbers)
  | ("LocalStrategy",[keyword,n,for_,target,values_,heads,kind,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" ∧ (← token values_) = "Value" do
      throw "invalid Strategy header"
    let name ← sourceName n
    let theoryName ← theoryPath target
    let vs ← (← list heads).mapM valueHead
    let entries ← list rows
    match ← token kind with
    | "Eval" => return .ofPatterns name theoryName vs (.seq (← entries.mapM localOrder))
    | "Focus" => return .ofPatterns name theoryName vs (.focus (← entries.mapM localContext))
    | _ => throw "unknown Strategy section"
  | _ => throw "expected a module-local Strategy"

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
