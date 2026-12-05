import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Standalone and module-local evaluation syntax trees -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named

open LanguageDef.ModuleSource.LbnfDecode (node list token)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private def sourceName (a : Atom) : Except String String :=
  match node a with
  | .ok ("Identifier",[n]) | .ok ("QuotedIdentifier",[n]) => token n
  | .ok ("FocusIdentifier",[]) => .ok "Focus"
  | _ => token a

private def theoryPath (a : Atom) : Except String String := do
  match node a with
  | .ok ("TheoryName",[ns]) => return String.intercalate "." (← (← list ns).mapM sourceName)
  | _ => token a

private def required (a : Atom) : Except String Bool := do
  match ← node a with
  | ("Wildcard",[]) => return false
  | ("Required",[]) => return true
  | ("LocalRequired",[word]) =>
    unless (← token word) = "Value" do throw "expected Value or _ in a value pattern"
    return true
  | _ => throw "expected Value or _ in a value pattern"

private def valueHead (a : Atom) : Except String (String × List Bool) := do
  match ← node a with
  | ("NullaryValue",[n]) => return (← sourceName n,[])
  | ("HeadValue",[n,args]) => return (← sourceName n,← (← list args).mapM required)
  | _ => throw "expected a value head"

private def fieldName (a : Atom) : Except String String := do
  match ← node a with
  | ("FieldName",[n]) => sourceName n
  | _ => throw "expected a field name"

private def sequenceRow (a : Atom) : Except String (String × List String) := do
  match ← node a with
  | ("Seq",[n,args]) => return (← sourceName n, ← (← list args).mapM fieldName)
  | _ => throw "expected an ordered constructor row"

private def focusMark (a : Atom) : Except String Focus.Mark := do
  match ← node a with
  | ("Hole",[]) => return .hole
  | ("Settled",[]) => return .value
  | ("AnyField",[]) => return .wildcard
  | _ => throw "expected a hole, Value or wildcard"

private def contextRow (a : Atom) : Except String (String × List Focus.Mark) := do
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

private def localOrder (a : Atom) : Except String (String × List String) := do
  match ← node a with
  | ("LocalSeq",[keyword,n,fields]) =>
    unless (← token keyword) = "seq" do throw "expected seq in Eval"
    return (← sourceName n,← (← list fields).mapM fieldName)
  | _ => throw "expected a seq directive in Eval"

private def localMark (a : Atom) : Except String Focus.Mark := do
  match ← node a with
  | ("LocalGuard",[guard_]) =>
    unless (← token guard_) = "Value" do throw "expected Value in Focus"
    return .value
  | _ => focusMark a

private def localContext (a : Atom) : Except String (String × List Focus.Mark) := do
  match ← node a with
  | ("Context",[n,args]) => return (← sourceName n,← (← list args).mapM localMark)
  | _ => throw "expected a one-hole clause in Focus"

private def visitItem (v : Atom) : Except String (String × Option String × Bool) := do
  match ← node v with
  | ("PlainVisit",[n]) =>
    let key ← sourceName n
    return (key,none,key == "root" && (← node n).1 == "Identifier")
  | ("UsingVisit",[n,m]) => return (← sourceName n,some (← sourceName m),false)
  | _ => throw "malformed local field visit"

private def wordItem (a : Atom) : Except String (LocalStrategy.Item String String) := do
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

private def wordRow (a : Atom) : Except String (String × List (LocalStrategy.Item String String)) := do
  match ← node a with
  | ("LocalWord",[head,items]) => return (← sourceName head,← (← list items).mapM wordItem)
  | _ => throw "malformed constructor strategy"

def decodeAttached (a : Atom) : Except String StrategyBlock := do
  match ← node a with
  | ("NormalWords",[keyword,n,for_,target,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" do throw "invalid Strategy header"
    return .structural (← sourceName n) (← theoryPath target) [] (.words .normalForm (← (← list rows).mapM wordRow))
  | ("ValuedWords",[keyword,n,for_,target,values_,heads,rows]) =>
    unless (← token keyword) = "Strategy" ∧ (← token for_) = "for" ∧ (← token values_) = "Value" do
      throw "invalid Strategy header"
    return .structural (← sourceName n) (← theoryPath target) (← (← list heads).mapM valueHead)
      (.words .declaredValue (← (← list rows).mapM wordRow))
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
