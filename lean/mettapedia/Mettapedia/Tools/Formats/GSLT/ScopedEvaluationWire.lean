module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
public import Mettapedia.Tools.Formats.GSLT.TermGraph

/-! # Wire syntax for scoped evaluation

Translate between the execution packet's term graph and the source syntax.
Constructor ordinals and bound variables are interpreted in the provided
presentation. The decoded root proof is available to source-level checkers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.GSLT.ScopedEvaluationWire

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.PrivateCalls.Source
open ScopedRootRules (Operand)

def reader : TermGraph.Reader Pattern :=
  ⟨fun label children => pure (.apply label children), fun index => pure (.bvar index)⟩

def soleRoot : Pattern → Option Pattern
  | .apply "PcRoot" [proof,.apply "PcEnd" []] => some proof
  | .apply "PcVisit" [_,.apply "PcEnd" [],rest] => soleRoot rest
  | _ => none

/-- Read one completed reply whose history consists of a root contraction
and visits without contractions. This shape suffices for a root receipt. -/
def readSingle (packet : Lean.Json) : Except String (Pattern × Pattern) := do
  let [.str "exhausted",_,.arr answers,nodes] := (← packet.getArr?).toList
    | throw "expected a completed native answer packet"
  let [.arr answer] := answers.toList | throw "expected one native reply"
  let [output,trace] := answer.toList | throw "expected the result and trace"
  let graph ← TermGraph.readNodes reader (← nodes.getArr?)
  let value ← TermGraph.readRef reader graph output
  let history ← TermGraph.readRef reader graph trace
  let some proof := soleRoot history | throw "expected a single source contraction"
  return (value,proof)

mutual
def wire : Operand → Except String Pattern
  | .ctor index children => .apply (ScopedRootRules.constructor index) <$> wireList children
  | .vector elements => .apply "PcVector" <$> wireList elements
  | .set elements => .apply "set" <$> wireList elements
  | .setUnion .. => throw "an object on the receipt contains a pending set union"
  | .bound index => pure (.bvar index)
  | .external name _ => pure (.apply "PcFree" [.apply (ScopedRootRules.externalName name) []])
  | .abstraction _ body _ => do return .apply "PcBinder" [← wire body]
  | .capture .. => throw "an object on the receipt contains a schematic capture"
  | .application .. => throw "an object on the receipt contains a suspended substitution"

def wireList : List Operand → Except String (List Pattern)
  | [] => pure []
  | first :: rest => do return (← wire first) :: (← wireList rest)
end

def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat) else none

def bytes : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do return (16 * (← digit a) + (← digit b)).toUInt8 :: (← bytes rest)
  | [_] => none

def name (hex : String) : Except String String := do
  let some data := bytes hex.toList | throw "bad external name"
  let some result := String.fromUTF8? ⟨data.toArray⟩ | throw "bad UTF-8 external name"
  return result

def term (language : LanguageDef.Source) (raw : Pattern) (depth : Nat := 0) : Except String Pattern := do
  match raw with
  | .bvar index_ => return .bvar index_
  | .apply "PcBinder" [body] => return .lambda none (← term language body (depth + 1))
  | .apply "PcFree" [.apply hex []] => return .fvar (← name hex)
  | .apply "PcVector" elements => do
    return .collection .vec (← elements.attach.mapM fun element => term language element.val depth) none
  | .apply "set" elements => do
    return .collection .hashSet (← elements.attach.mapM fun element => term language element.val depth) none
  | .apply "PcAmbient" [.apply offset []] =>
    let some n := offset.toNat? | throw "bad ambient index"
    return .bvar (depth + n)
  | .apply label children =>
    let some ordinal := TermGraph.taggedOrdinal "PcCtor" label | throw "bad constructor tag"
    let some constructor := language.terms[ordinal]? | throw "missing constructor"
    unless children.length = constructor.params.length do throw "bad constructor arity"
    let values ← children.attach.mapM fun child => term language child.val depth
    if LanguageDef.WellSorted.usesBareCollection? constructor then
      let [.simple _ (.collection kind _)] := constructor.bareParams | throw "bad bare collection declaration"
      let [.collection actual elements none] := values | throw "bad value of a bare collection constructor"
      unless actual == kind do throw "wrong bare collection kind"
      return .collection kind elements none
    return .apply constructor.label values
  | _ => throw "expected a constructor object"
termination_by sizeOf raw
decreasing_by
  · simp_wf
    omega
  · have small := List.sizeOf_lt_of_mem element.property
    simp_wf
    omega
  · have small := List.sizeOf_lt_of_mem element.property
    simp_wf
    omega
  · have small := List.sizeOf_lt_of_mem child.property
    simp_wf
    omega

structure Reply where
  work : Nat
  value : Lean.Json
  trace : Lean.Json
  nodes : Array Lean.Json

def readReply (status : String) (packet : Lean.Json) : Except String Reply := do
  let [.str tag,paid,.arr replies,nodes] := (← packet.getArr?).toList
    | throw "expected a completed observation"
  unless tag == status do throw "unexpected observation status"
  let [.arr reply] := replies.toList | throw "expected one reply"
  let [value,trace] := reply.toList | throw "expected a result and its trace"
  return ⟨← paid.getNat?,value,trace,← nodes.getArr?⟩

def readStamped (packet : Lean.Json) : Except String (Nat × Nat × Lean.Json) := do
  let [owner,revision,report] := (← packet.getArr?).toList | throw "expected a stamped comparison"
  return (← owner.getNat?,← revision.getNat?,report)

def readVerdict (raw : Lean.Json) : Except String Bool :=
  match raw with
  | .str "Yes" => pure true
  | .str "No" => pure false
  | _ => throw "invalid comparison verdict"

structure FrameClaim where
  mode : Nat
  constructorIndex : Nat
  next : Nat
  owner : Pattern

def readFrame (raw : Pattern) : Except String FrameClaim := do
  let .apply "PcCallFrame" [.apply stage [],owner] := raw | throw "bad saved frame"
  let [modeText,constructorText,nextText] := ((stage.drop "PcStage".length).toString).splitOn "_"
    | throw "bad return phase"
  let some mode := modeText.toNat? | throw "bad strategy ordinal"
  let some constructorIndex := constructorText.toNat? | throw "bad frame constructor ordinal"
  let some next := nextText.toNat? | throw "bad next phase"
  unless stage == s!"PcStage{mode}_{constructorIndex}_{next}" do throw "bad return phase"
  return ⟨mode,constructorIndex,next,owner⟩

def readFrames : Pattern → Except String (List FrameClaim)
  | .apply "PcHeadHalt" [] => pure []
  | .apply "PcHeadFrame" [frame,rest] => do return (← readFrame frame) :: (← readFrames rest)
  | _ => throw "bad saved continuation"

def readSortOrdinal (raw : Pattern) : Except String Nat := do
  let .apply sort [] := raw | throw "bad head sort"
  let some ordinal := TermGraph.taggedOrdinal "PcSort" sort | throw "bad head sort ordinal"
  return ordinal

def readEnd :
    Pattern → Except String (Pattern × Pattern × Option (List FrameClaim))
  | .apply "PcHeadValue" [sort,value] => pure (sort,value,none)
  | .apply "PcHeadStopped" [sort,value,stack] => do
    return (sort,value,some (← readFrames stack))
  | _ => throw "expected a head observation"

def readProof : Pattern → Except String (Nat × List Pattern)
  | .apply label captures => do
    let some ordinal := TermGraph.taggedOrdinal "PcProof" label
      | throw "expected an authored rule ordinal"
    return (ordinal,captures)
  | _ => throw "expected a scoped root receipt"

structure LazyReturn where
  onLeft : Bool
  sort : Pattern
  head : Pattern
  rank : Nat
  body : Pattern
  stack : Pattern
  left : Pattern
  right : Pattern
  leftTrace : Pattern
  rightTrace : Pattern
  resumedTrace : Pattern

def readLazyReturn (output trace : Pattern) : Except String LazyReturn := do
  let .apply "PcLazyTrace" [leftTrace,rightTrace,.apply "PcDefinitionUse"
      [.apply direction [],sort,head,.apply rankText [],body,stack,resumedTrace]] := trace
    | throw "expected a definition read"
  let .apply "PcLazyResumed" [.apply selectedSide [],left,right] := output
    | throw "expected a resumed comparison"
  unless direction == selectedSide do throw "the resumed side differs from the read"
  let onLeft ← match direction with
    | "Left" => pure true | "Right" => pure false | _ => throw "bad orientation"
  let some rank := rankText.toNat? | throw "bad declaration rank"
  return ⟨onLeft,sort,head,rank,body,stack,left,right,leftTrace,rightTrace,resumedTrace⟩

end Mettapedia.Tools.Formats.GSLT.ScopedEvaluationWire
