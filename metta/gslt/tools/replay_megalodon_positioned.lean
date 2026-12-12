import Mettapedia.Languages.Megalodon.ComparisonPositionedReceipt
import Mettapedia.Tools.Formats.Megalodon.PublicationWire
import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! Read the compact receipts exported by the native corpus runner. Check
the captured typing environment, reconstruct the directed Tier-0 article
and write the receiving kernel's ordinary conversion syntax. -/

set_option autoImplicit false

open Lean (Json toJson)
open Mettapedia.Languages.Megalodon
open Mettapedia.Tools.Formats.Megalodon
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (readSource)
open Mettapedia.GSLT.LanguageDef.CettaWire (Term)
open RuleModuleBindings (Name UNat Tp Tm)
open RuleModuleLazyConv (TermTrie ttPutFn)
open PositionedReceipt (Binder Instruction)

private def wire : Atom → Option Term
  | .expression (.symbol ctor :: arguments) => do
      return .application ctor (← arguments.attach.mapM fun argument => wire argument.val)
  | .grounded (.int n) => if n < 0 then none else some (.natural n.toNat)
  | .grounded (.string s) => some (.string s)
  | _ => none
termination_by term => sizeOf term
decreasing_by
  have small := List.sizeOf_lt_of_mem argument.property
  simp_wf
  omega

private def readWire (datum : Json) : Except String Term := do
  let [term] ← (readSource (← datum.getStr?)).mapError reprStr | throw "expected one Mathdata term"
  let some parsed := wire term | throw "malformed Mathdata term"
  return parsed

private def readTp (datum : Json) : Except String MathdataKernel.Tp := do
  let some type := NativeSyntaxWire.decodeTp (← readWire datum) | throw "malformed Mathdata type"
  return type

private def readTm (datum : Json) : Except String MathdataKernel.Tm := do
  let some term := NativeSyntaxWire.decodeTm (← readWire datum) | throw "malformed Mathdata term"
  return term

private def fromTp : MathdataKernel.Tp → Tp
  | .var i => .var (UNat.ofNat i)
  | .prop => .prop
  | .base i => .base (UNat.ofNat i)
  | .arr a b => .arr (fromTp a) (fromTp b)
  | .all b => .all (fromTp b)

private abbrev Names := List (String × Name)

private def fromTm (names : Names) : MathdataKernel.Tm → Except String Tm
  | .db i => pure (.db (UNat.ofNat i))
  | .named key => do
      let some name := names.lookup key | throw s!"name missing from captured signature: {key}"
      return .named name
  | .prim i => pure (.prim (UNat.ofNat i))
  | .app f x => return .app (← fromTm names f) (← fromTm names x)
  | .lam a b => return .lam (fromTp a) (← fromTm names b)
  | .imp p q => return .imp (← fromTm names p) (← fromTm names q)
  | .all a b => return .all (fromTp a) (← fromTm names b)
  | .typeApp f a => return .typeApp (← fromTm names f) (fromTp a)
  | .typeLam b => return .typeLam (← fromTm names b)
  | .typeAll b => return .typeAll (← fromTm names b)

private def readBinder (datum : Json) : Except String Binder := do
  match ← datum.getNat? with
  | 0 => return .absent
  | 1 => return .term
  | 2 => return .type
  | _ => throw "unknown binder kind"

private def readInstruction (names : Names) (datum : Json) : Except String Instruction := do
  match (← datum.getArr?).toList with
  | [.str "head", right, .str "beta", depth] => return .head (← right.getBool?) (.beta (← depth.getNat?))
  | [.str "head", right, .str "type-beta", depth] =>
    return .head (← right.getBool?) (.typeBeta (← depth.getNat?))
  | [.str "head", right, .str "unfold", depth, .str name, rank] =>
    let some key := names.lookup name | throw "unfolding names an absent declaration"
    return .head (← right.getBool?) (.unfold (← depth.getNat?) key (← rank.getNat?))
  | [.str "field", slot, binder] => return .field (← slot.getNat?) (← readBinder binder)
  | [.str "function"] => return .function
  | [.str "eta", right, binder] => return .eta (← right.getBool?) (← readBinder binder)
  | [.str "leave", count] => return .leave (← count.getNat?)
  | _ => throw "malformed positioned instruction"

private def hasPrimitives (prims : Array (Option MathdataKernel.Tp)) : MathdataKernel.Tm → Bool
  | .prim index => (prims[index]?.join).isSome
  | .app a b | .imp a b => hasPrimitives prims a && hasPrimitives prims b
  | .lam _ b | .all _ b | .typeApp b _ | .typeLam b | .typeAll b => hasPrimitives prims b
  | .db _ | .named _ => true

private def checkCase (datum : Json) : Except String (Json × Nat) := do
  let label ← (← datum.getObjVal? "label").getStr?
  let revision ← (← datum.getObjVal? "revision").getNat?
  let depth ← (← datum.getObjVal? "depth").getNat?
  let types ← (← (← datum.getObjVal? "types").getArr?).toList.mapM readTp
  let hypotheses ← (← (← datum.getObjVal? "hypotheses").getArr?).toList.mapM readTm
  let primitives ← (← datum.getObjVal? "primitives").getArr?
  let prims ← primitives.mapM fun datum => if datum == .null then pure none else some <$> readTp datum
  let declarations ← (← (← datum.getObjVal? "declarations").getArr?).toList.mapM fun datum => do
    let [rank, name, rawType, rawBody] := (← datum.getArr?).toList | throw "malformed term declaration"
    let name ← name.getStr?
    let type ← readTp rawType
    let body ← if rawBody == .null then pure none else some <$> readTm rawBody
    return (← rank.getNat?, ({name, type, definition := body} : MathdataKernel.TermDecl))
  let names : Names := declarations.zipIdx.map fun ((_, decl), index) =>
    (decl.name, (Nat.toDigits 2 (index + 1)).foldr
      (fun digit rest => if digit = '0' then .o rest else .i rest) .nil)
  unless (names.map Prod.fst).Nodup do throw "duplicate captured term declaration"
  let spelling := fun key : Name =>
    ((names.find? fun pair => pair.2 == key).map Prod.fst).getD ""
  let mut trie : TermTrie := .nil
  for (rank, decl) in declarations do
    let some name := names.lookup decl.name | throw "missing term declaration name"
    let type := fromTp decl.type
    let entry ← match decl.definition with
      | none => pure (.param type)
      | some body => pure (.defn type (← fromTm names body))
    trie := ttPutFn trie name entry (UNat.ofNat rank)
  let environment : MathdataKernel.Environment :=
    {primitives := prims.toList.map (·.getD .prop), terms := declarations.map Prod.snd}
  let proposition := fun term => hasPrimitives prims term &&
    MathdataKernel.checkProposition environment depth types term
  let rawSource ← readTm (← datum.getObjVal? "source")
  let rawTarget ← readTm (← datum.getObjVal? "claim")
  unless types.all (fun type => type.plainWellFormed depth) &&
      hypotheses.all proposition && proposition rawSource && proposition rawTarget do
    throw "ill-typed captured endpoints or context"
  let source ← fromTm names rawSource
  let target ← fromTm names rawTarget
  let instructions ← (← (← datum.getObjVal? "instructions").getArr?).toList.mapM (readInstruction names)
  let some receipt := PositionedReceipt.certify trie source target instructions
    | throw "positioned receipt did not replay"
  unless receipt.trace.all (fun move => proposition
      (NativeConversionWire.nativeTerm spelling move.target)) do
    throw "a positioned firing changed proposition typing"
  return (.mkObj [("label", toJson label), ("receipt", toJson (PublicationWire.encodePositioned receipt spelling revision).render),
    ("firings", toJson receipt.trace.length)], receipt.trace.length)

def main : List String → IO Unit
  | [input, output] => do
    let contents ← IO.FS.readFile input
    let mut receipts : Array Json := #[]
    let mut firings := 0
    for line in contents.splitOn "\n" do
      if line.isEmpty then continue
      let datum ← IO.ofExcept (Json.parse line)
      let label := (datum.getObjVal? "label" >>= Json.getStr?).toOption.getD "unknown receipt"
      match checkCase datum with
      | .error reason => throw (IO.userError s!"{label}: {reason}")
      | .ok (proof, count) =>
        receipts := receipts.push proof
        firings := firings + count
    IO.FS.writeFile output ((toJson receipts).compress ++ "\n")
    IO.println s!"{receipts.size} positioned receipts checked with {firings} primitive firings"
  | _ => throw (IO.userError "expected positioned JSONL and output paths")
