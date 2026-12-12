import Mettapedia.Machines.VersionedValidation.ReadReceipts
import Mettapedia.Languages.Megalodon.ComparisonPositionedReceipt
import Mettapedia.Tools.Formats.Megalodon.NativeConversionWire
import TCalcSpec.Text

/-!
Replay the positioned instructions and definition reads retained by native
Megalodon paper theorem admissions. Formation, primitive firings, rank
checks and the Tier-0 walk use the receiving fixture's own theory.
-/

set_option autoImplicit false

open TCalcSpec (Term)
open Mettapedia.Machines.VersionedValidation
open Mettapedia.Languages.Megalodon
open Mettapedia.Tools.Formats.Megalodon
open RuleModuleBindings (Tm Tp UNat)
open RuleModuleLazyConv (TermTrie ttPutFn)
open PositionedReceipt (Instruction Binder Head)

private inductive Binding where
  | opaque
  | defined (order : Nat) (body : Tm)
  deriving DecidableEq

private abbrev Trail := ReadReceipts.Keyed.Trail Unit Nat Binding

private def nat : Term → Except String Nat
  | .code word => if word < 0 then throw "expected a natural word" else return word.toNat
  | _ => throw "expected a numeric word"

private def name : Nat → RuleModuleBindings.Name
  | 0 => .nil
  | n + 1 =>
    let tail := name ((n + 1) / 2)
    if (n + 1) % 2 == 0 then .o tail else .i tail
termination_by code => code
decreasing_by omega

private def nameCode : RuleModuleBindings.Name → Nat
  | .nil => 0
  | .o more => 2 * nameCode more
  | .i more => 2 * nameCode more + 1

private def named (code : Nat) : Tm := .named (name code)

private def type : Nat → Term → Except String Tp
  | 0, _ => throw "incomplete type"
  | _ + 1, .app "prop" [] => .ok .prop
  | _ + 1, .app "type-index" [index] => return .var (UNat.ofNat (← nat index))
  | depth + 1, .app "arr" [a, b] => return .arr (← type depth a) (← type depth b)
  | _ + 1, _ => throw "invalid type"

private def proposition : Nat → Term → Except String Tm
  | 0, _ => throw "incomplete proposition"
  | _ + 1, .app "named" [code] => return named (← nat code)
  | _ + 1, .app "db" [index] => return .db (UNat.ofNat (← nat index))
  | depth + 1, .app "app" [fn, arg] => return .app (← proposition depth fn) (← proposition depth arg)
  | depth + 1, .app "imp" [p, q] => return .imp (← proposition depth p) (← proposition depth q)
  | depth + 1, .app "lam" [tp, body] => return .lam (← type depth tp) (← proposition depth body)
  | depth + 1, .app "all" [tp, body] => return .all (← type depth tp) (← proposition depth body)
  | depth + 1, .app "type-app" [fn, arg] => return .typeApp (← proposition depth fn) (← type depth arg)
  | depth + 1, .app "type-lam" [body] => return .typeLam (← proposition depth body)
  | depth + 1, .app "type-all" [body] => return .typeAll (← proposition depth body)
  | _ + 1, _ => throw "invalid proposition"

private def binding (depth : Nat) : Term → Except String (Option Binding)
  | .app "absent" [] => .ok none
  | .app "opaque" [] => .ok (some .opaque)
  | .app "defined" [rank, value] => return some (.defined (← nat rank) (← proposition depth value))
  | _ => throw "invalid definition cell"

private def trail : Nat → Term → Except String Trail
  | 0, _ => throw "incomplete definition-read tree"
  | depth + 1, .app "reads" children => children.foldlM (fun before child => do
      return .append before (← trail depth child)) .empty
  | depth + 1, .app "get" [count, key, value] => do
    return .observed {source := (), key := ← nat key, value := ← binding depth value, writeCount := ← nat count}
  | _ + 1, _ => throw "invalid definition read"

private def direction : Term → Except String Bool
  | .app "left" [] => .ok false
  | .app "right" [] => .ok true
  | _ => throw "invalid conversion side"

private def binder : Term → Except String Binder
  | .app "plain" [] => .ok .absent
  | .app "term" [] => .ok .term
  | .app "type" [] => .ok .type
  | _ => throw "invalid conversion binder"

private def head : Term → Except String Head
  | .app "beta" [depth] => return .beta (← nat depth)
  | .app "type-beta" [depth] => return .typeBeta (← nat depth)
  | .app "unfold" [depth, key, rank] => return .unfold (← nat depth) (name (← nat key)) (← nat rank)
  | _ => throw "invalid head contraction"

private def instruction : Term → Except String Instruction
  | .app "head" [side, action] => return .head (← direction side) (← head action)
  | .app "field" [slot, scope] => return .field (← nat slot) (← binder scope)
  | .app "eta" [side, scope] => return .eta (← direction side) (← binder scope)
  | .app "function" [] => .ok .function
  | .app "leave" [levels] => return .leave (← nat levels)
  | _ => throw "invalid positioned instruction"

private def unary : Tp := .arr .prop .prop
private def identity : Tm := .lam .prop (.db .z)

private inductive Fixture where
  | aliases | scoped | heads
  deriving DecidableEq

private def capture (fixture : Fixture) (_ : Unit) : Nat → Option Binding
  | 1 | 2 => some .opaque
  | 8 => if fixture = .aliases then some (.defined 5 (named 1)) else none
  | 9 => if fixture = .aliases then some (.defined 6 (named 1)) else none
  | 16 => if fixture = .scoped then some (.defined 5 (.lam .prop (.lam .prop (named 1)))) else none
  | 19 | 20 => if fixture = .scoped then some .opaque else none
  | 23 => if fixture = .heads then some (.defined 5 (.lam .prop (.imp (.db .z) (.db .z)))) else none
  | _ => none

private def declaredType : Nat → Tp
  | 16 => .arr .prop unary
  | 19 | 23 => unary
  | 20 => .arr unary .prop
  | _ => .prop

private def definitions (fixture : Fixture) : TermTrie :=
  [1, 2, 8, 9, 16, 19, 20, 23].foldl (fun trie code =>
    match capture fixture () code with
    | none => trie
    | some .opaque => ttPutFn trie (name code) (.param (declaredType code)) .z
    | some (.defined order body) =>
      ttPutFn trie (name code) (.defn (declaredType code) body) (UNat.ofNat order)) .nil

private def nativeTerm := NativeConversionWire.nativeTerm (toString ∘ nameCode)

private def environment (fixture : Fixture) : MathdataKernel.Environment :=
  {terms := [1, 2, 8, 9, 16, 19, 20, 23].filterMap fun key => do
    let value ← capture fixture () key
    let body := match value with
      | .opaque => none
      | .defined _ destination => some (nativeTerm destination)
    return ⟨toString key, NativeConversionWire.nativeType (declaredType key), body⟩}

private def observed (receipt : Trail) (key : Nat) : Option Binding :=
  (receipt.reads.find? (·.key == key)).bind (·.value)

private def cites (receipt : Trail) : Instruction → Bool
  | .head _ (.unfold _ key rank) => match observed receipt (nameCode key) with
    | some (.defined order _) => order == rank
    | _ => false
  | _ => true

private def certify (fixture : Fixture) (receipt : Trail) (source target : Tm) (steps : List Instruction)
    (types : List Tp := []) : Except String (PositionedReceipt.Certified (definitions fixture) source target) := do
  unless receipt.checkPrepared (capture fixture) [] do
    throw "definition observation disagrees with the captured theory"
  unless steps.all (cites receipt) do throw "the selected unfolding has no matching definition read"
  let typed := MathdataKernel.checkProposition (environment fixture) 0 (types.map NativeConversionWire.nativeType)
  unless typed (nativeTerm source) && typed (nativeTerm target) do
    throw "conversion endpoints are not propositions in the captured theory"
  let some accepted := PositionedReceipt.certify (definitions fixture) source target steps
    | throw "the independent conversion walk refused the article"
  return accepted

private def refuses {α : Type} (outcome : Except String α) (reason : String) : Bool :=
  match outcome with
  | .error actual => actual == reason
  | .ok _ => false

private structure Published where
  key : Nat
  parent : Nat
  source : Tm
  target : Tm
  version : Option Nat
  evidence : Trail
  steps : List Instruction

private def stamped : Term → Except String (Option Nat)
  | .app "version" [.app "unused" []] => .ok none
  | .app "version" [entry, checkedAt] => do
    let captured ← nat entry
    let active ← nat checkedAt
    unless ReadAuthority.compare (some captured) (some active) == .ok () do
      throw "the definition view changed during publication"
    return some captured
  | _ => throw "invalid definition stamp"

private def publication (depth : Nat) : Term → Except String Published
  | .app "theorem" [key, premise, source, target, version, reads, .app "moves" moves] => do
    let stamp ← stamped version
    let evidence ← trail depth reads
    unless stamp.isSome == !evidence.reads.isEmpty do throw "wrong definition-stamp status"
    return ⟨← nat key, ← nat premise, ← proposition depth source,
      ← proposition depth target, stamp, evidence, ← moves.mapM instruction⟩
  | _ => throw "invalid theorem publication message"

private structure Exposure where
  key : Nat
  types : List Tp
  source : Tm
  target : Tm
  evidence : Trail
  steps : List Instruction

private def computation (kind : String) (depth : Nat) : Term → Except String Exposure
  | .app observed [key, .app "types" types, source, target, version, reads, .app "moves" moves] => do
    unless observed == kind do throw "unexpected computation judgment"
    unless (← stamped version).isSome do throw "the computation has no captured definition stamp"
    return ⟨← nat key, ← types.mapM (type depth), ← proposition depth source,
      ← proposition depth target, ← trail depth reads, ← moves.mapM instruction⟩
  | _ => throw "invalid head exposure message"

private def without (atom : Nat) (evidence : Trail) : Trail :=
  evidence.reads.foldl (fun retained read =>
    if read.key == atom then retained else .append retained (.observed read)) .empty

private structure Example where
  key : Nat
  parent : Nat
  source : Tm
  target : Tm
  steps : List Instruction
  nodes : Nat
  hasReads : Bool

private def examples : List Example :=
  let p := named 1
  let f := named 16
  let g := named 19
  let h := named 20
  [⟨10, 3, p, named 8, [.head true (.unfold 0 (name 8) 5)], 4, true⟩,
   ⟨11, 3, p, .app identity (named 9), [.head true (.beta 0), .head true (.unfold 0 (name 9) 6)], 7, true⟩,
   ⟨13, 12, .all .prop (.db .z), .all .prop (.app identity (.db .z)),
     [.field 1 .term, .head true (.beta 0), .leave 1], 4, false⟩,
   ⟨15, 14, .typeAll p, .typeAll (.typeApp (.typeLam p) (.var .z)),
     [.field 0 .type, .head true (.typeBeta 0), .leave 1], 4, false⟩,
   ⟨18, 17, .app (.app f (.app identity p)) p, .app (.app f p) (named 2),
     [.head false (.unfold 2 (name 16) 5), .head true (.unfold 2 (name 16) 5),
      .head false (.beta 1), .head false (.beta 0), .head true (.beta 1), .head true (.beta 0)], 16, true⟩,
   ⟨22, 21, .app h (.lam .prop (.app g (.db .z))), .app h g,
     [.field 1 .absent, .eta true .term, .leave 1, .leave 1], 3, false⟩]

private def checkExample (actual : Published) (expected : Example) : Except String Nat := do
  unless (actual.key, actual.parent, actual.source, actual.target) ==
      (expected.key, expected.parent, expected.source, expected.target) do
    throw "a native publication changed its claim or proof citation"
  unless actual.steps = expected.steps do throw s!"wrong selected strategy operations for {actual.key}"
  unless actual.version.isSome == expected.hasReads do throw "wrong source footprint for conversion"
  let fixture := if expected.key ≤ 11 then Fixture.aliases else .scoped
  let proof ← certify fixture actual.evidence actual.source actual.target actual.steps
  unless proof.article.1.length == expected.nodes do throw "unexpected number of Tier-0 nodes"
  return proof.article.1.length

private def checkExposure (actual : Exposure) (key : Nat) (types : List Tp) (arg : Tm) :
    Except String Nat := do
  let steps := [Instruction.head false (.unfold 1 (name 23) 5), .head false (.beta 0)]
  unless actual.key == key && actual.types == types && actual.source == .app (named 23) arg &&
      actual.target == .imp arg arg && actual.steps == steps do
    throw "head reduction changed its result, scope or selected operations"
  let proof ← certify .heads actual.evidence actual.source actual.target actual.steps actual.types
  return proof.article.1.length

def main (args : List String) : IO Unit := do
  let [journal] := args | throw (IO.userError "expected the native paper publication journal")
  let contents ← IO.FS.readFile journal
  let .ok [.form (.app "paper-definition-reads" records)] := TCalcSpec.Text.readFile contents
    | throw (IO.userError "invalid definition journal")
  let (theorems, computations) := records.partition (fun
    | .app "theorem" _ => true
    | _ => false)
  let publications ← IO.ofExcept (theorems.mapM (publication (contents.length + 1)))
  let [left, right, termScope, _, _, _] := publications
    | throw (IO.userError "expected six admitted theorems")
  let sizes ← IO.ofExcept ((publications.zip examples).mapM fun (actual, expected) => checkExample actual expected)
  unless left.version == right.version do throw (IO.userError "the aliases did not share a captured view")
  let missing := "the selected unfolding has no matching definition read"
  unless refuses (certify .aliases right.evidence left.source left.target left.steps) missing do
    throw (IO.userError "accepted another definition read at the same stamp")
  unless refuses (certify .aliases (without 8 left.evidence) left.source left.target left.steps) missing do
    throw (IO.userError "accepted an unfolding without its definition read")
  for cell in [Binding.defined 6 (named 1), .defined 5 (named 2)] do
    let altered := (without 8 left.evidence).append (.observed ⟨(), 8, some cell, 0, .get⟩)
    unless refuses (certify .aliases altered left.source left.target left.steps)
        "definition observation disagrees with the captured theory" do
      throw (IO.userError "accepted an altered captured definition")
  let wrongType : Tm := .app (.lam (.arr .prop .prop) (.db .z)) (named 9)
  unless refuses (certify .aliases right.evidence right.source wrongType right.steps)
      "conversion endpoints are not propositions in the captured theory" do
    throw (IO.userError "accepted an erased beta step with the wrong binder type")
  let wrongBinder : List Instruction := [.field 1 .type, .head true (.beta 0), .leave 1]
  unless refuses (certify .scoped termScope.evidence termScope.source termScope.target wrongBinder)
      "the independent conversion walk refused the article" do
    throw (IO.userError "accepted a field with the wrong binder sort")
  let wrongPosition : List Instruction := [.field 1 .term, .head true (.beta 1), .leave 1]
  unless refuses (certify .scoped termScope.evidence termScope.source termScope.target wrongPosition)
      "the independent conversion walk refused the article" do
    throw (IO.userError "accepted a head firing at the wrong depth")
  IO.println s!"Replayed six selected native conversion receipts through Tier-0 ({sizes} nodes)."
  let [closedHead, scopedHead, scopedCheck] := computations
    | throw (IO.userError "expected two head exposures and a scoped premise conversion")
  let closed ← IO.ofExcept (computation "exposure" (contents.length + 1) closedHead)
  let opened ← IO.ofExcept (computation "exposure" (contents.length + 1) scopedHead)
  let closedSize ← IO.ofExcept (checkExposure closed 25 [] (named 1))
  let scopedSize ← IO.ofExcept (checkExposure opened 27 [.prop] (.db .z))
  for types in [[], [unary]] do
    unless refuses (certify .heads opened.evidence opened.source opened.target opened.steps types)
        "conversion endpoints are not propositions in the captured theory" do
      throw (IO.userError "accepted head evidence in a different typing context")
  let equality ← IO.ofExcept (computation "premise-conversion" (contents.length + 1) scopedCheck)
  let localVar : Tm := .db .z
  unless equality.key == 27 && equality.types == [.prop] &&
      equality.source == .app identity localVar && equality.target == localVar &&
      equality.steps == [.head false (.beta 0)] do
    throw (IO.userError "the premise conversion lost its recorded scope or contraction")
  let proof ← IO.ofExcept (certify .heads equality.evidence equality.source equality.target equality.steps equality.types)
  unless refuses (certify .heads equality.evidence equality.source equality.target equality.steps)
      "conversion endpoints are not propositions in the captured theory" do
    throw (IO.userError "accepted the premise conversion at the emptied matching scope")
  IO.println s!"Replayed closed and scoped head reductions ({closedSize}, {scopedSize} nodes) and scoped premise conversion ({proof.article.1.length} nodes)."

#print axioms PositionedReceipt.converts_in_context
