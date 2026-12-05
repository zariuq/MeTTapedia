import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeProviderContracts

/-! Portable conformance suite for native provider contracts:
1. Packed 32/64-bit unsigned words and biased `AtomId + 1` sentinel domains;
2. Checked vs. unchecked native projection movers under injected add refusals;
3. Order-isomorphic budgeted exploration (`explore_order_iso` / `metered_order_iso`)
   and the `edge(a,b)` / `edge(b,b)` raw-ID canonical-scheduling control. -/

namespace ProviderContractVectors
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.StructuralBreadthFirst
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NativeProviderContracts
open PackedWord ProjectionMove CanonicalOrder

/-! ## JSON schemas -/

structure PackedWordCase where
  name : String
  rawId : Nat
  hi : Nat
  lo : Nat
  expectEncoded : Option Nat := none
  expectDecodeRaw : Option Nat := none
  expectWidenedMatchesLow : Bool
  deriving FromJson

structure ProjectionMoveCase where
  name : String
  adds : List Nat
  refuseVal : Option Nat := none
  probeTarget : Nat
  expectUncheckedValid : Bool
  expectUncheckedHashMatches : Bool
  expectUncheckedContainsProbe : Bool
  expectCheckedValid : Bool
  expectCheckedPublished : List Nat
  expectSyncedContainsProbe : Bool
  deriving FromJson

structure EdgeSpec where
  u : Nat
  v : Nat
  deriving FromJson

structure CanonicalOrderCase where
  name : String
  hasStart : Bool
  edges : List EdgeSpec
  provider : String
  expectRawSelected : Option Nat := none
  expectRawHasSelfLoop : Option Bool := none
  expectIntrinsicSelected : Option Nat := none
  expectIntrinsicHasSelfLoop : Option Bool := none
  deriving FromJson

structure AdjEntry where
  node : Nat
  targets : List Nat
  tariff : Nat
  deriving FromJson

structure OrderIsoCase where
  name : String
  graph : List AdjEntry
  root : Nat
  scale : Nat
  shift : Nat
  budget : Nat
  fuel : Nat
  expectQueue : List Nat
  expectTerminals : List Nat
  expectMeterPaid : Nat
  deriving FromJson

structure Suite where
  version : Nat
  packedWords : List PackedWordCase
  projectionMoves : List ProjectionMoveCase
  canonicalOrders : List CanonicalOrderCase
  orderIsos : List OrderIsoCase
  deriving FromJson

/-! ## Checkers -/

def checkU32 (label : String) (n : Nat) : Except String UInt32 :=
  if n < 2^32 then pure (UInt32.ofNat n)
  else throw s!"{label} out of UInt32 range: {n}"

def checkPackedWord (c : PackedWordCase) : Except String Bool := do
  let rawId ← checkU32 "rawId" c.rawId
  let hi ← checkU32 "hi" c.hi
  let lo ← checkU32 "lo" c.lo
  let enc := encodeBiased? rawId
  let encOK ← match c.expectEncoded, enc with
    | none, none => pure true
    | some want, some got =>
      let w ← checkU32 "expectEncoded" want
      let rt := decodeBiased? got == some rawId
      let sep := got != emptySlot && got != tcPlanOpen
      pure (got == w && rt && sep)
    | _, _ => pure false
  let decRaw := decodeBiased? rawId
  let decOK ← match c.expectDecodeRaw, decRaw with
    | none, none => pure true
    | some want, some got =>
      let w ← checkU32 "expectDecodeRaw" want
      pure (got == w && encodeBiased? got == some rawId)
    | _, _ => pure false
  let packed := pack64 hi lo
  let roundTripOK := unpackHigh32 packed == hi && unpackLow32 packed == lo &&
    pack64 (unpackHigh32 packed) (unpackLow32 packed) == packed
  let widenedOK := (widenedNaiveCast packed == lo.toUInt64) == c.expectWidenedMatchesLow
  return encOK && decOK && roundTripOK && widenedOK

def checkProjectionMove (c : ProjectionMoveCase) : Except String Bool := do
  let oracle : AddOracle Nat := match c.refuseVal with
    | none => fun xs a => (true, a :: xs)
    | some bad => refuseValue bad
  let init : Projection Nat := ⟨[], 0, true⟩
  let unc := uncheckedMove id oracle init c.adds
  let chk := checkedMove id oracle init c.adds
  let targetHash := bagHash id c.adds
  let syncedRows := readSyncedRows chk c.adds.reverse
  return unc.valid == c.expectUncheckedValid &&
    (unc.ledgerHash == targetHash) == c.expectUncheckedHashMatches &&
    (c.probeTarget ∈ unc.published) == c.expectUncheckedContainsProbe &&
    chk.valid == c.expectCheckedValid &&
    chk.published == c.expectCheckedPublished &&
    (c.probeTarget ∈ syncedRows) == c.expectSyncedContainsProbe

def hasSelfLoopBool (s : List GAtom) : Bool :=
  s.any fun a =>
    match a with
    | .selected u => decide (.edge u u ∈ s)
    | _ => false

def selectedVertex? (s : List GAtom) : Option Nat :=
  s.findSome? fun a =>
    match a with
    | .selected u => some u
    | _ => none

def buildProvider (name : String) : Except String (GAtom → Nat) :=
  match name with
  | "abFirst" => pure internAB
  | "bbFirst" => pure internBB
  | "abShifted" => pure fun a => 100 + 2 * internAB a
  | other => throw s!"unknown provider '{other}'"

def checkCanonicalOrder (c : CanonicalOrderCase) : Except String Bool := do
  let prov ← buildProvider c.provider
  let baseEdges := c.edges.map fun e => GAtom.edge e.u e.v
  let state := if c.hasStart then GAtom.start :: baseEdges else baseEdges
  let rawRes := stepRawId prov state
  let intrRes := stepIntrinsic state
  let rawSelOK := (rawRes.bind selectedVertex?) == c.expectRawSelected
  let rawLoopOK := (rawRes.map hasSelfLoopBool) == c.expectRawHasSelfLoop
  let intrSelOK := (intrRes.bind selectedVertex?) == c.expectIntrinsicSelected
  let intrLoopOK := (intrRes.map hasSelfLoopBool) == c.expectIntrinsicHasSelfLoop
  return rawSelOK && rawLoopOK && intrSelOK && intrLoopOK

def checkOrderIso (c : OrderIsoCase) : Except String Bool := do
  if c.scale == 0 then throw "orderIso scale must be positive"
  let nodes := c.graph.map (·.node)
  if !nodes.Nodup then throw "duplicate graph node in orderIso"
  let raw₁ : Nat → List Nat := fun k =>
    match c.graph.find? (fun e => e.node == k) with
    | some e => e.targets
    | none => []
  let price₁ : Nat → Nat := fun k =>
    match c.graph.find? (fun e => e.node == k) with
    | some e => e.tariff
    | none => 0
  let f : Nat → Nat := fun x => c.scale * x + c.shift
  let g : Nat → Nat := fun y => (y - c.shift) / c.scale
  let raw₂ : Nat → List Nat := fun y =>
    if y ≥ c.shift && (y - c.shift) % c.scale == 0 then (raw₁ (g y)).map f else []
  let price₂ : Nat → Nat := fun y =>
    if y ≥ c.shift && (y - c.shift) % c.scale == 0 then price₁ (g y) else 0
  let fr1 := explore raw₁ c.budget (start c.root)
  let fr2 := explore raw₂ c.budget (start (f c.root))
  let m1 := (tick raw₁ price₁)^[c.fuel] ⟨start c.root, 0⟩
  let m2 := (tick raw₂ price₂)^[c.fuel] ⟨start (f c.root), 0⟩
  return mapFrontier f fr1 == fr2 &&
    mapMeter f m1 == m2 &&
    fr1.queue == c.expectQueue &&
    fr1.terminals == c.expectTerminals &&
    m1.paid == c.expectMeterPaid

end ProviderContractVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one provider-contracts suite")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := ProviderContractVectors.Suite) json)
  if s.version != 1 || s.packedWords.isEmpty || s.projectionMoves.isEmpty ||
      s.canonicalOrders.isEmpty || s.orderIsos.isEmpty then
    throw (IO.userError "unsupported or empty provider-contracts suite")
  for pw in s.packedWords do
    unless ← IO.ofExcept (ProviderContractVectors.checkPackedWord pw) do
      throw (IO.userError s!"packedWord: {pw.name}")
  for pm in s.projectionMoves do
    unless ← IO.ofExcept (ProviderContractVectors.checkProjectionMove pm) do
      throw (IO.userError s!"projectionMove: {pm.name}")
  for co in s.canonicalOrders do
    unless ← IO.ofExcept (ProviderContractVectors.checkCanonicalOrder co) do
      throw (IO.userError s!"canonicalOrder: {co.name}")
  for oi in s.orderIsos do
    unless ← IO.ofExcept (ProviderContractVectors.checkOrderIso oi) do
      throw (IO.userError s!"orderIso: {oi.name}")
  let total := s.packedWords.length + s.projectionMoves.length +
    s.canonicalOrders.length + s.orderIsos.length
  IO.println s!"{total} provider-contract conformance vectors passed"
