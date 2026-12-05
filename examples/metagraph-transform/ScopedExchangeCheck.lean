import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedInterchangeControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferPublication
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCaptureReuse
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedAddressedCommit

namespace ScopedExchangeCheck
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.Binding
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualBinding.Controls
open RuleSyntax RuleSyntax.Metagraph
open ScopedRuleUse.Tests (lam two)
open ScopedInterchangeControls (Roots_ G outer nearest)
open ScopedTransfers (instanceAt)
open ScopedTransferFiring.Tests (heads)
open ScopedHeapTransfer (coded)
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

structure Event where
  «from» : String
  «to» : String
  captureDepth : Option Nat
  useDepth : Option Nat
  capture : Option (List Nat)
  «use» : List String
  demand : Option String
  writer : Option String
  deriving FromJson
structure Row where
  id : String
  word : List String
  expectedRoot : Option String
  initialSwap : Option Bool
  deriving FromJson
structure Family where
  word : List String
  targetOrder : List String
  adjacentSwaps : List Nat
  expectedRoot : String
  deriving FromJson
structure PrefixControl where
  «prefix» : List String
  pair : List String
  initial : Bool
  afterPrefix : Bool
  deriving FromJson
structure Group where
  root : String
  scopeDepth : Nat
  defaultCapture : List Nat
  locations : Json
  events : Json
  runs : List Row
  deriving FromJson
structure DataSet where
  format : String
  root : String
  scopeDepth : Nat
  defaultCapture : List Nat
  locations : Json
  events : Json
  runs : List Row
  independentFamily : Family
  prefixControl : PrefixControl
  nestedScopes : Group
  deriving FromJson

def variableAt : (ctx : List Unit) → Nat → Option (Var ctx ())
  | [],_ => none
  | ()::_,0 => some .zero
  | ()::xs,i+1 => Var.succ <$> variableAt xs i

def term (ctx : List Unit) : SExpr → Except String (Term extended ctx ())
  | .list [.atom "v",.atom ix] => do
    let some v := ix.toNat?.bind (variableAt ctx) | throw s!"variable outside the scope: {ix}"
    return .var v
  | .list [.atom "lam",x] => return lam (← term (()::ctx) x)
  | .list [.atom "pair",x,y] => return pair (← term ctx x) (← term ctx y)
  | _ => throw "expected a variable, pair or binder"
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def parse (ctx : List Unit) (s : String) : IO (Term extended ctx ()) := do
  let stx ← IO.ofExcept ((Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render))
  IO.ofExcept (term ctx stx)

def config (suite : Group) (name : String) : IO G := do
  let e : Event ← IO.ofExcept (suite.events.getObjValAs? _ name)
  let p : Path ← IO.ofExcept (suite.locations.getObjValAs? _ e.from)
  let q : Path ← IO.ofExcept (suite.locations.getObjValAs? _ e.to)
  let ctx := List.replicate (e.captureDepth.getD suite.scopeDepth) ()
  let useCtx := List.replicate (e.useDepth.getD suite.scopeDepth) ()
  let cs : List (Term extended ctx ()) ← (e.capture.getD suite.defaultCapture).mapM fun i =>
    IO.ofExcept ((variableAt ctx i).elim (.error "out of scope") (fun x => .ok (.var x)))
  let us ← e.use.mapM (parse useCtx)
  let request : ScopedInterchangeControls.R ← match cs,us with
    | [a],[x] => pure ⟨(1,0),(0,p),(0,q),ctx,useCtx,.cons a .nil,.cons x .nil⟩
    | [a,b],[x,y] => pure ⟨fId,(0,p),(0,q),ctx,useCtx,.cons a (.cons b .nil),.cons x (.cons y .nil)⟩
    | _,_ => throw (IO.userError "inconsistent formal arity")
  let decision (flag : Option String) : IO (ScopedTransfers.Live.Q extended Nat Bool) := match flag with
    | none => pure (.pure true)
    | some "B.0-is-nearest" => pure nearest
    | some "observe-B.0" => pure (Mettapedia.Machines.ReadOnlyQuery.map (fun _ => true) nearest)
    | some "if-B.0-is-outer-observe-C.0" => pure <| Mettapedia.Machines.ReadOnlyQuery.bind nearest (fun isNearest =>
        if isNearest then .pure true else .read ((0,[0,0,1,0,0]),(two,())) (fun _ => .pure true))
    | _ => throw (IO.userError "unknown permission")
  let g ← decision e.demand; let w ← decision e.writer
  return ⟨request,g,fun _ => w⟩

abbrev World := ScopedTransfers.Schedules.World base declaration outer String
private def expect (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

-- Inspect, without re-running the writer, exactly the typed source and
-- value that the admitted step selected. Check the actual physical
-- read, take and put using the existing executable ground firing checker.
private def physically (s : World) (g : G) (id : String) (after : World)
    (w : LiveAddressed.Checked.World String) : IO (LiveAddressed.Checked.World String) := do
  let some (_,recorded) := after.history.head? | throw (IO.userError "missing firing")
  let q := g.request
  let some val := ScopedOccurrences.read s.roots q.source (q.captureCtx,(declaration q.formal).2) | throw (IO.userError "missing capture")
  let some old := ScopedOccurrences.read s.roots q.dest (q.useCtx,(declaration q.formal).2) | throw (IO.userError "missing take")
  let src := ScopedPorts.address q.source; let dst := ScopedPorts.address q.dest
  let extra := ScopedTransfers.Physical.extra src dst (coded heads val)
  expect (extra.length == (if src=dst then 0 else 1)) "wrong read/take coalescing"
  let value := coded heads (instanceAt q recorded.answer)
  let plan := CataloguePublication.prepared extra dst (coded heads old) value
  let choose (allow : Bool) : LiveAddressed.Checked.Item _ Unit :=
    ⟨plan,dst,⟨.pure (),fun _ _ _ _ => .pure true,fun _ _ _ => .pure true⟩,
      fun e => .pure (match e with | .put loc v => allow && decide (loc=dst ∧ v=value) | _ => false)⟩
  expect ((LiveAddressed.Checked.fire (choose false) id w).isNone) "denied physical write published"
  let some updated := LiveAddressed.Checked.fire (choose true) id w | throw (IO.userError "physical residual refused")
  let rootValue := (after.roots 0).map (coded heads)
  expect (updated.storage.live == w.storage.live && updated.storage.read (0,[]) == rootValue) "physical port changed the wrong part"
  return updated

private def guestRead (s : World) (id : String) : List Nat :=
  match s.history.lookup id with
  | none => []
  | some log => (log.demandReads ++ log.writerReads).filterMap fun (_,reply) =>
    match reply with | some ⟨_,.var v⟩ => some (CommonABT.index v) | _ => none

private def retention (start : World) (choose : String → G) : IO Unit := do
  let a := choose "reverse"
  match h : ScopedTransfers.Live.attempt start.roots a with
  | none => throw (IO.userError "missing first firing")
  | some (_,next) =>
    let step := ((ScopedTransfers.Live.attempt_exact ..).mp h).original
    let write := ((ScopedTransfers.fire_iff ..).mp step).2
    let trail : ScopedTransfers.Reuse.Trail start.roots next := .known [a.request.dest] (.cons write (.nil _))
    let yieldRoot := fun (t : Option (ScopedTransfers.Live.Entry base declaration Nat × Roots_)) =>
      t.bind (fun (_,roots) => (roots 0).map (coded heads))
    for (name,hit,canFire) in [("repeat",true,true),("from-edited",false,true),
      ("guard-repeat",true,false),("grant-repeat",true,false),("log-repeat",true,true)] do
      let g := choose name
      match authorized : ScopedTransfers.Live.prepare start.roots g with
      | none => throw (IO.userError "failed original preparation")
      | some _ =>
        let saved := ScopedTransfers.Reuse.fromPermission authorized
        let actual := ScopedTransfers.Reuse.use? next g saved trail
        let reference := ScopedTransfers.Live.attempt next g
        let missing := ScopedTransfers.Reuse.use? next g saved .unavailable
        let decision := ScopedTransfers.Reuse.validation g.request.source [a.request.dest]
        expect (decision==(hit,1) && actual.isSome==canFire && yieldRoot actual==yieldRoot reference &&
          yieldRoot missing==yieldRoot reference) ("stale reuse: "++name)
        if name=="log-repeat" then
          let some (event,roots) := actual | throw (IO.userError "no retained event")
          expect (guestRead ⟨roots,[(name,event)]⟩ name == [1]) "old decision word slipped through"
    let dep := choose "from-edited"
    let readsAnswer : G := {dep with writer := fun ans => .pure (coded heads (instanceAt dep.request ans) == coded heads ScopedRuleUse.Tests.inner)}
    match prepared : ScopedTransfers.Live.prepare start.roots readsAnswer with
    | none => throw (IO.userError "answer-dependent original refused")
    | some _ => expect (ScopedTransfers.Reuse.use? next readsAnswer
        (ScopedTransfers.Reuse.fromPermission prepared) trail).isNone "writer granted an old answer"
    IO.println "Capture retention: shared-source hits, overlapping-source fallback, fresh demand/writer, and answer-dependent denial passed."

def check (d : DataSet) : IO Unit := do
  expect (d.format=="scoped-transfer-exchange/1" && d.scopeDepth==2) "unknown fixture"
  let root ← parse [] d.root
  let start : World := ⟨fun i => if i=0 then some root else none,[]⟩
  let startP : LiveAddressed.Checked.World String := ⟨[],⟨{0},fun _ => coded heads root⟩,[]⟩
  let names := ((d.runs.flatMap Row.word)++d.independentFamily.word++d.prefixControl.prefix++d.prefixControl.pair).dedup
  let shared : Group := ⟨d.root,d.scopeDepth,d.defaultCapture,d.locations,d.events,d.runs⟩
  let table ← names.mapM fun i => do return (i,← config shared i)
  let choose := fun i => (table.lookup i).getD (ScopedInterchangeControls.ordinary ScopedInterchangeControls.a)
  let step := ScopedTransfers.Schedules.step choose
  let cert := ScopedTransfers.Schedules.certify choose
  retention start choose
  let mut physical := 0
  for row in d.runs do
    if let some want := row.initialSwap then
      let [i,j] := row.word | throw (IO.userError "invalid swap case")
      expect (cert start i j == want) row.id
    let mut state := some (start,startP)
    for i in row.word do
      if let some (s,w) := state then
        match step s i with
        | none => state := none
        | some t =>
          let updated ← physically s (choose i) i t w
          physical := physical+1
          state := some (t,updated)
    let actual := state.bind (fun (t,_) => (t.roots 0).map (coded heads))
    let expected ← row.expectedRoot.mapM fun x => do return coded heads (← parse [] x)
    expect (actual == expected) row.id
    if row.word.contains "log-repeat" then
      let some (s,_) := state | throw (IO.userError "missing observed firing")
      expect (guestRead s "log-repeat" == [if row.word.head? == some "reverse" then 1 else 0]) "erased changed binder observation"
  let family := d.independentFamily
  let expected := coded heads (← parse [] family.expectedRoot)
  let mut all_ := 0
  for order in family.word.permutations do
    let some t := JointRound.run step start order | throw (IO.userError "independent family refused")
    expect ((t.roots 0).map (coded heads) == some expected) "wrong compound-use result"
    expect (t.history.map Prod.fst == order.reverse) "lost within-run chronology"
    let mut typed := start; let mut live := startP
    for i in order do
      let some post := step typed i | throw (IO.userError "missing typed residual")
      live ← physically typed (choose i) i post live; typed := post
      physical := physical+1
    all_ := all_+1
  expect (PrefixExchange.liveCertificate step cert start family.word family.adjacentSwaps == some family.targetOrder) "whole-run certificate"
  let test := d.prefixControl
  let [i,j] := test.pair | throw (IO.userError "expected two events")
  let some reached := JointRound.run step start test.prefix | throw (IO.userError "missing dynamic prefix")
  expect (cert start i j == test.initial && cert reached i j == test.afterPrefix) "checked at the wrong prefix"
  expect ((PrefixExchange.liveCertificate step cert start (test.prefix++[i,j]) [test.prefix.length]).isNone) "invalid prefix exchange"
  let nested := d.nestedScopes
  let entry ← parse [] nested.root
  let sw : World := ⟨fun o => if o=0 then some entry else none,[]⟩
  let image : LiveAddressed.Checked.World String := ⟨[],⟨{0},fun _ => coded heads entry⟩,[]⟩
  let named ← (nested.runs.flatMap Row.word).dedup.mapM fun label => do return (label,← config nested label)
  let get := fun i => (named.lookup i).getD (ScopedInterchangeControls.ordinary ScopedInterchangeControls.a)
  for row in nested.runs do
    let [u,v] := row.word | throw (IO.userError "expected two depth-changing transfers")
    expect (some (ScopedTransfers.Schedules.certify get sw u v) == row.initialSwap) row.id
    let mut typed := sw; let mut live := image
    for label in row.word do
      let some post := ScopedTransfers.Schedules.step get typed label | throw (IO.userError row.id)
      live ← physically typed (get label) label post live; typed := post
      physical := physical+1
    let wanted ← row.expectedRoot.mapM fun x => do return coded heads (← parse [] x)
    expect ((typed.roots 0).map (coded heads) == wanted) row.id
  IO.println s!"{d.runs.length + nested.runs.length} scoped runs; {physical} selected physical firings and as many refused writes; {all_} independent orders, a three-swap certificate and a prefix-sensitive refusal."

end ScopedExchangeCheck
def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "expected scoped-transfer-exchange.json")
  ScopedExchangeCheck.check (← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f) >>= Lean.fromJson?))

