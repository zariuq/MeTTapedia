import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRetryCursor
import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationControls
import Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedRetryOrigins
import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationCursorLoan
import Lean.Data.Json

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Machines.Cursor
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEAddressedEquationBranch HEStampedEquationOrigins HEPinnedEquationCommit HEEquationRetryCursor
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RuleDomains Publication StrategyReads
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
set_option autoImplicit false
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

private def expect (msg : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError msg)
private def app (head : String) (xs : List Atom) := Atom.expression (.symbol head :: xs)
private def rule (l r : Atom) := app "=" [l,r]
private def start (data : List Atom) : StampedSnapshots.Machine Atom :=
  StampedSnapshots.initial (data.foldl StampedSnapshots.add StampedSnapshots.empty)
private def entry : Lookup := ⟨7,13⟩
private def flag : Tree := .leaf [true]
private def held : Tree := .leaf [false]
private def site : Address Nat := (4,[1])
private def strategy : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ _ n i => .pure (n==3 && i==1)
  contracts := fun _ _ _ => .read ((4,[0]),.value) fun r => .pure (decide (r = some (.value flag)))
private def permit (w : Write Nat) : Q Nat Bool :=
  .read ((3,[]),.value) fun v => .pure (match w with
    | .put loc _ => decide (loc=site ∧ v=some (.value flag)) | _ => false)
private def guest (old sibling demand auth : Tree) : Store Nat :=
  ⟨{3,4},fun n => if n=3 then auth else .node [] [demand,old,sibling]⟩

private def outcome : Verdict → String
  | .published _ => "published" | .endOfOffers => "end" | .wrongCitation => "wrong"
  | .unavailable => "unavailable" | .refused => "refused"

private def ground : IO Unit := do
  let c := HEAddressedEquationControls.call
  let eq := FrontierControls.rule
  let init := start [.symbol "gone",FrontierControls.missedRule,.symbol "metadata",eq,.symbol "tail",eq]
  let m := (StampedSnapshots.apply init (.remove 0)).1
  let some inv := HEEquationRetryCursor.enter m.store entry c [] 0 24 | throw (IO.userError "incomplete entry")
  expect "empty fuel is not an empty lookup" (HEEquationRetryCursor.enter m.store entry c [] 0 0).isNone
  let some (o,rest) := cut inv 1 | throw (IO.userError "missing original retry")
  expect "different orders" (inv.offers.map (·.work.position) == [2,4] && inv.offers.map (·.slot) == [3,5])
  let retired := (StampedSnapshots.apply m (.remove o.slot)).1
  let later := (StampedSnapshots.apply retired (.add eq)).1
  let some new_ := HEEquationRetryCursor.enter later.store ⟨7,14⟩ c [] 0 24 | throw (IO.userError "new lookup")
  expect "same visible ranks, new stable slot" (new_.offers.map (·.work.position) == [2,4] &&
    new_.offers.map (·.slot) == [3,6])
  let b := branch c Completed.Policy.unmarked Completed.Frame.empty o rest
  let good := guest b.old b.old flag flag
  let citation := cite entry 1 o
  let expected := RetainedSpace.join (bank o.slot (raw o.work))
    ((apply? good (.put site b.next)).getD good)
  let original := Backing.pinned entry inv.entry later.store
  let check_ := fun src pos claim s => check inv pos src Completed.Policy.unmarked Completed.Frame.empty s
    site strategy permit [] claim
  for src in [original,.ownedWord] do
    let .published result := check_ src 1 citation good | throw (IO.userError "original did not publish")
    expect "one write on live side only" (result.storage.live == expected.live &&
      result.storage.label (RetainedSpace.liveId 4) == expected.label (RetainedSpace.liveId 4) &&
      result.storage.read (RetainedSpace.savedId o.slot,[]) == some (atomCode (raw o.work)) &&
      result.log.map Prod.fst == [citation])
  for (label,v,want) in [
      ("wrong call",check_ original 1 {citation with lookup:=⟨7,14⟩} good,"wrong"),
      ("wrong owner",check_ original 1 {citation with lookup:=⟨3,13⟩} good,"wrong"),
      ("wrong emission ordinal",check_ original 1 {citation with emitted:=0} good,"wrong"),
      ("wrong source rank",check_ original 1 {citation with declaration:=1} good,"wrong"),
      ("equal other original",check_ original 1 {citation with slot:=3} good,"wrong"),
      ("replacement slot",check_ original 1 {citation with slot:=6} good,"wrong"),
      ("released without copy",check_ .lost 1 citation good,"unavailable"),
      ("other handle same timestamp",check_ (.pinned ⟨7,14⟩ inv.entry later.store) 1 citation good,"unavailable"),
      ("other entry timestamp",check_ (.pinned entry new_.entry later.store) 1 citation good,"unavailable"),
      ("current demand",check_ original 1 citation (guest b.old b.old held flag),"refused"),
      ("current writer",check_ original 1 citation (guest b.old b.old flag held),"refused"),
      ("wrong pending packet",check_ original 1 citation (guest flag b.old flag flag),"refused"),
      ("exhausted",check_ original 2 citation good,"end")] do
    expect label (outcome v == want)
  IO.println "Ground retry after retirement: owned and borrowed publish the same path copy; 13 refusal, identity and exhaustion controls."

private def lifetime : IO Unit := do
  let c := HEAddressedEquationControls.call
  let eq := FrontierControls.rule
  let start_ : HEEquationCursorLoan.Host := ⟨7,(start [eq,eq]).store,Mettapedia.Machines.GenerationInvalidation.initial⟩
  let some (h,orig,inv) := HEEquationCursorLoan.openCall 16 start_ 0 c [] 0 24 | throw (IO.userError "failed original")
  let some (h',copy) := HEEquationCursorLoan.clone 16 h orig 3 | throw (IO.userError "failed clone")
  let closed := HEEquationCursorLoan.close h' orig
  expect "only original closed" ((HEEquationCursorLoan.lookup closed orig).isNone && (HEEquationCursorLoan.lookup closed copy).isSome)
  let some (reopened,other,newCall) := HEEquationCursorLoan.openCall 16 closed 0 c [] 0 24 | throw (IO.userError "failed reopen")
  expect "identical entry timestamp does not authenticate another call" (newCall.entry == inv.entry && newCall.ticket != inv.ticket &&
    other.slot == orig.slot && other.generation != orig.generation && (HEEquationCursorLoan.lookup reopened orig).isNone)
  let notClosed := HEEquationCursorLoan.close reopened orig
  expect "stale close cannot close current reader" ((HEEquationCursorLoan.lookup notClosed other).isSome)
  let reached := HEEquationCursorLoan.advance notClosed [.remove 1,.add eq]
  let some (o,rest) := cut inv 1 | throw (IO.userError "missing original")
  let b := branch c Completed.Policy.unmarked Completed.Frame.empty o rest
  let usePin := fun ref => outcome (check inv 1 (HEEquationCursorLoan.backing reached ref)
    Completed.Policy.unmarked Completed.Frame.empty (guest b.old b.old flag flag) site strategy permit [] (cite inv.ticket 1 o))
  expect "surviving clone" (usePin copy == "published")
  expect "returned handle" (usePin orig == "unavailable")
  expect "reopened, right contents but wrong invocation" (usePin other == "unavailable")
  expect "foreign registry" (usePin {copy with owner:=12} == "unavailable")
  expect "refuse generation wrap" ((HEEquationCursorLoan.clone reached.registry.generation reached copy 4).isNone &&
    (HEEquationCursorLoan.openCall reached.registry.generation reached 4 c [] 0 24).isNone)
  IO.println "8 loan controls: clone, close, same-timestamp reopen, foreign owner, stale close, bounds and real retry."

private structure Port where
  ordinal : Nat
  rank : Nat
  savedHead : Bool
  fixedCaller : Bool
  locals : List String
  deriving Lean.FromJson, DecidableEq

private structure Native where
  wide : Bool
  indexed : Bool
  offers : List Port
  deriving Lean.FromJson

private def project (i : Nat) (o : Offer) : Option Port := do
  let .expression [.symbol tag,.var a,.var b] := o.work.body | none
  return ⟨i,o.work.position,tag=="saved",o.work.bindings.resolve "caller" 100 == some (.symbol "fixed"),[a,b]⟩

private def portAgreement (expected actual : List Port) : Bool :=
  let rigid := fun (p : Port) => (p.ordinal,p.rank,p.savedHead,p.fixedCaller,p.locals.length)
  expected.map rigid == actual.map rigid &&
    (NameAlignment.align ({"caller"} : Finset String) (expected.flatMap Port.locals) (actual.flatMap Port.locals)).isSome

private def nativeControls (expected : List Port) : IO Unit := do
  let input ← IO.getStdin
  let mut configs : List (Bool × Bool) := []
  repeat
    let l ← input.getLine
    if l.isEmpty then break
    let wire : Native ← IO.ofExcept (Lean.Json.parse l >>= Lean.fromJson?)
    expect "repeated configuration" (!configs.contains (wire.wide,wire.indexed))
    configs := (wire.wide,wire.indexed)::configs
    expect "native original projected port" (portAgreement expected wire.offers)
    let [a,b] := wire.offers | throw (IO.userError "missing original")
    let [x,_] := a.locals | throw (IO.userError "missing private")
    for bad in [[a],[b,a],[a,b,b],[a,{b with rank:=a.rank}],
        [a,{b with ordinal:=0}],[a,{b with locals:=a.locals}],
        [a,{b with locals:=[x,"split"]}],[a,{b with locals:=["caller","caller"]}],
        [a,{b with fixedCaller:=false}],[a,{b with savedHead:=false}]] do
      expect "distinguishable corrupted capture" (!portAgreement expected bad)
  expect "compact and wide under both matching backends" (configs.length==4)
  IO.println "4 retained native words matched Lean's independently opened observation; 40 corrupted words refused."

private def openControls (wire : Bool) : IO Unit := do
  let lx := Atom.var "local"
  let lhs := app "retry-origin-f" [.var "x",.symbol "fixed"]
  let clause := rule lhs (app "saved" [lx,lx])
  let miss := rule (app "retry-origin-f" [.symbol "fixed",.symbol "fixed"]) (.symbol "fixed")
  let c : Call := {HEAddressedEquationControls.call with
    original:=Entry.Value.ofAtom (app "retry-origin-f" [.symbol "wanted",.var "caller"])}
  let m := start [.symbol "fixed",miss,clause,.symbol "saved",clause]
  let es := entries m.store (StampedSnapshots.start m.store)
  let read (n : Nat) := capture es c [] n 128
  let some [a,b] := read 0 | throw (IO.userError "two independently opened offers required")
  let name (o : Offer) : Option String := match o.work.body with
    | .expression [.symbol "saved",.var x,.var y] => if x=y then some x else none
    | _ => none
  let some x := name a | throw (IO.userError "split a repeated private")
  let some y := name b | throw (IO.userError "split a repeated private")
  expect "fresh per original candidate" (x != y && x != "caller" && y != "caller")
  let some [protectedA,_] := capture es {c with scope:=[x]} [] 0 128 | throw (IO.userError "protected capture")
  expect "a caller-scope private cannot be reissued" ((name protectedA).isSome && name protectedA != some x)
  expect "projected caller" ([a,b].all fun o => o.work.bindings.resolve "caller" 100 == some (.symbol "fixed"))
  let some later := read 200 | throw (IO.userError "second supply incomplete")
  let items (word : List Offer) := word.map (fun v => (v.slot,site,v.work))
  let align := HEEquationWordAlignment.align (HEAlignedEquationPublication.publicNames c []) []
  expect "whole-word independent supplies" (align (items [a,b]) (items later)).isSome
  let some shared := CheckedEquationFrontier.query (space es) [] (c.expected::c.live) c.original.erase
    c.activation.bindings 0 128 | throw (IO.userError "shared batch incomplete")
  expect "one private cannot become two via any bijection"
    (align (HEEquationWordAlignment.enter (fun i => (es[i]?.map Prod.fst).getD es.length) site shared) (items [a,b])).isNone
  let claim := items later
  let yes := HEAlignedRetryOrigins.compare m.store entry entry c site [] [] 0 128 claim
  expect "complete independent proposal" (yes.bind id).isSome
  expect "lookup identity is rigid" (HEAlignedRetryOrigins.compare m.store entry ⟨7,12⟩ c site [] [] 0 128 claim == some none)
  expect "unknown word not an empty match" (HEAlignedRetryOrigins.compare m.store entry entry c site [] [] 0 0 []).isNone
  let some claimed := List.head? claim | throw (IO.userError "missing proposal")
  let change := fun (i : Nat × Address Nat × EquationWork) => (i.1,site,i.2.2)
  let changed := claim.set 1 (change claimed)
  expect "equal clause text cannot stand for its sibling" ((HEAlignedRetryOrigins.compare m.store entry entry c site [] [] 0 128 changed).bind id).isNone
  if wire then
    let some ports := ([a,b].zipIdx).mapM (fun (o,i) => project i o) | throw (IO.userError "unsupported native observation")
    nativeControls ports
  IO.println "Two candidate-local private scopes, caller projection, two fresh supplies and the merged-name negative passed."

private def emissionDifferential : IO Unit := do
  let c := HEAddressedEquationControls.call
  let alphabet := [FrontierControls.rule,FrontierControls.missedRule,.symbol "inert",
    rule (.var "X") (app "v" [.var "Y",.var "Y"])]
  let rec words : Nat → List (List Atom)
    | 0 => [[]]
    | n+1 => (words n).flatMap (fun tail => alphabet.map (·::tail))
  let observe := fun (result : Option (List Offer)) =>
    result.map (List.map (fun o => (o.slot,ContextualData.equationWorkData o.work)))
  let mut total := 0
  let mut unfinished := 0
  let mut multiple := 0
  let mut completeEmpty := 0
  for n in [:5] do
    for symbols in words n do
      -- A sparse source with a gap between every pair of physical slots.
      let es := symbols.zipIdx.map (fun (t,i) => (2*i+1,t))
      for fuel in [0,2,24] do
        let actual := HEEquationEmission.captureAtEmission es c [] 0 fuel
        let reference := capture es c [] 0 fuel
        expect "one-pass vs complete word plus ordinal readback" (observe actual == observe reference)
        total := total+1
        match actual with
        | none => unfinished := unfinished+1
        | some [] => completeEmpty := completeEmpty+1
        | some (_::_::_) => multiple := multiple+1
        | _ => pure ()
  expect "all comparison classes exercised" (unfinished>0 && multiple>0 && completeEmpty>0)
  IO.println s!"{total} sparse-source differentials: {unfinished} unfinished; {completeEmpty} completed empty; {multiple} with multiple original offers."

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--native-stdin"] do throw (IO.userError "expected --native-stdin or no arguments")
  ground
  lifetime
  openControls (!args.isEmpty)
  emissionDifferential

