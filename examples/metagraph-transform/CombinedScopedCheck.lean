import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointOrdered
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointControls

/-! Run the original producer and check its actual receipts before trying
the proposed schedule. The expected roots and later queries are built
independently of either the issuer or its transport permutation. -/
namespace CombinedScopedCheck
open Lean
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open LiveKnowledge LiveKnowledge.JointSpecimen
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax
open ScopedOpening
open ScopedOpening.Controls (Slot D E S scope lam caller exportAt blank)
local instance : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance (s : S.Srt) : DecidableEq (S.Op s) := inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)
local instance : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)
local instance (s : E.Srt) : DecidableEq (E.Op s) :=
  inferInstanceAs (DecidableEq (ContextualFrame.Controls.Operator ⊕ ContextualFamily.Operator D s))

structure Plan where
  name : String
  source : List (String × Nat)
  target : List (String × Nat)
  swaps : List Nat
  result : String
  allowC : Bool := true
  callerNames : List Nat := [7]
  limited : Bool := false
  deriving FromJson
structure Visitor where
  plan : String
  jobs : List String
  limit : Option Nat
  agrees : Bool
  deriving FromJson
structure Suite where
  format : String
  plans : List Plan
  windows : List Visitor
  deriving FromJson
def job : String → IO Job
  | "a" => pure .a | "b" => pure .b | "c" => pure .c | "depends" => pure .depends
  | "clash" => pure .clash | "forward" => pure .forward | "pre" => pure .pre | "post" => pure .post
  | x => throw <| IO.userError s!"bad label {x}"
def decode (w : List (String × Nat)) := w.mapM fun (i,s) => return (← job i,s)
def require (b : Bool) (msg : String) : IO Unit := unless b do throw <| IO.userError msg
abbrev Z := Job × Nat
abbrev Word := List Z
def sameTiming : SetStore.AskTiming → SetStore.AskTiming → Bool
  | .beforeTells,.beforeTells | .afterTells,.afterTells => true | _,_ => false
def sameObs : Observation S D → Observation S D → Bool
  | ⟨Γ,(),x⟩, ⟨Δ,(),y⟩ => if h : Γ=Δ then Chain.sameTerm (h ▸ x) y else false
def sameQuery (a b : Query D) := sameObs a.1 b.1 && sameObs a.2 b.2
def sameFacts (a b : Facts D) := a.equal.isEqv b.equal sameQuery && a.apart.isEqv b.apart sameQuery
def sameReq (a b : Cut.Request D) :=
  sameTiming a.timing b.timing && a.guards.isEqv b.guards (fun x y => x.1 == y.1 && sameQuery x.2 y.2) &&
    sameFacts a.matching b.matching && sameFacts a.tells b.tells
def ask (st : State) (q : Query D) :=
  inspect (History.facts st.batches) (History.current st.saved).result q true 32

def checkReached (st : State) (w : Word) : IO Unit := do
  require (st.history.map Prod.fst == w.reverse ++ [(.old,99)]) "incorrect prefix or overwritten entry receipt"
  let mut a := none
  let mut b := none
  let mut c := none
  for (j,n) in w do
    match j with
    | .a | .forward => a := some n
    | .c => c := some (a.getD 0,n)
    | _ => b := some n
  let expect := Chain.root ((a.map Chain.product).getD blank) ((b.map Chain.product).getD blank)
    ((c.map (fun v => Chain.consumption v.1 v.2)).getD blank)
  require ((st.roots 0).any (Chain.sameTerm expect) && (st.roots 3).any (Chain.sameTerm (lam (exportAt 41))) &&
    (st.roots 1).isNone) "the original occurrence or its distant sibling changed"
  for ((j,n),e) in Activations.emitted st w.length do
    let body := e.entry.answer (ScopedOpening.Activation.key n Slot.matcher)
    if j == .c then
      let some i := (w.takeWhile (· != (.c,n)) |>.reverse.find? (fun v => v.1 == .a || v.1 == .forward))
        | throw <| IO.userError "consumer without producer"
      let val := ScopedOpening.Controls.pair (ScopedOpening.Controls.pair (exportAt i.2) (exportAt i.2))
        (ScopedOpening.Controls.pair (.var .zero) caller)
      require (Chain.sameTerm body val && e.entry.demandReads.map Prod.fst == [Chain.leftPort] &&
        e.entry.writerReads.map Prod.fst == [Chain.leftPort,Chain.rightPort] &&
        e.reads.map Prod.fst == [Chain.leftPort]) "wrong consumer capture or ordered reads"
      require (ask st (eqn (Γ:=[]) (exportAt i.2) (exportAt n)) == .equal) "consumer no longer linked to A"
    else
      require (Chain.sameTerm body Chain.seed && e.entry.demandReads.isEmpty && e.entry.writerReads.isEmpty &&
        e.reads.isEmpty) "fabricated producer reads or wrong capture"
    if j == .a || j == .b || j == .c || j == .post then
      let v := ask st (eqn (Γ:=[]) (exportAt n) (ScopedOpening.Controls.marker .left))
      require (v == (if j == .a || j == .c then .different else .equal)) s!"wrong retained constraint on {repr j}: {repr v}"
  require (ask st (eqn (Γ:=[]) (exportAt 70) (ScopedOpening.Controls.marker .left)) == .different &&
    ask st (eqn (Γ:=[]) (exportAt 71) caller) == .equal) "entry knowledge was lost"

def why : Publication.Stop → String
  | .matchDenied => "match" | .guard => "guard" | .conflict => "conflict" | .unresolved => "unresolved"
  | .missingPart => "missing" | .publication => "publication"
def checkPlan (s : State) (p : Plan) : IO String := do
  let a ← decode p.source
  let b ← decode p.target
  let (l,end_) := Firings.play (Activations.op book) money s a
  match end_ with
  | .stopped id e rest =>
    let used := a.take (a.length - rest.length - 1)
    require (used ++ [id] ++ rest == a) "wrong source continuation"
    checkReached l used
    return "source-" ++ why e
  | .complete =>
    checkReached l a
    let trace := Activations.emitted l a.length
    let some swaps := Activations.check book money (registry p.allowC) s [0,3] p.callerNames.toFinset trace b p.swaps
      | return "declined"
    let π := NameAlignment.perm swaps
    let cost (z : Z) := if p.limited && z.1 == .c then {money z with tellFuel := 0} else money z
    let (r,out) := Firings.play (Activations.op book) cost s b
    let done_ := match out with
      | .complete => b
      | .stopped _ _ rest => b.take (b.length - rest.length - 1)
    checkReached r done_
    for (z,e') in Activations.emitted r done_.length do
      let some (old,e) := trace.find? (fun x => ScopedOpening.Export.tag π x.1 == z)
        | throw <| IO.userError "receipt missing from the original run"
      let exp := ScopedOpening.Export.record π (ScopedOpening.readback (ScopedOpening.Activation.key old.2 Slot.matcher) e.entry)
      require (Chain.sameTerm exp.body (e'.entry.answer (ScopedOpening.Activation.key z.2 Slot.matcher)) &&
        Chain.sameReads exp.demandReads e'.entry.demandReads && Chain.sameReads exp.writerReads e'.entry.writerReads &&
        Chain.sameReads (ScopedOpening.Export.reads π e.reads) e'.reads && sameReq (Renaming.request π e.request) e'.request)
        "transport changed a raw receipt or a signed constraint"
    match out with
    | .complete => return "complete"
    | .stopped id e rest =>
      require (p.limited && id.1 == .c && done_ ++ [id] ++ rest == b) "wrong target cut"
      return "target-" ++ why e

def sameOffer (a b : Activations.Receipt book) :=
  a.1.1 == b.1.1 && Chain.sameTerm a.1.2.body b.1.2.body &&
    Chain.sameReads a.1.2.demandReads b.1.2.demandReads && Chain.sameReads a.1.2.writerReads b.1.2.writerReads &&
    sameReq a.2.1 b.2.1 && Chain.sameReads a.2.2 b.2.2

def checkWindow (s : State) (plans : List Plan) (v : Visitor) : IO Unit := do
  let some p := plans.find? (fun p => p.name == v.plan) | throw <| IO.userError v.plan
  let a ← decode p.source
  let b ← decode p.target
  let chosen ← v.jobs.mapM job
  let keep := fun j => chosen.contains j
  let (l,.complete) := Firings.play (Activations.op book) money s a | throw <| IO.userError "incomplete source for order check"
  let trace := Activations.emitted l a.length
  let some swaps := Activations.check book money (registry p.allowC) s [0,3] p.callerNames.toFinset trace b p.swaps
    | throw <| IO.userError "no semantic certificate for order check"
  let π := NameAlignment.perm swaps
  let cost (z : Z) := if p.limited && z.1 == .c then {money z with tellFuel := 0} else money z
  let (r,out) := Firings.play (Activations.op book) cost s b
  let n ← match out with
    | .complete => pure b.length
    | .stopped id why rest => do
      require (p.limited && id.1 == .c && why == .unresolved && v.limit.isNone) "not an original undecided cut"
      pure (b.length - (rest.length+1))
  let originalKeys := Activations.window v.limit (Activations.tickets keep (a.map (ScopedOpening.Export.tag π)))
  let reachedKeys := Activations.window v.limit (Activations.tickets keep (b.take n))
  let comparison := if p.limited then reachedKeys.isPrefixOf originalKeys else originalKeys == reachedKeys
  let original := Activations.window v.limit (Activations.orderedOffers book keep
    ((trace.map (Activations.public_ book)).map (Activations.moved book π)))
  let reached := Activations.window v.limit (Activations.orderedOffers book keep
    ((Activations.emitted r n).map (Activations.public_ book)))
  let actual := reached.isEqv (if p.limited then original.take reached.length else original) sameOffer
  require (comparison == v.agrees && actual == v.agrees) s!"original receipt order: {v.plan}, {v.jobs}, {v.limit}"

def check (d : Suite) : IO Unit := do
  require (d.format=="combined-scoped-runs-v1") "unrecognized fixture"
  let .ok s := begin_ | throw <| IO.userError "failed to establish earlier observed activation"
  require (Activations.reserve book s [0,3] {7} == ({7,41,70,71,99}:Finset Nat)) "wrong reserved scope inventory"
  for p in d.plans do
    let got ← try checkPlan s p catch e => throw <| IO.userError s!"{p.name}: {e}"
    require (got == p.result) s!"{p.name}: got {got}, expected {p.result}"
  for v in d.windows do checkWindow s d.plans v
  IO.println s!"{d.plans.length} original-run and live-cut controls; {d.windows.length} ordered visitor windows"

end CombinedScopedCheck
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected combined-scoped-runs.json"
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  CombinedScopedCheck.check (← IO.ofExcept (Lean.fromJson? data))

