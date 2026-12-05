import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrderFiring
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrderExchange
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrderWork
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseAttemptBudget
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClausePostings
import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternPrefixCompilation
import Algorithms.MeTTa.Simple.Parser
import Lean.Data.Json

/-! Compare prepared and original PeTTa selection, including original
bindings, current bodies and physical positions. Export a ground
counterexample for independent guest runtimes on each supported case. -/
namespace ClauseOrderCheck
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.SpaceTheory
open PeTTaRelativeClauseOrder
open PeTTaStoredApplication (Slot Hit named select hits)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

structure Sample where
  name : String
  patterns : List (List String)
  order : List Nat
  result : String
  probes : List (List String)
  host : Bool
  deriving FromJson
structure Suite where
  format : String
  plans : List Sample
  deriving FromJson

partial def atom : SExpr → Atom
  | .atom x => if x.startsWith "$" then .var (x.drop 1).toString else
      match x.toInt? with | some n => .grounded (.int n) | none => .symbol x
  | .list xs => .expression (xs.map atom)
def parse (s : String) : IO Atom := do
  return atom (← IO.ofExcept ((Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)))
partial def render : Atom → String
  | .expression xs => "("++String.intercalate " " (xs.map render)++")"
  | .symbol s => s | .var n => "$"++n | .grounded (.int n) => toString n
  | .grounded _ => "<opaque>"
def check_ (b : Bool) (why : String) : IO Unit := unless b do throw <| IO.userError why
def head_ := "clause-order-test"
def rule (ps : List Atom) (body : Atom) := Atom.expression [.symbol "=",.expression (.symbol head_ :: ps),body]
def catalogue (ps : List (List Atom)) := .symbol "metadata" :: ps.zipIdx.flatMap (fun (args,i) =>
  [rule args (.symbol ("hit"++toString i)),.symbol "metadata"])
def sameHit (a b : Hit) :=
  a.id==b.id && a.bindings==b.bindings && a.equation.head==b.equation.head &&
  a.equation.arguments==b.equation.arguments && a.equation.body==b.equation.body
def passive : PeTTaHeadReplayAdmission.Recorded := fun _ _ => some .data

open ValuePatternProbes (Axis Key Answer)
open PeTTaClausePostings (Probe Allow)
def hashKey : Key → Fin 11
  | .symbol s => ⟨s.toList.foldl (fun n c => n+c.toNat) 0 % 11,Nat.mod_lt _ (by decide)⟩
  | .arity n => ⟨n % 11,Nat.mod_lt _ (by decide)⟩
def paths : List ValuePatternProbes.Path :=
  [[],[.port 0],[.port 1],[.port 2],[.port 0,.port 1],[.first],[.rest],[.rest,.first],[.first,.port 2]]
def axes : List Probe := [0,1,2].flatMap (fun n => paths.map (fun p => ⟨n,p⟩))
def allOpen : Allow := fun _ _ _ _ => true

def comparePostings (slots : List Slot) (vs : List Atom) : IO Unit := do
  let source := slots.filterMap (select vs)
  for qs in [[],axes,axes.reverse,axes.take 4 ++ axes.take 4] do
    for hash_ in [hashKey,fun _ => (0 : Fin 11)] do
      let tables := PeTTaClausePostings.compiled hash_ allOpen (shape slots) qs
      for reply in [(fun (q : Probe) => PeTTaClausePostings.question q vs),
                    fun q => if q.argument==0 then .pending else PeTTaClausePostings.question q vs,
                    fun _ => Answer.pending] do
        let actual := PeTTaClausePostings.offers hash_ tables slots vs reply
        check_ (actual.isEqv source sameHit) "candidate intersection changed an original hit"

def sample (s : Sample) (wire : Bool) : IO Unit := do
  let ps ← s.patterns.mapM (List.mapM parse)
  let probes ← s.probes.mapM (List.mapM parse)
  let atoms := catalogue ps
  let slots := named atoms head_
  let mut witness := none
  let mut words := probes
  match prepare slots s.order with
  | .invalidOrder => check_ (s.result=="invalid") s.name; return
  | .conflict w =>
    check_ (s.result=="conflict" && isGroundAtom (.expression w.arguments) &&
      w.first < slots.length && w.later < w.first) s.name
    let emitted := (gather slots s.order).filterMap (select w.arguments)
    let original := hits atoms head_ w.arguments
    let seen := emitted.map (·.id)
    let some fst := slots[w.first]? | throw <| IO.userError "missing first occurrence"
    let some snd := slots[w.later]? | throw <| IO.userError "missing second occurrence"
    check_ (seen.idxOf fst.1 < seen.idxOf snd.1 && seen.contains snd.1 &&
      !emitted.isEqv original sameHit) ("missing separating occurrence "++s.name)
    witness := some (w.arguments.map render)
    words := w.arguments :: words
  | .ready p =>
    check_ (s.result=="ready") s.name
    for v in probes do
      let have_ := (gather slots s.order).filterMap (select v)
      check_ (have_.isEqv (hits atoms head_ v) sameHit) ("different original receipt: "++s.name)
      let got := (execute p passive atoms head_ v).map ConfigurationEncoding.controlData
      let want := ConfigurationEncoding.controlData (Eval.application (SpaceSemantics.index atoms) head_ v)
      check_ (got==some want) ("changed entry control: "++s.name)
  if !wire then for vs in words do
    comparePostings slots vs
    comparePostings (gather slots s.order) vs
  if wire && s.host then
    for vs in words do
      let original := hits atoms head_ vs
      let target := (gather slots s.order).filterMap (select vs)
      let rhs := fun (x : Hit) => render x.equation.body
      IO.println <| (Json.mkObj [("name",toJson s.name),("arguments",toJson (vs.map render)),
        ("witness",toJson witness),("source",toJson (original.map rhs)),("target",toJson (target.map rhs))]).compress

def changes : IO Unit := do
  let embed (ps : List (List String)) := ps.map (fun xs => xs.map Atom.symbol)
  let old := catalogue (embed [["red"],["blue"]])
  let .ready p := prepare (named old head_) [1,0] | throw <| IO.userError "no original plan"
  let next := [.symbol "extra",.symbol "extra",rule [.symbol "red"] (.symbol "new-body"),
    rule [.symbol "blue"] (.symbol "cold")]
  let got := execute p passive next head_ [.symbol "red"]
  let want := Eval.Control.sequence [.evaluate [] (.symbol "new-body")] []
  check_ (got.map ConfigurationEncoding.controlData==some (ConfigurationEncoding.controlData want)) "stale body"
  let changed := next ++ [rule [.var "anything"] (.symbol "added")]
  check_ ((execute p passive changed head_ [.symbol "red"]).isNone) "reused after overlapping insertion"
  let samePrinted := [.symbol "zero",rule [.symbol "red"] (.symbol "same"),rule [.symbol "red"] (.symbol "same")]
  let .conflict w := prepare (named samePrinted head_) [1,0] | throw <| IO.userError "deduplicated original occurrences"
  let distinct := hits samePrinted head_ w.arguments
  check_ (distinct.map (·.id)==[1,2] && distinct.map (·.equation.body)==[.symbol "same",.symbol "same"]) "wrong duplicate witness"
  let ctor := Atom.expression [.symbol "tag",.var "x"]
  let active := [rule [ctor] (.symbol "body")]
  let .ready q := prepare (named active head_) [0] | throw <| IO.userError "no active-head shape"
  for use_ in [some PeTTaHeadReplayAdmission.HeadUse.goal,none] do
    check_ ((execute q (fun _ _ => use_) active head_ [.symbol "z"]).isNone) "skipped active or unknown guard on a miss"
  for vs in [[],[.symbol "notRed"],[.symbol "red",.symbol "extra"]] do
    let actual := (execute p passive old head_ vs).map ConfigurationEncoding.controlData
    check_ (actual==some (ConfigurationEncoding.controlData (Eval.application (SpaceSemantics.index old) head_ vs)))
      "changed arity classification"

def projectionControls : IO Unit := do
  let ps ← [["(cons a $xs)","$xs"],["(a b c)","(b z)"]].mapM (List.mapM parse)
  let vs ← ["(a b c)","(b c)"].mapM parse
  let ss := named (catalogue ps) head_
  let key : Probe := ⟨0,[Axis.port 0]⟩
  let tail : Probe := ⟨1,[Axis.port 1]⟩
  let fst : Probe := ⟨0,[Axis.first]⟩
  let ind (qs : List Probe) (args : List Atom) :=
    PeTTaClausePostings.indices hashKey ss.length (PeTTaClausePostings.compiled hashKey allOpen (shape ss) qs)
      (fun q => PeTTaClausePostings.question q args)
  check_ (ind [key] vs==[0,1] && ind [key,tail] vs==[0] && ind [tail,key] vs==[0]) "rival-key regression"
  let other ← ["(z b c)","(b c)"].mapM parse
  check_ (ind [key] other==[0] && ind [key,fst] other==[]) "logical head is not raw port zero"
  let guarded : Allow := fun _ _ rev _ => !rev.isEmpty
  check_ ((PeTTaClausePostings.field guarded 1 ps[1]! key).isNone) "descendant reopened an opaque root"
  let left := Atom.grounded (.int 1)
  check_ ((ValuePatternLanguage.overlap [left] [.symbol "1"]).isNone &&
    (ValuePatternLanguage.overlap [left] [left]).isSome) "number versus a symbol spelled identically"
  let old := catalogue [[.symbol "red"],[.symbol "blue"]]
  let .ready p := prepare (named old head_) [1,0] | throw <| IO.userError "no posting plan"
  let ix := PeTTaClausePostings.preindex hashKey allOpen p axes
  let now := [.symbol "pad",.symbol "pad",rule [.symbol "red"] (.symbol "current"),rule [.symbol "blue"] (.symbol "fresh")]
  let v := [Atom.symbol "red"]
  let actual := PeTTaClausePostings.enter hashKey p ix passive now head_ v (fun q => PeTTaClausePostings.question q v)
  let expected := Eval.Control.sequence [.evaluate [] (.symbol "current")] []
  check_ (actual.map ConfigurationEncoding.controlData == some (ConfigurationEncoding.controlData expected)) "posting retained a stale body"
  let future := now ++ [rule [.var "x"] (.symbol "added")]
  check_ ((PeTTaClausePostings.enter hashKey p ix passive future head_ v (fun _ => .pending)).isNone) "stale abstract plan issued"
  IO.println "Shared-path, opaque-prefix, proper-tail, grounded-key and retained-posting controls passed."

def exchangeControls : IO Unit := do
  let ps := [[Atom.symbol "red"],[.symbol "blue"],[.var "x"],[.symbol "green"]]
  let ss := named (catalogue ps) head_
  let calls := [[Atom.symbol "red"],[.symbol "blue"],[.symbol "green"],[.expression []]]
  let original := fun vs => ss.filterMap (select vs)
  let mut ready := 0
  let mut cuts := 0
  for ns in (List.range ss.length).permutations do
    let route := gather ss ns
    let word := route.map PeTTaClauseOrder.descriptor
    let inv := PeTTaClauseOrder.Work.inversions word
    let outcome := Mettapedia.Machines.ReadOnlyQuery.run PeTTaClauseOrder.Work.resolve (PeTTaClauseOrder.Work.asks inv)
    let good := cellsAgree calls original route
    check_ (good == (PeTTaClauseOrder.diagnose route).isNone && good == outcome.answer.isNone) "permutation admission"
    if good then
      ready := ready+1
      check_ (outcome.reads.length==inv.length) "missing preparation checks"
    else
      check_ (!outcome.reads.isEmpty && decide (outcome.reads.length ≤ inv.length) &&
        (outcome.reads.getLast?).any (fun x => x.2.isSome)) "wrong first overlap boundary"
      if outcome.reads.length < inv.length then cuts := cuts+1
  check_ (ready > 0 && ready < 24 && cuts > 0) "insufficient exchange test diversity"
  check_ ((PeTTaClauseOrder.Work.inversions (ss.map PeTTaClauseOrder.descriptor)).isEmpty) "sorted catalogue solved an overlap"
  IO.println s!"24 permutations, {ready} legal for every fixture call; {cuts} early conflict cuts."
where
  cellsAgree (qs : List (List Atom)) (source : List Atom → List Hit) (ss : List Slot) :=
    qs.all (fun q => (ss.filterMap (select q)).isEqv (source q) sameHit)

def budgets : IO Unit := do
  let ps := [[Atom.symbol "a"],[.symbol "b"]]
  let atoms := catalogue ps
  let ss := named atoms head_
  check_ ((PeTTaClauseOrder.diagnose ss.reverse).isNone && !PeTTaClauseOrder.Attempts.qualify atoms head_ ss.reverse)
    "answer-only and inspection budget conflated"
  let deadA := Atom.expression [.symbol "cons",.var "x",.symbol "bad"]
  let deadB := Atom.expression [.symbol "cons",.symbol "y",.symbol "bad"]
  let more := catalogue [[deadA],[deadB],[.symbol "z"]]
  let slots := named more head_
  for plan in [[1,0,2],[0,2,1]] do
    let route := gather slots plan
    let pass := PeTTaClauseOrder.Attempts.qualify more head_ route
    let mut same := true
    for v in [Atom.symbol "z",.expression []] do
      let f := select [v]
      for demand in [:5] do for k in [:5] do
        let run_ := fun s => Mettapedia.Machines.VisiblePrefixAdapter.answers
          (Mettapedia.Machines.VisiblePrefixAdapter.run f k (Mettapedia.Machines.VisiblePrefixAdapter.start demand s))
        same := same && (run_ route).isEqv (run_ slots) sameHit
    check_ (pass==same && pass==(plan==[1,0,2])) "dead-clause movement across a live attempt"
  IO.println "Attempt budgets distinguish disjoint live clauses but tolerate swaps of dead attempts."

def finite : IO Unit := do
  let names := [Atom.symbol "a",.symbol "b",.var "x",.var "y"]
  let vals := [Atom.symbol "a",.symbol "b",.expression []]
  let pats := names.flatMap (fun x => names.map (fun y => [x,y]))
  let inputs := vals.flatMap (fun x => vals.map (fun y => [x,y]))
  let mut n := 0
  for a in pats do for b in pats do
    let w := ValuePatternLanguage.overlap a b
    let both := fun v => (SpaceSemantics.matchValue.matchValues [] a v).isSome &&
      (SpaceSemantics.matchValue.matchValues [] b v).isSome
    check_ (w.isSome==inputs.any both && w.all both) "two-argument independent finite oracle"
    n := n+1
  IO.println s!"{n} ordered pattern-pair intersections against the original matcher."

end ClauseOrderCheck
def main (args : List String) : IO Unit := do
  let path::opts := args | throw <| IO.userError "expected petta-clause-order.json [--wire]"
  unless opts.isEmpty || opts==["--wire"] do throw <| IO.userError "unknown option"
  let d : ClauseOrderCheck.Suite ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= Lean.fromJson?)
  ClauseOrderCheck.check_ (d.format=="petta-clause-order-v1") "unrecognized fixture"
  for s in d.plans do ClauseOrderCheck.sample s (!opts.isEmpty)
  if opts.isEmpty then
    ClauseOrderCheck.changes
    ClauseOrderCheck.projectionControls
    ClauseOrderCheck.finite
    ClauseOrderCheck.exchangeControls
    ClauseOrderCheck.budgets
    IO.println s!"{d.plans.length} relative schedules; ground counterexamples, head edits, live permissions, and arities checked."

