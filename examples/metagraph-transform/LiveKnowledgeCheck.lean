import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeOriginalRuns
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeRenaming
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeCompletion
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeControls

namespace LiveKnowledgeCheck
open Lean
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph LiveKnowledge LiveKnowledge.Specimen
open ScopedOpening.Controls (S E D scope lam pair caller exportAt blank)
local instance baseEq : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance baseHeadEq (s : S.Srt) : DecidableEq (S.Op s) :=
  inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)

structure Given where
  eq : List String
  apart : List String
  fuel : Nat
  deriving FromJson
structure Test where
  q : String
  status : String
  probe : Bool
  probeFuel : Nat
  deriving FromJson
structure HistoryCase where
  name : String
  batches : List Given
  tests : List Test
  deriving FromJson
structure Edit where
  name : String
  batches : List Given
  index : Nat
  replacement : Option Given
  test : Test
  calls : Option Nat
  deriving FromJson
structure Trial where
  name : String
  batches : List Given
  timing : String
  mode : String
  matching : Given
  tells : Given
  status : String
  probeFuel : Nat
  right : Nat
  deriving FromJson
structure Action where
  event : Nat
  left : Nat
  right : Nat
  timing : String
  mode : String
  matching : Given
  tells : Given
  deriving FromJson
structure Schedule where
  name : String
  steps : List Action
  outcomes : List String
  queryX : String
  other : String
  queryOther : String
  deriving FromJson
structure Plan where
  name : String
  events : List Action
  source : List Nat
  swaps : List Nat
  target : Option (List Nat)
  sourceComplete : Bool
  stop : Option String
  prefixCount : Nat
  deriving FromJson
structure Suite where
  format : String
  histories : List HistoryCase
  edits : List Edit
  attempts : List Trial
  schedules : List Schedule
  plans : List Plan
  deriving FromJson

def parse : String → IO Atom
  | "xr" => pure .xr | "xb" => pure .xb | "yr" => pure .yr | "yb" => pure .yb
  | "xy" => pure .xy | "xz" => pure .xz | "zy" => pure .zy | "xx" => pure .xx
  | "rb" => pure .rb | "compound" => pure .compound
  | "outerApart" => pure .outerApart | "innerApart" => pure .innerApart
  | "binderLink" => pure .binderLink | "project" => pure .project
  | other => throw (IO.userError s!"bad query {other}")
def constraint (g : Given) : IO (Facts D) := do return clauses (← g.eq.mapM parse) (← g.apart.mapM parse)
def makeBatch (g : Given) : IO (History.Batch D) := do return Cut.batch (← constraint g) g.fuel
def word (w : List Given) : IO (List (History.Batch D)) := do return (← w.mapM makeBatch).reverse
def label : Status → String
  | .equal => "equal" | .different => "different" | .open => "open" | .notForced => "not-forced"
  | .unfinished => "unfinished" | .inconsistent => "inconsistent"
def stopped : Publication.Stop → String
  | .matchDenied => "match-denied" | .missingPart => "missing-part" | .guard => "guard" | .conflict => "conflict"
  | .unresolved => "unresolved" | .publication => "publication"
def require (b : Bool) (reason : String) : IO Unit := unless b do throw <| IO.userError reason

def testAt {w : List (History.Batch D)} (b : History.Book D w) (t : Test) (name : String) : IO Unit := do
  let q := (← parse t.q).query
  let k := History.facts w
  let got := inspect k (History.current b).result q t.probe t.probeFuel
  require (label got==t.status) s!"{name}: {t.q} expected {t.status}, got {label got}"
  let baseRef := ContextualFrameWorklist.run 24 D k.equal
  let fromScratch := inspect k baseRef q true 24
  if let some flags := got.mask then
    require (fromScratch.mask == some flags) s!"{name}: completed fresh solver disagrees"
  let rebuilt := inspect k (History.fresh w) q t.probe t.probeFuel
  require (got==rebuilt) s!"{name}: identical budgeted batch replay disagrees"

def runTrial (t : Trial) : IO Unit := do
  let w ← word t.batches
  let b := History.rebuild w
  let matched ← constraint t.matching
  let told ← constraint t.tells
  let cut ← match t.timing with
    | "before" => pure SetStore.AskTiming.beforeTells | "after" => pure .afterTells | _ => throw (IO.userError "bad timing")
  let mode ← match t.mode with
    | "equal" => pure Mode.equal | "different" => pure .different | _ => throw (IO.userError "bad mode")
  let cost : Cut.Budget := ⟨t.matching.fuel,t.tells.fuel,t.probeFuel⟩
  let attempt := Specimen.run b dataStore 1 t.right cut mode matched told cost
  let (state_,outcome) ← match attempt with
    | .error why => pure (dataStore,stopped why)
    | .ok issued => do
      require (issued.reads.map (·.1.1) == [(1,[]),(t.right,[])]) "wrong extraction reads"
      require (issued.entry.demandReads.map (·.1.1) == [(0,ScopedOpening.Controls.srcPath)]) "wrong original entry"
      let post := inspect (History.facts (Cut.appended issued.request cost w)) (History.current issued.book).result Atom.xr.query true 16
      require (post != .inconsistent && post != .unfinished) "published a conflicting or pending cut"
      pure (issued.roots,"allow")
  require (t.status==outcome) s!"{t.name}: expected {t.status}, got {outcome}"
  let expected := if t.status=="allow" then ScopedOpening.Controls.pack ScopedOpening.Controls.input ScopedOpening.Controls.input blank
    else ScopedOpening.Controls.initial
  require ((state_ 0).any (markerEq expected) && (state_ 1).any (markerEq (unknown 0)) &&
    (state_ 2).any (markerEq (ScopedOpening.Controls.marker .left)) && (state_ 3).isNone) "incorrect roots"
  if t.right==2 then
    let req : Cut.Request D := ⟨matched,told,cut,[(mode,Atom.xr.query)]⟩
    let ref_ := Cut.recompute (History.facts w) req 24 24 t.probeFuel
    let checked_ := (Cut.stage b req cost).1
    if ref_ != .unknown && checked_ != .unknown then
      require ((ref_==.allow)==(checked_==.allow)) "fresh permission differs"

abbrev Held := (w : List (History.Batch D)) × History.Book D w

def runSchedule (s : Schedule) : IO Unit := do
  let rec loop (store : Specimen.Roots) (h : Held) (a b : Term E scope ())
      (seen : List String) : List (Action × Nat) → IO Unit
    | [] => do
      require (seen.reverse==s.outcomes) s!"{s.name}: expected {s.outcomes}, got {seen.reverse}"
      testAt h.2 ⟨"xr",s.queryX,true,12⟩ s.name
      testAt h.2 ⟨s.other,s.queryOther,true,12⟩ s.name
    | (op,i)::rest => do
      let time := if op.timing=="before" then SetStore.AskTiming.beforeTells else .afterTells
      let m := if op.mode=="equal" then Mode.equal else .different
      let matched ← constraint op.matching
      let told ← constraint op.tells
      let cost : Cut.Budget := ⟨op.matching.fuel,op.tells.fuel,10⟩
      match Specimen.run h.2 store op.left op.right time m matched told cost op.event (i+100) with
      | .error why => loop store h a b (stopped why::seen) rest
      | .ok issue =>
        let a' := if op.event==0 then ScopedOpening.Controls.input else a
        let b' := if op.event==1 then ScopedOpening.Controls.result 6 else b
        require ((issue.roots 0).any (markerEq (ScopedOpening.Controls.pack ScopedOpening.Controls.input a' b')) &&
          (issue.roots 1).any (markerEq (unknown 0)) && (issue.roots 2).any (markerEq (ScopedOpening.Controls.marker .left)))
          s!"{s.name}: partial or stale data edit"
        loop issue.roots ⟨_,issue.book⟩ a' b' ("allow"::seen) rest
  loop dataStore ⟨[],History.Book.nil⟩ blank blank [] s.steps.zipIdx

def config (a : Action) (i : Nat) : IO (Firings.Event D Nat × Cut.Budget) := do
  let timing := if a.timing=="before" then SetStore.AskTiming.beforeTells else .afterTells
  let mode := if a.mode=="equal" then Mode.equal else .different
  let m ← constraint a.matching
  let t ← constraint a.tells
  return (⟨ScopedOpening.Activation.ticketRule ScopedOpening.Controls.program (a.event,i+100),readRequest a.left a.right timing mode m t⟩,
    ⟨a.matching.fuel,a.tells.fuel,10⟩)

def runPlan (p : Plan) : IO Unit := do
  let pool ← p.events.zipIdx.mapM fun (a,i) => config a i
  let deflt ← IO.ofExcept (pool.head?.elim (.error "empty event pool") Except.ok)
  require (p.source.all (· < pool.length)) "event not in catalogue"
  let ops := fun i => (pool[i]?.getD deflt).1
  let cost := fun i => (pool[i]?.getD deflt).2
  let entry : Firings.Cursor D ScopedOpening.Controls.outer Nat := ⟨[],History.Book.nil,dataStore,[]⟩
  let tested := PrefixExchange.certificate (Firings.oracle ops cost entry) p.source p.swaps
  require (tested==p.target) s!"{p.name}: wrong certificate {tested}"
  let (l,ls) := Firings.play ops cost entry p.source
  match ls with
  | .stopped i why rest =>
    require (!p.sourceComplete && p.stop == some (stopped why) && l.history.length==p.prefixCount &&
      p.source.drop p.prefixCount == i::rest && l.history.reverse.map Prod.fst == p.source.take p.prefixCount) s!"{p.name}: wrong original stop or prefix"
  | .complete =>
    require (p.sourceComplete && p.stop.isNone && l.history.length==p.prefixCount) s!"{p.name}: unexpectedly finished"
    if let some target := tested then
      let (r,rs) := Firings.play ops cost entry target
      let .complete := rs | throw <| IO.userError s!"{p.name}: target did not complete"
      for i in [0,1,2] do
        let some t := l.roots i | throw <| IO.userError "missing original occurrence"
        require ((r.roots i).any (markerEq t)) "wrong target root"
      for q in [Atom.xr,Atom.xb,Atom.yb,Atom.xy] do
        let x := inspect (History.facts l.batches) (History.current l.saved).result q.query true 18
        let y := inspect (History.facts r.batches) (History.current r.saved).result q.query true 18
        require (x.mask.isSome && x.mask==y.mask) "different terminal knowledge"

def crossChecks : IO Unit := do
  let one := equation (Γ:=[]) (exportAt 10) (exportAt 20)
  let denied := equation (Γ:=[]) (exportAt 10) (ScopedOpening.Controls.marker .left)
  let query := equation (Γ:=[]) (exportAt 20) (ScopedOpening.Controls.marker .left)
  let base : Facts D := ⟨[one],[denied]⟩
  let perm := Equiv.swap 10 30
  let moved := renameFacts perm base
  let probe := renameQuery perm query
  let classify (k : Facts D) (q : Query D) :=
    inspect k (ContextualFrameWorklist.run 16 D k.equal) q true 16
  require (classify base query == .different && classify moved probe == .different &&
    classify {moved with apart:=base.apart} probe == .open) "an old disequality no longer watches the correct export"
  let empty := clauses [] []
  let before : Cut.Request D := ⟨empty,clauses [.xr,.xb] [],.beforeTells,[(.different,Atom.xr.query),(.equal,Atom.rb.query)]⟩
  let root : History.Book D [] := .nil
  let short : Cut.Budget := ⟨10,10,0⟩
  require ((Cut.stage root before short).1==.refuse &&
    (Cut.stage root {before with timing:=.afterTells} short).1==.conflict) "unsettled first guard hid a subsequent refusal"
  let emptyGuard := {before with guards:=[(.different,Atom.xr.query)]}
  require ((Cut.stage root emptyGuard short).1==.unknown) "before-tell decline speculated through the tells"

def check (d : Suite) : IO Unit := do
  require (d.format=="live-scoped-knowledge-v1") "wrong format"
  for c in d.histories do
    let w ← word c.batches
    let b := History.rebuild w
    for t in c.tests do testAt b t c.name
  for c in d.edits do
    let w ← word c.batches
    let b := History.rebuild w
    let rep ← c.replacement.mapM makeBatch
    match History.repair rep b c.index,c.calls with
    | none,none => testAt b c.test c.name
    | some out,some n =>
      require (out.calls==n) s!"{c.name}: wrong suffix work"
      testAt out.checkpoint c.test c.name
    | _,_ => throw (IO.userError s!"{c.name}: wrong edit outcome")
  for t in d.attempts do runTrial t
  for s in d.schedules do runSchedule s
  for p in d.plans do runPlan p
  crossChecks
  IO.println s!"{d.histories.length} solver histories, {d.edits.length} edit histories, {d.attempts.length} original addressed attempts, {d.schedules.length} interleaved schedules, {d.plans.length} prefix certificates"

end LiveKnowledgeCheck
def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected live-scoped-knowledge.json"
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  LiveKnowledgeCheck.check (← IO.ofExcept (Lean.fromJson? json))
