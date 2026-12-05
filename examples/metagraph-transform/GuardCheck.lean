import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedCollectionPublication
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardRepair
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardAdmissions

/-! Compare program-wide diagnoses, concrete starts, and labelled selections
separately. A missing certificate is not a counterexample. -/
namespace GuardVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open StableCountGuards (Guard)

def expression : SExpr → Except String (Guard String)
  | .atom "yes" => pure .yes
  | .list [.atom "none",.atom a] => pure (.exactly a 0)
  | .list [.atom "not",x] => return .not (← expression x)
  | .list [.atom "and",x,y] => return .both (← expression x) (← expression y)
  | .list [.atom "or",x,y] => return .either (← expression x) (← expression y)
  | .list [.atom op,.atom a,.atom n] => do
    let some val := n.toNat? | throw "expected a natural count"
    match op with
    | "eq" => pure (.exactly a val)
    | "ge" => pure (.atLeast a val)
    | _ => throw "unknown count test"
  | _ => throw "unsupported guard expression"
termination_by s => sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals omega

structure LawData where
  take : List String
  read : List String
  floor : List String
  make : List String
  guard : String
  deriving FromJson

def parse (r : LawData) : Except String (StableCountRuns.Law String) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta r.guard).mapError (·.render)
  return ⟨⟨r.take,r.read,r.floor,r.make⟩,← expression stx⟩

structure Rank where
  atom : String
  value : Nat
  deriving FromJson
structure Fork where
  source : List String
  left : List String
  right : List String
  deriving FromJson
structure Case where
  name : String
  rules : List LawData
  ranks : List Rank
  input : List String
  reference : Bool := true
  modeCount : Option Nat := none
  admissionCount : Option Nat := none
  globalVerdict : String
  fork : Option Fork
  localVerdict : String
  next : List (List String)
  finals : List (List String)
  deriving FromJson
structure Pick where
  takes : List Nat
  reads : List Nat
  survivors : List Nat
  deriving FromJson
structure Selection where
  name : String
  rule : LawData
  atoms : List String
  weights : List Nat
  picks : List Pick
  total : Nat
  deriving FromJson
structure Edit where
  name : String
  rules : List LawData
  input : List String
  removed : List String
  added : List String
  output : Option (List String)
  sameKey : Option Bool
  sameAdmissions : Option Bool
  sameAnswers : Option Bool
  affected : Option (List Nat)
  deriving FromJson
structure Suite where
  version : Nat
  programs : List Case
  selections : List Selection
  edits : List Edit
  deriving FromJson
abbrev Bag := Multiset String
def program (c : Case) : Except String Bool := do
  let rs ← c.rules.mapM parse
  let ranks := c.ranks.map (fun r => (r.atom,r.value))
  if !(ranks.map Prod.fst).Nodup then throw "repeated rank key"
  let w := fun a => (ranks.lookup a).getD 1
  let xs : Bag := c.input
  let modesOK := c.modeCount.all (fun n => (CountGuardBoundaries.modes rs).length == n)
  let denseOK := !c.reference || (c.globalVerdict ==
    (if !StableCountGuards.balanced rs then "changing-guard" else
      let ps := (CountGuardModes.modes rs).map (fun m => StableCountGuards.residual rs m.count)
      if !ps.all (GroundBagConfluence.decreasesBy w) then "unranked"
      else if ps.all (GroundBagConfluence.checkBy w) then "confluent" else "conflict"))
  let admissionsOK := c.admissionCount.all (fun n => (CountGuardAdmissions.modes rs).length == n)
  let global_ := GuardedOverlapCheck.diagnose w rs
  let globalOK := match global_,c.fork with
    | .conflict f,some k => c.globalVerdict == "conflict" && decide (f.entry = (k.source : Bag)) &&
        decide ([f.left,f.right].Perm [(k.left : Bag),(k.right : Bag)])
    | .confluent,none => c.globalVerdict == "confluent"
    | .unranked,none => c.globalVerdict == "unranked"
    | .changingGuard,none => c.globalVerdict == "changing-guard"
    | _,_ => false
  let desired := c.finals.map (fun v => (v : Bag))
  if !desired.Nodup then throw "expected terminal bags must be distinct"
  let nextOK := decide ((DynamicCountRuns.next rs xs).Perm (c.next.map (fun v => (v : Bag))))
  let local_ := DynamicCountRuns.diagnose w rs xs
  let observed := match local_ with
    | .unranked => c.localVerdict == "unranked" && desired.isEmpty
    | .unique t => c.localVerdict == "unique" && decide (desired = [t])
    | .disagree a b => c.localVerdict == "disagree" && decide (a ≠ b ∧ a ∈ desired ∧ b ∈ desired) &&
        decide ((DynamicCountRuns.finals w rs xs).toFinset = desired.toFinset)
  return modesOK && admissionsOK && denseOK && globalOK && nextOK && observed

def selection (v : Selection) : Except String Bool := do
  let r ← parse v.rule
  if v.atoms.length != v.weights.length then throw "one weight required per occurrence"
  let ids := List.range v.atoms.length
  let lab := fun i => v.atoms[i]?.getD ""
  let weight := fun i => v.weights[i]?.getD 0
  let ps := GuardedBagSearch.walk lab ids r
  let words := ps.map (fun p => p.takes++p.reads)
  let want := v.picks.map (fun p => GuardedBagSearch.Pick.mk p.takes p.reads p.survivors)
  let fromPorts := if r.guard.eval v.atoms.count && decide ((r.body.atLeast : Bag) ≤ v.atoms) then
    WeightedMembers.contribution lab weight ids r.body.take r.body.read else 0
  return decide (ps.Perm want) && (words.map (WeightedMembers.wordWeight weight)).sum == v.total && fromPorts == v.total

def edit (v : Edit) : Except String Bool := do
  let rs ← v.rules.mapM parse
  let s : Bag := v.input
  let out := CountGuardUpdates.edit s v.removed v.added
  match out,v.output,v.sameKey,v.sameAdmissions,v.sameAnswers with
  | none,none,none,none,none => return v.affected.isNone
  | some t,some want,some key,some admissions,some answers =>
    let touched := (rs.zipIdx.filter (fun (r,_) => CountGuardRepair.affected rs r v.removed v.added)).map Prod.snd
    let repaired := CountGuardRepair.patchMask rs t.count v.removed v.added rs (CountGuardAdmissions.mask rs s.count)
    let repairOK := repaired == some (CountGuardAdmissions.mask rs t.count) && v.affected == some touched
    let observed := decide ((DynamicCountRuns.next rs s).Perm (DynamicCountRuns.next rs t))
    return repairOK && decide (t = (want : Bag)) && CountGuardUpdates.reusable rs s v.removed v.added == key &&
      (CountGuardUpdates.key rs s == CountGuardUpdates.key rs t) == key &&
      (CountGuardAdmissions.mask rs s.count == CountGuardAdmissions.mask rs t.count) == admissions && observed == answers
  | _,_,_,_,_ => return false

end GuardVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one guarded bag suite")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := GuardVectors.Suite) json)
  if s.version != 1 || s.programs.isEmpty || s.selections.isEmpty || s.edits.isEmpty then throw (IO.userError "unsupported or empty guard suite")
  for c in s.programs do unless ← IO.ofExcept (GuardVectors.program c) do throw (IO.userError s!"guarded program: {c.name}")
  for v in s.selections do unless ← IO.ofExcept (GuardVectors.selection v) do throw (IO.userError s!"guarded selections: {v.name}")
  for v in s.edits do unless ← IO.ofExcept (GuardVectors.edit v) do throw (IO.userError s!"guarded edit: {v.name}")
  IO.println s!"{s.programs.length+s.selections.length+s.edits.length} guarded bag conformance vectors passed"
