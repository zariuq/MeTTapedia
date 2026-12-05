import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixReuse
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixWork
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCardinality

/-! Compare a destructive-list reference with a prepared prefix provider.
The strings in these data files describe constants, unknowns (?x), and
unary constructors (f:t); they are not additions to the language. -/
namespace PrefixVectors
open Lean Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RoundPrefixView RoundPrefixReplay RoundPrefixUnification

abbrev Sig : LPSignature.{0,0,0,0} where
  constants := String
  vars := String
  functionSymbols := String
  functionArity := fun _ => 1
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
abbrev T := Term Sig

def termParts : List String → Except String T
  | [] => throw "empty term"
  | [s] => if s.startsWith "?" then
      if s.length ≤ 1 then throw "empty variable" else pure (.var ((s.drop 1).toString))
    else if s.isEmpty then throw "empty constant" else pure (.const s)
  | f::x::xs => do
    if f.isEmpty || f.startsWith "?" then throw "expected a constructor"
    let arg ← termParts (x::xs)
    return .app f (fun _ => arg)
def term (s : String) := termParts (s.splitOn ":")

structure Test where
  kind : String
  atom : String
  n : Nat := 0
  deriving FromJson
structure InputStep where
  take : List Nat
  read : List Nat
  make : List String
  tell : List (String × String)
  guards : List Test
  deriving FromJson
structure Expect where
  left : List Nat
  made : List String
  deriving FromJson
structure Sample where
  atom : String
  certain : List (String × Nat)
  possible : List (String × Nat)
  calls : Option (Nat × Nat)
  deriving FromJson
structure Case where
  name : String
  seeds : List String
  steps : List InputStep
  fuel : Nat
  stop : String
  attempts : Nat
  staged : Expect
  published : Expect
  probes : List Sample
  deriving FromJson
structure Law where
  name : String
  take : List String
  make : List String
  guards : List Test
  deriving FromJson
structure HostResult where
  step : String
  outcomes : List (List String)
  states : Nat
  work : Nat
  deriving FromJson
structure Host where
  name : String
  seeds : List String
  rules : List Law
  entryTogether : Bool
  scheduled : List (List Nat × String)
  expected : List HostResult
  deriving FromJson
structure Reuse where
  name : String
  seeds : List String
  gone : List Nat
  made : List String
  pattern : String
  mode : String
  before : List (String × String)
  after : List (String × String)
  lost : Nat
  gained : Nat
  sameCount : Bool
  sameWitnesses : Bool
  deriving FromJson
structure Suite where
  version : Nat
  replays : List Case
  hosts : List Host
  retention : List Reuse
  deriving FromJson

inductive Guard where | exists_ (p : T) | absent (p : T) | count (p : T) (n : Nat)
structure Event where
  pick : Firing Nat T
  tell : List (T × T)
  guards : List Guard
def guard (g : Test) : Except String Guard := do
  let p ← term g.atom
  match g.kind with
  | "any" => return .exists_ p
  | "absent" => return .absent p
  | "count" => return .count p g.n
  | _ => throw s!"unknown guard {g.kind}"
def parseStep (e : InputStep) : Except String Event := do
  return ⟨⟨e.take,e.read,← e.make.mapM term⟩,← e.tell.mapM (fun (l,r) => return (← term l,← term r)),← e.guards.mapM guard⟩

def semantics : Semantics Nat T (Which × T) (Subst Sig) Event where
  solve θ e := (unifyTotalStructural (e.tell.map fun (l,r) => (θ.applyTerm l,θ.applyTerm r))).map (fun (η : Subst Sig) => Subst.comp η θ)
  selected := (·.pick)
  closeMade := Subst.applyTerm
  test := matchesNow
  admits _ e counts := e.guards.all fun
    | .exists_ q => counts (.certain,q) > 0
    | .absent q => counts (.possible,q) == 0
    | .count q k => counts (.certain,q) == k && counts (.possible,q) == k

-- Collisions are intentional: all constructors share one bucket.
def headKey : Head Sig → Fin 3
  | .inr _ => 2
  | .inl s => if s == "tag" then 1 else 0
def stop : Stop → String
  | .complete => "complete" | .guard => "guard" | .budget => "budget"
  | .staleSelection => "stale" | .noSolution => "unsolved"
def baseOf (seeds : List String) : Except String (Entries Nat T) := do
  return (← seeds.mapM term).zipIdx.map Prod.swap
def expect (s : Live Nat T) (e : Expect) : Except String Bool := do
  return (s.original.map Prod.fst == e.left) && decide (s.born = (← e.made.mapM term))
def tag : Nat ⊕ Nat → String × Nat
  | .inl i => ("entry",i) | .inr i => ("make",i)

def checkCase (v : Case) : Except String Bool := do
  let base ← baseOf v.seeds
  let acts ← v.steps.mapM parseStep
  let res := staged semantics (provider headKey) base v.fuel (Subst.id Sig) empty acts
  let s := materialize base res.state
  let reference := full semantics v.fuel (Subst.id Sig) ⟨base,[]⟩ acts
  unless (stop res.stop == v.stop && reference.stop == res.stop && res.attempted == v.attempts &&
    reference.attempted == res.attempted && decide (reference.state = s)) do return false
  unless ← expect s v.staged do return false
  unless ← expect (publish ⟨base,[]⟩ (res.lift (materialize base))) v.published do return false
  for probe_ in v.probes do
    let pat ← term probe_.atom
    for (mode,want) in [(Which.certain,probe_.certain),(Which.possible,probe_.possible)] do
      let indexedHits := (ask headKey base res.state res.solver (mode,pat)).map (fun hit => tag hit.1)
      let scanned := (scan (matchesNow reference.solver (mode,pat)) reference.state).map (fun hit => tag hit.1)
      unless indexedHits.Perm want && scanned.Perm want do return false
    if let some wanted := probe_.calls then
      let all := RoundPrefixWork.fullCalls base res.state
      let indexed_ := match (provider headKey).request res.solver (.certain,pat) with
        | none => all | some k => RoundPrefixWork.indexedCalls (prepare (provider headKey).key base) k res.state
      unless (all,indexed_) == wanted do return false
  return true

def checkHost (v : Host) : Except String Bool := do
  let base ← baseOf v.seeds
  unless v.seeds.Nodup do throw "host prefix example must identify selected original occurrences unambiguously"
  let acts ← v.rules.mapM fun r => do
    let ids ← r.take.mapM fun t => do
      let some i := v.seeds.idxOf? t | throw "take not an entry occurrence"
      return i
    parseStep ⟨ids,[],r.make,[],r.guards⟩
  let initial : Live Nat T := ⟨base,[]⟩
  let independentTakes := (acts.flatMap (·.pick.takes)).Nodup
  let together := decide independentTakes && acts.all (fun e =>
    selectable e.pick (fullPresent initial) && semantics.admits (Subst.id Sig) e (observation semantics (Subst.id Sig) initial))
  unless together == v.entryTogether do return false
  for (order,result) in v.scheduled do
    unless order.Perm (List.range acts.length) do throw "not a permutation of this batch"
    let es ← order.mapM fun i => do
      let some event := acts[i]? | throw "bad rule index"
      return event
    let actual := staged semantics (provider headKey) base es.length (Subst.id Sig) empty es
    unless stop actual.stop == result do return false
  return true
def solution (eqs : List (String × String)) : Except String (Subst Sig) := do
  let terms : List (T × T) ← eqs.mapM fun (a,b) => return (← term a,← term b)
  let some θ := unifyTotalStructural (σ := Sig) terms | throw "inconsistent fixture solution"
  return θ

def checkReuse (v : Reuse) : Except String Bool := do
  let base ← baseOf v.seeds
  unless v.gone.Nodup && v.gone.all (· < base.length) do throw "invalid removal ID"
  let d : Delta Nat T := ⟨v.gone.toFinset,← v.made.mapM term⟩
  let mode ← match v.mode with
    | "possible" => pure Which.possible | "certain" => pure Which.certain | _ => throw "unknown match mode"
  let q := (mode,← term v.pattern)
  let before := matchesNow (← solution v.before) q
  let after := matchesNow (← solution v.after) q
  let b := materialize base empty
  let t := materialize base d
  return RoundPrefixReuse.lost before after base d == v.lost && RoundPrefixReuse.gained before after base d == v.gained &&
    ((scan before b).length == (scan after t).length) == v.sameCount &&
    RoundPrefixReuse.retain before after base d == v.sameWitnesses &&
    (RoundPrefixReuse.witnessed before b == RoundPrefixReuse.witnessed after t) == v.sameWitnesses
end PrefixVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one round-prefix JSON file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := PrefixVectors.Suite) json)
  if s.version != 1 || s.replays.isEmpty || s.hosts.isEmpty || s.retention.isEmpty then throw (IO.userError "unsupported or empty suite")
  for v in s.replays do unless ← IO.ofExcept (PrefixVectors.checkCase v) do throw (IO.userError s!"prefix replay: {v.name}")
  for v in s.hosts do unless ← IO.ofExcept (PrefixVectors.checkHost v) do throw (IO.userError s!"round host: {v.name}")
  for v in s.retention do unless ← IO.ofExcept (PrefixVectors.checkReuse v) do throw (IO.userError s!"prefix retention: {v.name}")
  IO.println s!"{s.replays.length} replays, {s.hosts.length} host schedules, {s.retention.length} retention vectors passed"
