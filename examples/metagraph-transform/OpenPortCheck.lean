import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenBagControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentBranchReadback
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortChoiceControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FinitePortWaiting
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPortWaiting
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointPartWaiting
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PortPossibility
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.IncrementalPartAdmission
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Logic.LP.VariantMatching
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FiringPartProfile

/-! Compare addressed admission with original first-order rule admission and
terminal atoms. A single renaming covers the entire bag, including distinct
occurrences of the same live unknown. Names of rule locals are separate from
initial space unknowns. These fixtures have one consumable gate. -/
namespace OpenPortVectors
open Lean Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph PrincipalPart JointPartRequests
open Algorithms.MeTTa.Simple.Parser (SExpr)
abbrev Sig : LPSignature where
  vars := String
  constants := String
  functionSymbols := String × Nat
  functionArity := Prod.snd
  relationSymbols := Empty
  relationArity := Empty.elim
abbrev T := Term Sig
def termSupply : FinitePortWaiting.Supply Sig where
  head i := some ("port",i+1)
  enough i f h := by cases h; exact Nat.lt_succ_self _
  absent _ h := by contradiction
def node (h : String) (children : List T) : T := .app (h,children.length) fun i => children[i]
def parseN (scope : String) : Nat → SExpr → Except String T
  | 0,_ => throw "invalid term size"
  | _+1,.atom a => if a.startsWith "$" then
      if a.length == 1 then throw "empty variable" else pure (.var (scope ++ a))
    else pure (.const a)
  | n+1,.list (.atom f :: kids) => do
    if f.startsWith "$" then throw "variable head is outside this fixture signature"
    return node f (← kids.mapM (parseN scope n))
  | _,_ => throw "expected a constructor"
def parse (scope s : String) : Except String T := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  parseN scope (s.length+1) stx

structure PortData where
  o : Nat
  path : List Nat
  formal : String
  want : String
  deriving FromJson
def port (p : PortData) : Except String (FiringPartRequests.Port Sig Nat) := do
  if !p.formal.startsWith "$" || p.formal.length < 2 then throw "expected an explicit rule local"
  return ⟨⟨p.o,p.path,← parse "r" p.want⟩,"r" ++ p.formal⟩
structure Expected where
  fires : Bool
  atoms : List String
  deriving FromJson
structure Law where
  name : String
  seeds : List String
  reads : List (Nat × String)
  binds : List PortData
  asks : List PortData
  profile : Bool := true
  before : Expected
  after : Expected
  deriving FromJson

def sameFault : Fault Sig Nat → Fault Sig Nat → Bool
  | .missing a,.missing b => a == b
  | .invalid a p,.invalid b q => a == b && p == q
  | .blocked a x i p,.blocked b y j q => a == b && x == y && i == j && p == q
  | _,_ => false

def sameOutcome : JointPartAdmission.Outcome Sig Nat → JointPartAdmission.Outcome Sig Nat → Bool
  | .commit a,.commit b => decide (a = b)
  | .inaccessible a,.inaccessible b => sameFault a b
  | .inconsistent,.inconsistent | .conflict,.conflict | .notEntailed,.notEntailed => true
  | _,_ => false

def bagAgrees (ts us : List T) := us.permutations.any fun perm => (VariantMatching.solve ts perm).isSome

def law (c : Law) : Except String Unit := do
  if c.seeds[0]? != some "(gate)" then throw "gate must be seed zero"
  let atoms ← c.seeds.mapM (parse "s")
  let patterns ← c.reads.mapM fun pr => parse "r" pr.2
  if !(c.reads.all fun x => x.1 < atoms.length) then throw "read occurrence not live"
  let ts ← c.binds.mapM port
  let qs ← c.asks.mapM port
  let done_ := node "done" []
  let rule : Rule (OneFrame.Terms T) := ⟨PUnit.unit,⟨[node "gate" []],patterns,
    ts.map FiringPartRequests.Port.tell,qs.map FiringPartRequests.Port.check,[done_]⟩,[]⟩
  let s : FiringPartRequests.S Sig Nat := ⟨PUnit.unit,[],(List.range atoms.length).toFinset,
    fun i => atoms[i]?.getD (.const "unused")⟩
  let f : FiringPartRequests.F Sig Nat ({rule} : Program (OneFrame.Terms T)) :=
    ⟨rule,Set.mem_singleton _,PUnit.unit,Subst.id Sig,⟨[0],c.reads.map Prod.fst,[atoms.length]⟩,[]⟩
  let X := OneFrame.frames (FiniteOpeningObservation.FO Sig)
  let prof := FiringPartProfile.accepts s f ts qs
  if prof != c.profile then throw "wrong capture profile"
  for (timing,e) in [(SetStore.AskTiming.beforeTells,c.before),(.afterTells,c.after)] do
    let askK := f.askInformation X s
    let full := f.information X s
    let originals := FreshExchangeAdmission.shapes s f && RootCommit.validate s.present f.selection &&
      (unifyTotalStructural full).isSome && (unifyTotalStructural (match timing with
        | .afterTells => full | .beforeTells => askK)).any (fun θ => FirstOrderLicence.firingChecks θ s f)
    if originals != e.fires then throw "original firing disagrees"
    let out := JointPartAdmission.run timing (FiringPartRequests.data s) askK
      (ts.map FiringPartRequests.Port.toRequest) (qs.map FiringPartRequests.Port.toRequest)
    if let some θ := unifyTotalStructural askK then
      unless sameOutcome out (IncrementalPartAdmission.warm timing (FiringPartRequests.data s) askK θ
        (ts.map FiringPartRequests.Port.toRequest) (qs.map FiringPartRequests.Port.toRequest)) do
        throw "residual and full solves disagree"
    if prof then
      let accepted := match out with | .commit _ => true | _ => false
      if accepted != originals then throw "addressed firing disagrees"
      let observed := FiringPortWaiting.observe termSupply timing s f (qs.map FiringPartRequests.Port.toRequest)
      let licensed := FreshExchangeAdmission.shapes s f && RootCommit.validate s.present f.selection &&
        (unifyTotalStructural full).isSome && observed == .entailed
      if licensed != originals then throw "joint waiting changed selected admission"
    let target := if originals then f.result X s else s
    let some θ := unifyTotalStructural target.knowledge | throw "bad original successor"
    let ids := (List.range (atoms.length+1)).filter fun i => decide (i ∈ target.present)
    let observed := ids.map (fun i => θ.applyTerm (target.label i))
    let expected ← e.atoms.mapM (parse "e")
    unless bagAgrees observed expected do throw "wrong terminal atoms or unknown sharing"
    if prof then
      if let .commit k := out then
        let some δ := unifyTotalStructural k | throw "inconsistent published constraints"
        unless bagAgrees (ids.map (fun i => δ.applyTerm (target.label i))) expected do
          throw "wrong addressed readback"

structure AskData where
  o : Nat
  path : List Nat
  want : String
  deriving FromJson
structure Probe where
  name : String
  seeds : List String
  known : List (String × String)
  binds : List AskData
  asks : List AskData
  before : String
  after : String
  deriving FromJson
def direct (c : Probe) : Except String Unit := do
  let atoms ← c.seeds.mapM (parse "s")
  let w := fun i : Nat => atoms[i]?
  let k ← c.known.mapM (fun (l,r) => return (← parse "s" l,← parse "s" r))
  let req := fun (x : AskData) => do pure (⟨x.o,x.path,← parse "s" x.want⟩ : Request Sig Nat)
  let ts ← c.binds.mapM req
  let qs ← c.asks.mapM req
  for (time,want) in [(SetStore.AskTiming.beforeTells,c.before),(.afterTells,c.after)] do
    let full := JointPartAdmission.run time w k ts qs
    if let some θ := unifyTotalStructural k then
      unless sameOutcome full (IncrementalPartAdmission.warm time w k θ ts qs) do
        throw "residual and full batch outcomes differ"
    let got := match full with
      | .inconsistent => "inconsistent" | .conflict => "conflict" | .notEntailed => "not-entailed"
      | .inaccessible (.invalid ..) => "invalid" | .inaccessible (.blocked ..) => "blocked"
      | .inaccessible (.missing ..) => "missing" | .commit _ => "commit"
    if got != want then throw s!"expected {want}, got {got}"

structure Waiting where
  name : String
  seeds : List String
  known : List (String × String)
  asks : List AskData
  verdict : String
  deriving FromJson
def waiting (c : Waiting) : Except String Unit := do
  let atoms ← c.seeds.mapM (parse "s")
  let k ← c.known.mapM (fun (l,r) => return (← parse "s" l,← parse "s" r))
  let qs ← c.asks.mapM (fun x => do pure (⟨x.o,x.path,← parse "s" x.want⟩ : Request Sig Nat))
  let got := match JointPartWaiting.observe (fun i : Nat => atoms[i]?) k qs with
    | .entailed => "entailed" | .undecided => "undecided" | .apart => "apart" | .inconsistent => "inconsistent"
    | .inaccessible (.invalid ..) => "invalid" | .inaccessible (.missing ..) => "missing"
    | .inaccessible (.blocked ..) => "blocked"
  if c.verdict != got then throw s!"expected {c.verdict}, got {got}"

structure Shape where
  name : String
  arity : Nat
  path : List Nat
  listed : Bool
  catalogueHit : Bool
  possible : Bool
  deriving FromJson

def fixed (arity : Nat) : LPSignature := ⟨Unit,Unit,Empty,Empty.elim,Unit,fun _ => arity⟩
def shape (s : Shape) : Bool :=
  let v := follow (σ := fixed s.arity) (.var ()) s.path
  let partialSearch := PortPossibility.mayReach (σ := fixed s.arity) (if s.listed then [()] else []) v
  let completeSearch := PortPossibility.mayReach (σ := fixed s.arity) [()] v
  partialSearch == s.catalogueHit && completeSearch == s.possible

structure JointCase where
  name : String
  seeds : List String
  known : List (String × String)
  heads : List (String × Nat)
  asks : List AskData
  raw : Bool
  verdict : String
  exactAnswer : String
  fanout : Option Nat
  probes : Option Nat
  deriving FromJson

def jointCase (c : JointCase) : Except String Unit := do
  let atoms ← c.seeds.mapM (parse "s")
  let w := fun i : Nat => atoms[i]?
  let k ← c.known.mapM (fun (l,r) => return (← parse "s" l,← parse "s" r))
  let qs ← c.asks.mapM fun q => do return (⟨q.o,q.path,← parse "s" q.want⟩ : Request Sig Nat)
  let menu := fun (_ : SharedPortSkeleton.Addr Nat) => c.heads
  let dense := JointPortPossibility.check menu w k qs
  let staged := PortChoiceSearch.inspect menu w k qs
  if dense != c.raw || staged.found != dense then
    throw s!"listed existence: expected {c.raw}, reference {dense}, staged {staged.found}"
  let fan := (PortEquationPlans.branches (σ := Sig) menu (SharedPortSkeleton.edges qs)).length
  if !c.fanout.all (· == fan) || !c.probes.all (· == staged.probes) then
    throw s!"reference vectors {fan}, attempted constructor equations {staged.probes}"
  let got := match PrincipalPortWaiting.observe c.heads w k qs with
    | .inconsistent => "inconsistent" | .entailed => "entailed"
    | .possibleOnly => "possible-only" | .unwitnessed => "unwitnessed"
  if got != c.verdict then throw s!"expected {c.verdict}, got {got}"
  let actual := match FinitePortWaiting.askAll termSupply w k qs with
    | .inconsistent => "inconsistent" | .entailed => "entailed"
    | .undecided => "undecided" | .apart => "apart"
  if actual != c.exactAnswer then throw s!"expected unrestricted {c.exactAnswer}, got {actual}"

structure JointSuite where
  version : Nat
  cases : List JointCase
  deriving FromJson

structure BagCase where
  name : String
  fixed : List String
  left : List String
  right : List String
  leftFrame : List String
  rightFrame : List String
  sameRoots : Bool
  same : Bool
  labellings : Option Nat
  deriving FromJson
structure GoldBag where
  roots : List String
  caller : List String
  deriving FromJson
structure BranchCase where
  name : String
  fixed : List String
  source : GoldBag
  entry : List (String × String)
  left : List (String × String)
  right : List (String × String)
  initial : GoldBag
  resultL : Option GoldBag
  resultR : Option GoldBag
  deriving FromJson
structure BagSuite where
  version : Nat
  comparisons : List BagCase
  branches : List BranchCase
  deriving FromJson
def bagState (s : GoldBag) : Except String (ResidentBranchReadback.State Sig) := do
  return ⟨← s.roots.mapM (parse ""),← s.caller.mapM (parse "")⟩

def compareBag (c : BagCase) : Except String Unit := do
  let l ← bagState ⟨c.left,c.leftFrame⟩
  let r ← bagState ⟨c.right,c.rightFrame⟩
  let F := c.fixed.toFinset
  let witness := OpenBagAlignment.solve F l.roots r.roots
  let ref_ := OpenBagVariants.reference F l.roots r.roots
  let grade : OpenBagKey.Profile Sig → Nat := fun bag => bag.card
  let keyL := OpenBagKey.keys grade F l.roots
  let keyR := OpenBagKey.keys grade F r.roots
  unless c.sameRoots == witness.isSome && c.sameRoots == ref_.isSome && c.sameRoots == decide (keyL = keyR) do
    throw "ordered-permutation reference, relative matcher or canonical key disagrees"
  let framed := ResidentBranchReadback.solve F l r
  let baseline := l.caller.length == r.caller.length && r.roots.permutations.any
    (fun p => (ProtectedTermVariants.align F (l.caller++l.roots) (r.caller++p)).isSome)
  unless framed.isSome == baseline && framed.isSome == c.same do throw "caller/result correlation disagrees"
  if let some max_ := c.labellings then
    let ns := OpenBagVariants.names F l.roots
    let n := (OpenBagKey.orders (OpenBagKey.rate grade F l.roots) ns.length ns).length
    if n != max_ then throw s!"expected {max_} labellings, got {n}"

def checkBranch (c : BranchCase) : Except String Unit := do
  let input ← bagState c.source
  let equations : List (String × String) → Except String (PrincipalPart.Knowledge Sig) := fun xs =>
    xs.mapM fun (a,b) => do return (← parse "" a,← parse "" b)
  let k ← equations c.entry
  let some θ := unifyTotalStructural (σ := Sig) k | throw "inconsistent entry"
  let F := c.fixed.toFinset
  let old ← bagState c.initial
  unless (ResidentBranchReadback.solve F (ResidentBranchReadback.materialize θ input) old).isSome do
    throw "wrong initial readback"
  for (es,expected) in [(c.left,c.resultL),(c.right,c.resultR)] do
    let ek ← equations es
    let warm := ResidentBranchReadback.branch input θ ek
    let full := (unifyTotalStructural (k++ek)).map (fun m => ResidentBranchReadback.materialize m input)
    match warm,full,expected with
    | none,none,none => pure ()
    | some a,some b,some want =>
      let out ← bagState want
      unless (ResidentBranchReadback.solve F a out).isSome && (ResidentBranchReadback.solve F b out).isSome do
        throw "wrong branch result or caller frame"
    | _,_,_ => throw "wrong refusal, or full and branchwise solving disagree"

structure Suite where
  version : Nat
  laws : List Law
  probes : List Probe
  shapes : List Shape
  waits : List Waiting
  deriving FromJson
end OpenPortVectors

def main (args : List String) : IO Unit := do
  if let ["--bags",file] := args then
    let s ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? (α := OpenPortVectors.BagSuite))
    if s.version != 1 || s.comparisons.isEmpty || s.branches.isEmpty then throw (IO.userError "empty or unsupported bag suite")
    for c in s.comparisons do IO.ofExcept ((OpenPortVectors.compareBag c).mapError fun e => s!"{c.name}: {e}")
    for b in s.branches do IO.ofExcept ((OpenPortVectors.checkBranch b).mapError fun e => s!"{b.name}: {e}")
    IO.println s!"{s.comparisons.length} open-bag comparisons and {s.branches.length} branch pairs matched"
    return
  if let ["--joint",file] := args then
    let suite ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? (α := OpenPortVectors.JointSuite))
    if suite.version != 1 || suite.cases.isEmpty then throw (IO.userError "empty or unsupported joint-port suite")
    for c in suite.cases do IO.ofExcept ((OpenPortVectors.jointCase c).mapError fun e => s!"{c.name}: {e}")
    IO.println s!"{suite.cases.length} joint path decisions agree with the reference and the stated observations"
    return
  let [file] := args | throw (IO.userError "expected open-port fixtures")
  let v ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= Lean.fromJson? (α := OpenPortVectors.Suite))
  if v.version != 1 || v.laws.isEmpty || v.probes.isEmpty || v.shapes.isEmpty || v.waits.isEmpty then throw (IO.userError "empty or unsupported suite")
  for c in v.laws do IO.ofExcept ((OpenPortVectors.law c).mapError fun e => s!"{c.name}: {e}")
  for c in v.probes do IO.ofExcept ((OpenPortVectors.direct c).mapError fun e => s!"{c.name}: {e}")
  for s in v.shapes do unless OpenPortVectors.shape s do throw (IO.userError s!"{s.name}: shape availability disagrees")
  for c in v.waits do IO.ofExcept ((OpenPortVectors.waiting c).mapError fun e => s!"{c.name}: {e}")
  IO.println s!"{v.laws.length} source rules and {v.probes.length} direct batches passed at both ask points; {v.shapes.length} shape and {v.waits.length} joint wait cases passed"
