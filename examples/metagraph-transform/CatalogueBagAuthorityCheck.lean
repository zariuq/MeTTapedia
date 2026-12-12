import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CatalogueBagAuthorityControls

/-! Proof-side differential: directly remove literal atoms from a list,
test the actual remaining read witnesses, and take a catalogue edge. No
marked atoms, minimum peaks, multiset subtraction or rule-compilation
code is used by this finite explorer. No CeTTa test invokes it. -/
namespace CatalogueBagAuthorityCheck
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open CatalogueBag (World)

inductive Premise where
  | none
  | exactly (a n : Nat)
  | atLeast (a n : Nat)
  deriving Repr

structure Rule where
  src : Bool
  dst : Bool
  take : List Nat
  read : List Nat
  threshold : List Nat
  make : List Nat
  guard : Premise := .none
  deriving Repr

private def limit (p : Bool) : Nat := if p then 0 else 5
private def weight (a : Nat) := 4-a

def unmarked : List Rule :=
  [⟨false,false,[0],[],[],[1],.none⟩,
   ⟨true,true,[0],[],[],[2],.none⟩,
   ⟨false,true,[],[0],[],[],.none⟩,
   ⟨false,true,[],[1],[],[],.none⟩,
   ⟨true,true,[1],[],[],[2],.none⟩,
   ⟨false,true,[0],[0],[0,0],[1,1],.none⟩]

def changing : List Rule :=
  [⟨false,false,[0],[],[],[1],.none⟩,
   ⟨false,true,[],[],[],[],.exactly 1 0⟩,
   ⟨true,true,[0],[],[],[1],.none⟩,
   ⟨true,true,[1],[],[],[2],.none⟩,
   ⟨false,true,[],[],[],[],.atLeast 1 2⟩]

def families (rs : List Rule) :=
  (List.range (2^rs.length)).map (fun n => rs.zipIdx.filterMap (fun (r,i) => if n.testBit i then some r else none))

def inventories : List (List Nat) :=
  let keys := [0,1,2]
  let pairs := keys.flatMap (fun a => (keys.filter (a ≤ ·)).map fun b => [a,b])
  [[]] ++ keys.map ([·]) ++ pairs ++ (pairs.flatMap fun p => (keys.filter (fun a => p.all (· ≤ a))).map (p++[·]))

def eraseWord (xs : List Nat) : List Nat → Option (List Nat)
  | [] => some xs
  | a::rest => if xs.contains a then eraseWord (xs.erase a) rest else none

def admits (p : Premise) (s : List Nat) : Bool :=
  match p with
  | .none => true
  | .exactly a n => s.count a == n
  | .atLeast a n => decide (n ≤ s.count a)

def next (rs : List Rule) (s : Bool × List Nat) : List (Bool × List Nat) :=
  rs.filterMap fun r => do
    if r.src != s.1 || !admits r.guard s.2 then none else
    let residue ← eraseWord s.2 r.take
    let _ ← eraseWord s.2 r.threshold
    if r.read.all residue.contains then some (r.dst,(residue++r.make).mergeSort) else none

def endpoints (rs : List Rule) : Nat → Bool × List Nat → Option (List (Bool × List Nat))
  | n,s => match next rs s with
    | [] => some [s]
    | steps => match n with
      | 0 => none
      | k+1 => do return (← steps.mapM (endpoints rs k)).flatten.eraseDups
termination_by n _ => n

def guard (p : Premise) : StableCountGuards.Guard Nat :=
  match p with
  | .none => .yes
  | .exactly a n => .exactly a n
  | .atLeast a n => .atLeast a n

def contract (r : Rule) : PositiveBagOverlaps.Law Nat :=
  ⟨r.take,r.read,r.threshold,r.make⟩
def positive (r : Rule) : CatalogueBag.Positive.Entry Bool Nat :=
  ⟨r.src,r.dst,contract r⟩
def counted (r : Rule) : CatalogueBag.Counted.Entry Bool Nat :=
  ⟨r.src,r.dst,⟨contract r,guard r.guard⟩⟩

def states := [false,true].flatMap (fun b => inventories.map (b,·))
def reference (rs : List Rule) (s : Bool × List Nat) : IO (List (Bool × List Nat)) := do
  let some norms := endpoints rs (limit s.1 + (s.2.map weight).sum) s
    | throw (IO.userError s!"inadequate reference limit: {repr rs} @ {s}")
  return norms
def readback (s : Bool × List Nat) : Multiset (Bool ⊕ Nat) :=
  CatalogueBag.pack s.1 s.2

def run : IO Unit := do
  let mut rankedCatalogueCount := 0
  let mut rejected := 0
  for rs in families unmarked do
    let expected ← states.allM (fun s => return (← reference rs s).length==1)
    let actual := CatalogueBag.Positive.checked limit weight (rs.map positive)
    unless actual==expected do throw (IO.userError s!"catalogue disagreement: {repr rs}")
    if !actual then rejected := rejected+1
    rankedCatalogueCount := rankedCatalogueCount+1
  let mut instances := 0
  let mut disagree := 0
  for rs in families changing do
    for s in states do
      let targets ← reference rs s
      let codes := rs.map counted
      match CatalogueBag.Counted.diagnose limit weight codes (s.1,s.2) with
      | .unranked => throw (IO.userError "unexpected lack of rank")
      | .unique t =>
        unless targets.map readback == [t] do throw (IO.userError s!"wrong unique outcome: {repr rs} @ {s}")
      | .disagree a b =>
        let ns := targets.map readback
        unless a != b && ns.contains a && ns.contains b do throw (IO.userError s!"invalid fork: {repr rs} @ {s}")
        disagree := disagree+1
      instances := instances+1
  unless rejected > 0 && rejected < rankedCatalogueCount && disagree > 0 && disagree < instances do
    throw (IO.userError "coverage did not distinguish positive and negative verdicts")
  IO.println s!"{rankedCatalogueCount} positive catalogues ({rejected} conflicts) and {instances} initial guarded worlds ({disagree} conflicts)"
end CatalogueBagAuthorityCheck

def main : IO Unit := CatalogueBagAuthorityCheck.run
