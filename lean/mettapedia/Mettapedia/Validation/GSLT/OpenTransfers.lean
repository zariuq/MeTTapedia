module

public import Mettapedia.Validation.GSLT.OpenDiagram
public import Mettapedia.GSLT.Compilation.Correctness.OpenTransfers
public import Mettapedia.GSLT.Compilation.Correctness.DiagramStreams
public import Mettapedia.GSLT.Compilation.Correctness.OpenDiagramEvidence

/-!
# Comparing simultaneous maps into a growing family of signatures

A pair of maps from the first source vertex interchanges the two
observable reduction roles. In the first receiving diagram the roles
remain distinguishable at the second height. The second diagram
identifies them at that height. All checks use finite paths from the
actual generator listings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OpenTransfers

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open PresentedRoutes
open _root_.CategoryTheory
open PresentedRoutes.NamedGraph.Selection (Translation vertex)
open DependentJudgments.Public (ChannelMap Probe)
open DependentJudgments.Public.OpenDiagram (forwardAt)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open OpenDiagram (reading labels graph listing sites)
open DependentDiagram (first swapped)

def collapsed (n : ℕ) :=
  if n = 1 then DependentGrowth.identify else labels n

def sources := listing.recorded [0,1,2]

def smaller :=
  ParallelTower.selected collapsed sources id listing.proposal (fun _ => Nat.pair 0 64)

def advance (leg : ChannelMap.Data) (rest : ℕ → ChannelMap.Data) :
    Translation ℕ ℕ ChannelMap.Data :=
  ⟨Nat.succ,fun i => if i = 0 then leg else rest i,fun _ => Nat.pair 0 64⟩

def graphOfChoices (initial : ChannelMap.Data) : Scheme 1 ChannelMap.Data :=
  ⟨[⟨0,1,initial⟩,⟨1,1,FilteredTransfers.identityView⟩,⟨1,1,DependentGrowth.identify⟩],[]⟩

def schedule (x : ℕ → Bool) : (graphOfChoices first).Stream where
  vertex i := if i = 0 then 0 else 1
  choice
    | 0 => ⟨0,by decide +kernel⟩
    | i+1 => if x i then ⟨2,by decide +kernel⟩ else ⟨1,by decide +kernel⟩
  start i := by
    cases i with
    | zero => rfl
    | succ i => cases h : x i <;> simp only [h] <;> rfl
  finish i := by
    cases i with
    | zero => rfl
    | succ i => cases h : x i <;> simp only [h] <;> rfl

def attempts (d : ChannelMap.Data) : (graphOfChoices d).Choices :=
  ⟨fun i => listing.proposal i.val,fun _ => Nat.pair 0 64⟩

def issue (d : ChannelMap.Data) :=
  Scheme.Stream.allStreams (graphOfChoices d) sources Fin.val (attempts d)

theorem every_schedule (issued : (issue first).isSome) (x : ℕ → Bool) :
    ((schedule x).follow sources Fin.val (attempts first)).Accepted :=
  ((issue first).get issued).admits _

def isolated : FilteredTransfers.solo.graph.Selection sources :=
  ⟨fun _ => 0,fun _ => listing.proposal 0,fun _ => 0⟩

def isolatedLeg : Translation (Fin 1) ℕ ChannelMap.Data :=
  ⟨fun _ => 1,fun _ => first,fun _ => Nat.pair 0 64⟩

def send (p : reading.present sites.toFinset) : Decode Nat := do
  let i : sites.toFinset := ⟨graph.point 0,List.mem_toFinset.mpr List.mem_cons_self⟩
  let j : sites.toFinset := ⟨graph.point 1,
    List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  let A := vertex p i
  let B := vertex p j
  let some f := ChannelMap.interpret A B first (Nat.pair 0 64)
    | throw "the initial interpretation did not typecheck"
  let q : Fin 1 → Probe.Question (vertex p) :=
    fun _ => ⟨.compare A i j (𝟙 A) f.1,ChannelMap.Support.identity A,f.2⟩
  let one := forwardAt sites (by simp [sites]) [] p q reading (advance first labels) (ChannelMap.reader 1)
  let two := forwardAt sites (by simp [sites]) [] p q reading (advance swapped labels) (ChannelMap.reader 1)
  let later := forwardAt sites (by simp [sites]) [] p q smaller (advance swapped collapsed)
    (ChannelMap.reader 1)
  let normal := one 55 4 [0]
  let merged := later 55 4 [0]
  report "transfer of a comparison" [
    ("retained destination",(normal.map fun p => graph.name p.2.1) == some 2),
    ("wrong channel action",(two 55 4 [0]).isNone),
    ("identified destination",(merged.map fun p => (ParallelTower.graph collapsed).name p.2.1) == some 2),
    ("unused proof data",(one 55 4 [0,0]).isNone)]

/-- For the pair of positions [2,1], choose the paths [] and [2].
For two copies of position 1, use the common path [2]. -/
def run : Decode Nat := do
  let a := advance first labels
  let b := advance swapped labels
  let p := advance first collapsed
  let q := advance swapped collapsed
  let r := ChannelMap.reader 1
  let missing := advance (DependentGrowth.shift true [0,1]) labels
  let start := graph.point 0
  let before ← report "maps of open diagrams" [
    ("all scheduled continuations",(issue first).isSome),
    ("wrong initial interpretation",(issue (DependentGrowth.shift true [0,1])).isNone),
    ("isolated leg",isolatedLeg.offered r isolated reading (FilteredTransfers.solo.graph.point 0)),
    ("no generator",(isolatedLeg.square r isolated reading 0 0).isNone),
    ("first leg",a.offered r reading reading start),
    ("wrong fiber",!(missing.offered r reading reading start)),
    ("natural square",a.square r reading reading 0 105 == some true),
    ("other source generator",a.square r reading reading 1 105 == some true),
    ("different target heights",a.square r reading reading 0 0 == some false),
    ("distinguished roles",b.square r reading reading 0 105 == some false),
    ("first lifted square",p.square r reading smaller 0 105 == some true),
    ("second lifted square",q.square r reading smaller 0 105 == some true),
    ("initially distinct",!(p.pair q r reading smaller start 0)),
    ("identified later",p.pair q r reading smaller start 55),
    ("still distinct",!(a.pair b r reading reading start 55))]
  if available : reading.offered sites.toFinset then
    return before + (← send ((reading.offered_iff _).mp available))
  else throw "first pair unavailable"

#print axioms every_schedule

end Mettapedia.Validation.GSLT.OpenTransfers
