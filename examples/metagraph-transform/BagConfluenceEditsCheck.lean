import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluenceEditControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagConfluencePhaseControls

/-! Independent finite exploration of a catalogue/edit schedule. Nodes
are a phase and a sorted bag of zero, one or two tokens. To enumerate an
edge, replace one token by its literal target, or advance the catalogue.
No critical-pair enumeration, join validator or multiset subtraction is
used by this reference. It runs only in Lean, never as a native gate. -/
namespace BagEditCheck
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open BagConfluenceEdits
abbrev Edge := Nat × Nat
abbrev Atoms := List Nat
abbrev Raw := List Edge
def programs : List Raw :=
  (List.range 8).map (fun mask => ([(1,0),(2,0),(2,1)] : List Edge).zipIdx.filterMap
    fun (e,i) => if mask.testBit i then some e else none)
def rules (p : Raw) : List (GroundBagConfluence.Rule Nat) :=
  p.map fun (a,b) => ([a],[b])

def inventories : List Atoms :=
  [[]] ++ ([0,1,2] : List Nat).map ([·]) ++
    ([0,1,2] : List Nat).flatMap (fun x => ([0,1,2] : List Nat).filterMap fun y => if x≤y then some [x,y] else none)

def next (code_ : Array Raw) (phase : Nat) (s : Atoms) : List (Nat × Atoms) :=
  let fired := s.zipIdx.flatMap (fun (x,i) => (code_[phase]?.getD []).filterMap fun (a,b) =>
    if x=a then some (phase,(s.set i b).mergeSort) else none)
  if phase=0 then fired else (phase-1,s)::fired

def normals (code_ : Array Raw) : Nat → Nat → Atoms → Option (List Atoms)
  | fuel,phase,s => match next code_ phase s with
    | [] => some [s]
    | steps => match fuel with
      | 0 => none
      | k+1 => do return (← steps.mapM (fun (p,a) => normals code_ k p a)).flatten.eraseDups
termination_by fuel _ _ => fuel

def reference (code_ : Array Raw) : IO Bool := do
  let mut ok := true
  for phase in List.range code_.size do
    for s in inventories do
      let some result := normals code_ (phase+s.sum) phase s
        | throw (IO.userError "incomplete reference exploration")
      if result.length != 1 then ok := false
  return ok

def phase3 (a b c : Raw) (i : Fin 3) : List (GroundBagConfluence.Rule Nat) :=
  rules (if i=0 then c else if i=1 then b else a)

def run : IO Unit := do
  let mut rejected := 0
  let mut repaired := 0
  let mut appended := 0
  for a in programs do
    let catalogue := rules a
    let prior := prepare catalogue id []
    let bad := discover id catalogue
    unless bad.isSome != prior.isSome do throw (IO.userError "missing positive or negative decision")
    unless prior.isSome == (← reference #[a]) do throw (IO.userError "cold check")
    for b in programs do
      let edited := rules b
      let retained := (prior.map (·.table)).getD []
      let new_ := prepare edited id retained
      let observed ← reference #[b]
      unless new_.isSome == observed && recheck id catalogue edited bad retained == observed do
        throw (IO.userError s!"replacement: {a} -> {b}")
      repaired := repaired+1
      if let some ok := prior then
        unless (ok.append edited).isSome == (← reference #[a++b]) do throw (IO.userError s!"append: {a}, {b}")
        appended := appended+1
      for c in programs do
        let actual := Phases.check id (List.finRange 3) 0 (phase3 a b c)
        let expected ← reference #[c,b,a]
        unless actual==expected do throw (IO.userError s!"phase timing: {a}, {b}, {c}")
        if !actual then rejected := rejected+1
  unless rejected>0 && rejected<512 && repaired==64 && appended>0 do throw (IO.userError "incomplete coverage")
  IO.println s!"{repaired} replacements, {appended} accepted-base append trials; 512 three-phase catalogues, {rejected} timing/global conflicts."
end BagEditCheck

def main : IO Unit := BagEditCheck.run
