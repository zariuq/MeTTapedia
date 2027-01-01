import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.LanguageDef.WellSortedChecker
import Mettapedia.OSLF.MeTTaIL.ReferenceStep
import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
import Lean

/-!
Replay Transform proof trees against the rules of the authored module.
The input for each line is a claim with an attached witness. The reader
handles root rewrites of constructor terms with step premises. A rule
name chooses candidate source occurrences. The child endpoints supply
the intermediate terms, and the source checker validates the rebuilt
evidence. The display of an endpoint does not by itself prove a step.
-/

set_option autoImplicit false

namespace CheckStepInputs

open Lean Elab Command
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.WellSorted (checkOpenPatternWellSorted)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences (Subject Cursor)

abbrev S := Mettapedia.Languages.MeTTa.PLeaTTa.Source.Atom

mutual
def value : S → Except String Pattern
  | .expr (.gnd (.str op) :: fields) => return .apply op (← values fields)
  | _ => throw "expected a constructor term"

def values : List S → Except String (List Pattern)
  | [] => pure []
  | arg :: fields => return (← value arg) :: (← values fields)
end

/-- All input and output terms are part of the proof. -/
inductive Tree where
  | node (sortName : String) (s t : Pattern) (name : String) (children : List Tree)

mutual
def tree (ty : String) (s t : Pattern) : S → Except String Tree
  | .expr [.sym "witness", .expr [.sym "rewrite", .gnd (.str name), .expr [.sym "at"], out]] => do
    unless (← value out) == t do throw "different conclusion in the citation"
    return .node ty s t name []
  | .expr [.sym "witness", .expr [.sym "rewrite", .gnd (.str name), .expr [.sym "at"], out,
      .expr (.sym "premises" :: children)]] => do
    unless (← value out) == t do throw "different conclusion in the citation"
    return .node ty s t name (← trees children)
  | _ => throw "expected a root rewrite"

def trees : List S → Except String (List Tree)
  | [] => pure []
  | .expr [.sym "step", .gnd (.str ty), s, t, w] :: rest =>
    return (← tree ty (← value s) (← value t) w) :: (← trees rest)
  | _ => throw "expected a step premise"
end

def read (line : String) : Except String Tree := do
  let .expr [.sym "prove", .gnd (.str ty), s, .sym "~>", t, w] ←
      Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr line
    | throw "expected a proof with a witness"
  tree ty (← value s) (← value t) w

def Tree.endpoints : Tree → Pattern × Pattern
  | .node _ s t _ _ => (s,t)

/- Reconstruction keeps all matches, including repeated uses of one
rule. Only parameters actually missing at this call can enter it. -/
mutual
def proofs (mode : Inputs) (L : LanguageDef.Source) : Tree → List Witness
  | .node ty s t name children => do
    let sorted := checkOpenPatternWellSorted L (fun _ => none) [] (.base ty)
    guard (sorted s && sorted t)
    let (r, i) ← L.rewrites.zipIdx
    guard (r.name == name)
    let initial ← mode.matchLeft r s
    let (ws, _) ← ports mode L (mode.start r) initial r.premises children
    let w := Witness.rule i initial ws
    guard (mode.checkStep Engine.RelationEnv.empty L s w == some t)
    return w
termination_by structural tree => tree

def ports (mode : Inputs) (L : LanguageDef.Source) (sites : Frame) (current : Bindings) :
    List Premise → List Tree → List (List Witness × Bindings)
  | [], [] => [([], current)]
  | p :: ps, child :: rest => do
    let (s, t) := child.endpoints
    let (source, target) ← (stepEndpoints p).toList
    let candidate ← matchPattern source s
    let known ← (mode.enter? current source candidate).toList
    let depth := mode.level sites p
    guard (mode.send sites known depth source == some s)
    let proof ← proofs mode L child
    let matched ← mode.outputs sites depth target t (some known)
    let extended ← (mode.combine known matched).toList
    let (ws, final) ← ports mode L (mode.next sites) extended ps rest
    return (.premiseStep proof t matched extended :: ws, final)
  | _, _ => []
termination_by structural _ children => children
end

/-- Independent execution receives the question and all the nullary
constructors. No intermediate value is read from the proof. -/
def execute (l : LanguageDef.Source) (subject target : Pattern) (rank : Nat) : List Witness :=
  let candidates := l.terms.filterMap fun term =>
    if term.params.isEmpty then some (Pattern.apply term.label []) else none
  let start : Subject l := ⟨subject⟩
  let cursor := (Cursor.start candidates start).resume rank
  cursor.rows.filterMap fun (w,t) => if target == t then some w else none

unsafe def check : CommandElabM Unit := do
  let some file ← IO.getEnv "INPUT_MODULE" | throwError "expected INPUT_MODULE"
  let some theory ← IO.getEnv "INPUT_THEORY" | throwError "expected INPUT_THEORY"
  let some cases ← IO.getEnv "INPUT_PROOFS" | throwError "expected INPUT_PROOFS"
  let src ← Commands.readModuleText (← IO.FS.readFile file) file
  let l ← match elaborateTheoryAuthored [] src [theory] with
    | .ok l => pure l
    | .error e => throwError "cannot elaborate {theory}, {repr e}"
  let lines := (← IO.FS.readFile cases).trimAscii.toString.splitOn "\n"
  for line in lines do
    let [label, expected, raw] := line.splitOn "\t" | throwError "expected a labelled test"
    let .ok proof := read raw | throwError "{label} is outside the root rewrite fragment"
    let derived := proofs .schematic l proof
    let answers := derived.length
    let fixed := (proofs .literal l proof).length
    let result := s!"{answers}/{fixed}"
    unless result == expected do throwError "{label} expected {expected}, got {result}"
    if !derived.isEmpty then
      let (s,t) := proof.endpoints
      let choices := execute l s t 5
      for w in derived do
        unless choices.any (fun v => @decide (w = v) (witnessEq w v)) do
          throwError "{label} the compiled calls did not recover the cited proof"
    IO.println s!"{label} {result}"

#eval check

end CheckStepInputs
