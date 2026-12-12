import scripts.CheckJudgmentSources
import Mettapedia.GSLT.Compilation.Correctness.GeneratorSeparation

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Both readers use the same authored module. The extension adds a rule,
with the inclusion acting identically on the old constructors. Each
side checks the other's separation and the effect of adding that rule.
-/

set_option autoImplicit false

namespace CheckDiagramSeparation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence.ToTransform (translate)
open GeneratorSeparation (Cell Arrow graph)
open CheckJudgmentSources (Surface readTree)

def file := "tests/tcalc/stage_search.module"
def stage (later : Bool) :=
  let name := if later then "(\"NewEdge\" \"Growing\")" else "\"Growing\""
  s!"(stage \"{file}\" {name})"

def emit (cell : Cell Bool) : String :=
  s!"(at {stage cell.1} (head {(Lean.toJson cell.2.1).compress} {cell.2.2}))"

def readCell (cell : Surface) : Except String (Cell Bool) := do
  let .expr [.sym "at",.expr [.sym "stage",.gnd (.str path),selector],
       .expr [.sym "head",.gnd (.str name),.gnd (.int arity)]] := cell
    | throw "expected a constructor at a stage"
  unless path == file && arity ≥ 0 do throw "unexpected stage or arity"
  let index ← match selector with
    | .gnd (.str "Growing") => pure false
    | .expr [.gnd (.str "NewEdge"),.gnd (.str "Growing")] => pure true
    | _ => throw "unexpected theory"
  return (index,name,arity.toNat)

def decode (line : String) : Except String (Finset (Cell Bool) × Finset (Cell Bool)) := do
  let raw ← Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr line
  let .expr [.sym "separation",.expr (.sym "from" :: p),.expr (.sym "to" :: q)] := raw
    | throw "expected two regions"
  return ((← p.mapM readCell).toFinset,(← q.mapM readCell).toFinset)

def region (all : List (Cell Bool)) (s : Finset (Cell Bool)) : Except String String := do
  let cells := all.filter (· ∈ s)
  unless cells.toFinset = s do throw "a certificate mentions an unknown constructor"
  return String.intercalate " " (cells.reverse.map emit)

def encode (all : List (Cell Bool)) (p q : Finset (Cell Bool)) : Except String String := do
  return "(separation (from " ++ (← region all p) ++ ") (to " ++ (← region all q) ++ "))"

def inventory (index : Bool) (lang : LanguageDef) : List (Cell Bool) :=
  lang.terms.map fun r => (index,r.label,r.params.length)

def read (root : System.FilePath) (query : String) : IO (List String) := do
  let start := "!(import! &self \"lib/tcalc_gslt_growth.metta\")\n" ++
    "(= (source) " ++ stage false ++ ")\n" ++
    "(= (links) (arrows (arrow (source) (grow \"NewEdge\"))))\n" ++
    "(= (term-at $h) (at (source) \"Term\" ($h (\"Seed\"))))\n"
  let r ← IO.Process.output {cmd := (root / "cetta").toString, args := #["-e",start ++ query], cwd := some root}
  unless r.exitCode == 0 do throw (IO.userError r.stderr)
  let "true" :: answers := r.stdout.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "the stage reader failed")
  return answers

def extension (root : System.FilePath) (path name extra : String) : IO (LanguageDef × LanguageDef) := do
  let src ← IO.ofExcept (LbnfDecode.decode (← readTree root (root / path)))
  let .ok initial := elaborateTheoryAuthored [] src ["Growing"]
    | throw (IO.userError "cannot elaborate Growing")
  let .ok (_,extended) := applyTheory [] src [name] [.apply ["Growing"] []]
    | throw (IO.userError s!"cannot apply {name}")
  let .ok (⟨final,_⟩) := elaborateValue name (authoredNames extended)
    | throw (IO.userError "cannot elaborate the extended theory")
  unless initial.terms == final.terms && initial.equations == final.equations &&
      final.rewrites.map (·.name) == initial.rewrites.map (·.name) ++ [extra] &&
      final.rewrites.take initial.rewrites.length == initial.rewrites do
    throw (IO.userError s!"expected an inclusion adding only {extra}")
  return (initial,final)

def generators : List (Arrow Bool) := [⟨false,true,GeneratorSeparation.Examples.unchanged⟩]

def checkGarden (root : System.FilePath) : IO Unit := do
  let (initial,final) ← extension root "examples/Garden.module" "Spring" "Bloom"
  let family := fun i : Bool => if i then final else initial
  let g := graph family generators
  let bud : Cell Bool := (false,"Bud",1)
  let flower : Cell Bool := (false,"Flower",0)
  let ash : Cell Bool := (false,"Ash",0)
  let size := initial.terms.length + final.terms.length
  unless ((graph family []).propose bud flower size).isSome &&
      (g.propose bud flower size).isNone && (g.propose bud ash size).isSome do
    throw (IO.userError "unexpected garden regions")
  let seed := Pattern.apply "Seed" []
  let term := Pattern.apply "Bud" [seed]
  let grow := Pattern.apply "Bud" [.apply "Branch" [.lambda (some "sun") (.apply "Pair" [.bvar 0,seed])]]
  let run := fun l => ListedExecution.endpoints (fun x => [x]) (translate Engine.RelationEnv.empty l) 1 term
  unless run initial == [grow] && run final == [grow,.apply "Flower" []] do
    throw (IO.userError "unexpected growth or binding in the compiled program")
  IO.println "Garden adds exactly one new move and retains the bound occurrence."

def inspect : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let (initial,final) ← extension root file "NewEdge" "Choose"
  let family := fun i : Bool => if i then final else initial
  let g := graph family generators
  let start : Cell Bool := (false,"Start",1)
  let goal : Cell Bool := (false,"Goal",1)
  let exit : Cell Bool := (false,"Ready",1)
  let all := inventory false initial ++ inventory true final
  let some (p,q) := g.propose start goal all.length
    | throw (IO.userError "no Lean separation of Start and Goal")
  let some (localP,localQ) := (graph family []).propose start exit all.length
    | throw (IO.userError "the initial stage no longer separates Start and Ready")
  if g.check start exit localP localQ then throw (IO.userError "the new exit escaped the Lean check")
  let positive ← IO.ofExcept (encode all p q)
  let changed ← IO.ofExcept (encode all localP localQ)
  let [receipt,seen,rejected] ← read root
    ( "!(gslt:separate-transform-diagram (links) (term-at \"Start\") (term-at \"Goal\") LNil 1000)\n" ++
      "!(gslt:check-transform-diagram (links) (term-at \"Start\") (term-at \"Goal\") " ++ positive ++ " LNil 1000)\n" ++
      "!(gslt:check-transform-diagram (links) (term-at \"Start\") (term-at \"Ready\") " ++ changed ++ " LNil 1000)\n")
    | throw (IO.userError "expected creation, replay and a changed-family control")
  unless seen == "(paths absent)" && rejected.startsWith "(gslt:refused " do
    throw (IO.userError s!"unexpected CeTTa replay {seen} {rejected}")
  let (front,images) ← IO.ofExcept (decode receipt)
  unless g.check start goal front images && front = p && images = q do
    throw (IO.userError "the CeTTa certificate did not yield the same checked regions")
  if g.check start goal front (images.erase (true,"Goal",1)) then
    throw (IO.userError "a missing image escaped replay")
  IO.println s!"Checked both directions on {initial.rewrites.length} and {final.rewrites.length} rewrites, {front.card} forward keys and {images.card} target keys."
  checkGarden root

#eval inspect

end CheckDiagramSeparation
