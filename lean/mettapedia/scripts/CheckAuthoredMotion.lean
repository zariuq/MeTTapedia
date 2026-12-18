import Mettapedia.Validation.GSLT.AuthoredMotion
import Mettapedia.Validation.GSLT.InferenceReceiptControls
import Mettapedia.Validation.GSLT.TelescopeRecordControls
import Mettapedia.Validation.GSLT.ModuleTree
import Mettapedia.Validation.GSLT.MovementReceiptControls
import Mettapedia.Validation.GSLT.MemberRouteInvariantSource

/-!
Run from the Lean package with CETTA_ROOT set to the checkout supplying
the authored examples. Optional arguments select the named cases.
Members replays the emitted movement receipts and certifies the closed
refusal on the same source with the Lean chart. It is included in the default run.
Alternatives matches the issued clauses, then replays scoped and mixed proofs.
Formations checks typed conversion, its images and their shifted ordinals.
The default run also checks a complete Lean chart for the conditional
conversion. Pass `--chart` for the chart of every selected file.
-/

set_option autoImplicit false

open Mettapedia.Validation.GSLT
open Mettapedia.Validation.GSLT.AuthoredMotion

private def examples : List (String × String × String) :=
  [("conditional_conversion","Open","Open"),
   ("conditional_conversion","Open","Cycle"),
   ("judgment_collections","Collections","Collections"),
   ("guarded_transport","Source","Source"),
   ("guarded_transport","Source","Share"),
   ("IndexedRoutes","Main","Main"),
   ("IndexedRoutes","Main","Bad"),
   ("proof_graph","Source","ProofGraph"),
   ("hypothetical_conversion","Source","Hypothetical"),
   ("guarded_images","Source","TypedPaths"),
   ("guarded_equations","GuardedEquations","Checked")]

open CheckJudgmentSources (runCeTTa)

private def compile (root file : System.FilePath) (target : String) : IO String :=
  IO.FS.withTempFile fun _ path => do
    let quote (s : String) := (Lean.toJson s).compress
    let code := "!(import! &self \"lib/tcalc_gslt_transform.metta\")\n" ++
      "!(case (gslt:compile-transform " ++ quote file.toString ++ " " ++ quote target ++
      " LNil) (((Compiled $rules $frames $text) (let $written (fs:write " ++
      quote path.toString ++ " $text) compiled)) ($error $error)))"
    let output ← runCeTTa root #["-e",code]
    unless output.trimAscii.toString.splitOn "\n" == ["true","compiled"] do
      throw (IO.userError s!"{target} did not compile")
    IO.FS.readFile path

private def runGoal (root : System.FilePath) (program goal : String) : IO String :=
  IO.FS.withTempFile fun handle path => do
    handle.putStr (program ++ "\n" ++ goal ++ "\n")
    handle.flush
    runCeTTa root #["--lang","tcalc",path.toString]

private def receipts (root file : System.FilePath) : IO (Nat × Nat) := do
  let tree ← CheckJudgmentSources.readTree root file
  let certificate ← IO.ofExcept (MemberRouteInvariant.read ⟨[],tree⟩)
  let T := certificate.theory
  let invariant ← IO.ofExcept certificate.controls
  IO.println s!"MemberRoutes passed {invariant} movement invariant controls"
  (← IO.getStdout).flush
  let [target] := T.source.target | throw (IO.userError "expected one local entry")
  let program ← compile root file target
  let read (goal : String) := do
    IO.ofExcept (MovementReceipt.parse (← runGoal root program goal))
  let mut checks := []
  for name in ["good","empty","pair","twice","bad"] do
    let rows ← read s!"(query {name})"
    let response ← read s!"(derive {name})"
    let tests ← IO.ofExcept ((MovementReceipt.Controls.published T name rows response).mapError fun msg =>
      s!"receipt for {name} failed with {msg}")
    checks := checks ++ tests
  let vector ← read MovementReceipt.Controls.vectorGoal
  checks := checks ++ (← IO.ofExcept (MovementReceipt.Controls.vector T vector))
  let failures := checks.filter (!·.2)
  unless failures.isEmpty do throw (IO.userError s!"receipt checks failed for {failures.map Prod.fst}")
  return (checks.length,invariant)

private def substitutions (root : System.FilePath) (code proof : String) : IO (String × String) := do
  let report ← runGoal root code s!"(read-judgment {proof} (instances))"
  let [accepted,values] := report.trimAscii.toString.splitOn "\n"
    | throw (IO.userError "missing substitution table")
  unless accepted.startsWith "(judgment-proof checked " && values.startsWith "(instances" do
    throw (IO.userError "the emitted proof did not replay")
  return (proof,values)

private def derivations (root : System.FilePath) (code query : String) : IO (List (String × String)) := do
  let lines := (← runGoal root code query).splitOn "\n"
  (lines.filter (·.startsWith "(derivation ")).mapM (substitutions root code)

private def images (root file : System.FilePath) (code : String)
    (source : List (String × String)) : IO (List (String × String)) := do
  let path := (Lean.toJson file.toString).compress
  let start := "(Transported "
  let steps := source.map fun (proof,_) => s!"!(gslt:transport-transform-proof (route) {proof} \"\")"
  let run := "!(import! &self \"lib/tcalc_gslt_transport.metta\")\n" ++
    s!"(= (route) (gslt:compile-transform-route {path} \"Syntax\" \"Add\" LNil))\n" ++
    String.intercalate "\n" steps
  let "true" :: proofs := (← runCeTTa root #["-e",run]).trimAscii.toString.splitOn "\n"
    | throw (IO.userError "missing proof transport result")
  proofs.mapM fun answer => do
    unless answer.startsWith start && answer.endsWith ")" do
      throw (IO.userError "the theory extension refused a source proof")
    substitutions root code ((answer.drop start.length).dropEnd 1).toString

private def declarationScopes (root : System.FilePath) (allCharts : Bool) : IO Nat := do
  let file := root / "tests" / "tcalc" / "modules" / "gslt" / "ScopedCollectionJudgments.module"
  let raw ← CheckJudgmentSources.readTree root file
  let extra ← if allCharts then IO.ofExcept (chart (← IO.FS.readFile file)) else pure []
  let inputs := ⟨[],raw⟩ :: extra
  for tree in inputs do
    let rows ← IO.ofExcept (inspect tree)
    let paths ← rows.mapM fun c => c.reading.views.mapM fun (row,choices) => do
      let [some i] := choices | throw (IO.userError s!"unexpected literal in {row.name}")
      return (row.name,(c.reading.entry.literals.terms.get i).label)
    unless paths.Perm [[("First","Par"),("Second","Par")],[("First","Par"),("Second","Save")]] do
      throw (IO.userError s!"an inference changed scope or lost a reading {paths}")
  return inputs.length

private def alternatives (root : System.FilePath) (allCharts : Bool) : IO Nat := do
  let file := root / "tests" / "tcalc" / "indexed_carriers.module"
  let raw ← CheckJudgmentSources.readTree root file
  let extra ← if allCharts then IO.ofExcept (chart (← IO.FS.readFile file)) else pure []
  let inputs := ⟨[],raw⟩ :: extra
  let mut count := 0
  let mut saved : Option (String × List (String × String)) := none
  for target in ["Syntax","Extended"] do
    let code ← compile root file target
    let scopes ← derivations root code "(derive (underScope) (proofs 3))"
    let [(pair,ps)] ← derivations root code "(derive (both))"
      | throw (IO.userError "expected one combined proof")
    let [(law,ls)] ← derivations root code
        "(derive conv (\"Blue\" (\"First\")) (\"Red\" (\"First\") (\"First\")) (out (\"Here\")))"
      | throw (IO.userError "expected one cross-constructor conversion")
    let offered := (pair,ps) :: (law,ls) :: scopes
    let received ← if let some (_,prior) := saved then images root file code prior else pure []
    for tree in inputs do
      let t ← IO.ofExcept (InferenceReceipt.table tree target code)
      if let some (before,prior) := saved then
        let original ← IO.ofExcept (InferenceReceipt.table tree "Syntax" before)
        count := count + (← IO.ofExcept (original.images t prior received))
      let n ← IO.ofExcept (t.localProofs scopes ["Red","Blue"])
      let _ ← IO.ofExcept (t.readProof "both" pair ps)
      let _ ← IO.ofExcept (t.readProof "conv" law ls)
      let mistake := code.replace "(infer Give --- (givenItem (\"Red\"" "(infer Give --- (givenItem (\"Blue\""
      if (InferenceReceipt.table tree target mistake).isOk then
        throw (IO.userError "repeating one reading hid the loss of another")
      count := count + n + 5
    saved := some (code,offered)
  let code ← compile root file "Reuse"
  let [(proof,sub)] ← derivations root code "(derive (mixed))"
    | throw (IO.userError "expected one proof combining the two readings")
  for tree in inputs do
    let t ← IO.ofExcept (InferenceReceipt.table tree "Reuse" code)
    count := count + (← IO.ofExcept (t.mixed proof sub))
    let some docs := Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Proofs.decode tree
      | throw (IO.userError "the indexed carrier declarations did not decode")
    IO.ofExcept (FormationActions.Search.chain docs)
  return count

private def formations (root : System.FilePath) (allCharts : Bool) : IO Unit := do
  let some R := Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Notation.moduleReader
    | throw (IO.userError "missing module grammar")
  let fixture := root / "tests" / "tcalc"
  let library := System.FilePath.mk "../../metta/gslt/module"
  let cases : List (System.FilePath × String × List String × List FormationLaws.Inventory.Selection) := [
    (fixture,"formation_equations",[],[.base,.extended,.joined]),
    (fixture,"hypothetical_conversion",[],[.unmarked,.hypothetical]),
    (library,"LeanLogicFormationBlindWitness",["LeanLogic","LeanLogicFixtures"],[.witness,.irrelevance])]
  for (dir,file,imports,targets) in cases do
    let path := dir / (file ++ ".module")
    let keys := imports.map (· ++ ".module")
    let deps ← keys.mapM fun (key : String) => do return (key,← CheckJudgmentSources.readTree root (dir / key))
    let source ← CheckJudgmentSources.readTree root path
    let extra ← if allCharts then do
      let texts ← keys.mapM fun (key : String) => do return (key,← IO.FS.readFile (dir / key))
      let some parses := R.packed ⟨texts,← IO.FS.readFile path⟩ 32768 some
        | throw (IO.userError s!"incomplete chart for {file}")
      if parses.isEmpty then throw (IO.userError s!"no parse of {file}")
      pure (parses.map Prod.snd)
    else pure []
    for tree in ⟨deps,source⟩ :: extra do
      for target in targets do
        let _ ← IO.ofExcept (FormationLaws.Inventory.fromGrammar tree target)
      if targets.contains .base then
        IO.ofExcept (FormationActions.Inventory.fromGrammar tree FormationActions.Inventory.extensions)
        let shifts ← IO.ofExcept (FormationInd.Inventory.fromGrammar tree)
        IO.println s!"Cited proof positions {FormationInd.Inventory.report shifts}"
      if targets.contains .witness then
        IO.ofExcept (FormationActions.Inventory.fromGrammar tree FormationActions.Inventory.binders)
    IO.println s!"{file} passed {targets.length} selections on {extra.length + 1} reader input(s)"
    (← IO.getStdout).flush
  IO.println s!"{← IO.ofExcept TelescopeRecord.Controls.check} dependent conversion controls passed"

def main (args : List String) : IO Unit := do
  let some location ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let root ← IO.FS.realPath location
  let allCharts := args.contains "--chart"
  let names := args.filter (· != "--chart")
  let wanted := examples.filter fun (_,_,name) => names.isEmpty || names.contains name
  for name in names do
    unless ["Members","Formations","Alternatives"].contains name || wanted.any (fun c => c.2.2 == name) do throw (IO.userError s!"unknown example {name}")
  let mut count := 0
  for (file,original,target) in wanted do
    let path := if file == "IndexedRoutes" then
        System.FilePath.mk "../../metta/gslt/examples/IndexedRoutes.module"
      else root / "tests" / "tcalc" / (file ++ ".module")
    let selected := if target ∈ ["ProofGraph","Hypothetical"] then original else target
    IO.println s!"Checking {file}/{selected}"
    (← IO.getStdout).flush
    let direct ← CheckJudgmentSources.readTree root path
    let inspect tree := do
      let chosen ← selectEntry tree original selected
      validate target ⟨[],chosen⟩
    let run tree := IO.ofExcept ((inspect tree).mapError fun msg => s!"{file}/{selected} rejected {msg}")
    let checks ← run direct
    IO.println s!"{file}/{selected} passed {checks} reader controls"
    count := count + checks
    if allCharts || (names.isEmpty && target == "Open") then
      let trees ← IO.ofExcept (chart (← IO.FS.readFile path))
      let results ← trees.mapM fun docs => run docs.main
      IO.println s!"{file}/{selected} passed {results.sum} chart controls across {trees.length} parses"
      count := count + results.sum
  if names.isEmpty || names.contains "Members" then
    let file ← IO.FS.realPath "../../metta/gslt/examples/MemberRoutes.module"
    unless (← IO.FS.readFile file) == memberRoutes do
      throw (IO.userError "the member fixture changed after compilation")
    let (checked,invariant) ← receipts root file
    IO.println s!"MemberRoutes passed {checked} emitted receipt controls"
    (← IO.getStdout).flush
    count := count + checked + invariant
    let trees ← IO.ofExcept MemberRouteInvariant.audit
    let results ← trees.mapM fun tree => IO.ofExcept (memberChecks tree)
    IO.println s!"MemberRoutes passed {results.sum} native controls and excluded every closed proof of bad across {trees.length} parses"
    count := count + results.sum
  if names.isEmpty || names.contains "Alternatives" then
    let inputs ← declarationScopes root allCharts
    IO.println s!"Collection declaration scopes passed on {inputs} input(s)"
    let checked ← alternatives root allCharts
    IO.println s!"IndexedCarriers passed {checked} proof and occurrence controls"
    count := count + checked
  if names.isEmpty || names.contains "Formations" then
    formations root allCharts
  if count > 0 then IO.println s!"{count} joint inference controls passed"
