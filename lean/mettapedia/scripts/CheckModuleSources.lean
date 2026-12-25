import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.Validation.GSLT.TelescopeRecord
import Mettapedia.Validation.GSLT.IndexedRecord
import Mettapedia.Validation.GSLT.FamilyDeclarations
import Mettapedia.Validation.GSLT.OrdinaryRecord
import Mettapedia.Validation.GSLT.DeclarationRecord
import Mettapedia.Validation.GSLT.FamilyRecord
import Mettapedia.GSLT.Compilation.ModuleAdmission
import Mettapedia.GSLT.Compilation.Correctness.IndexedSchemes
import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import Mettapedia.GSLT.Compilation.Correctness.ModuleEntries
import Mettapedia.GSLT.Compilation.Correctness.ModuleOrigins
import Mettapedia.GSLT.Compilation.Correctness.InferenceVisits
import Mettapedia.GSLT.Compilation.Correctness.ParametricVisits
import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings
import Mettapedia.GSLT.Compilation.Correctness.LiteralAmbiguity
import Mettapedia.GSLT.Compilation.Correctness.FormationLawLayouts
import Mettapedia.GSLT.Compilation.Correctness.TypedFirings
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricScopes
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRelations
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
MODULE_FILE selects one source, including an example outside the library.
MODULE_FIXTURES names a completed coverage.tsv file. Replay its fixture
selections, comparing successful formation at the chosen depth with
the recorded lowerings. A refusal needs a source rejection or an exact
emptiness result. An open search makes the comparison inconclusive.
The optional MODULE_ONLY substring restricts the inventory by relative path.
MODULE_INTERPRETATIONS names the same coverage.tsv for checking the
library entries that are interpreted in a larger indexed application.
MODULE_APPLICATION supplies a companion for theories requiring arguments.
Otherwise their instantiations are selected from the examples directory.
MODULE_FROM resumes the lexicographically ordered inventory at the given file.
MODULE_LEDGER records each phase and verdict as it occurs.
MODULE_READINGS writes declaration headers, typed readings and justified
refusals as JSON lines. Records retain positions, operation choices,
binder scopes, order of tests and every supplied operand.
MODULE_TYPED=1 reconstructs each selected inference at its original
position and connects every ordinary rewrite and equation to
the typed firing program, including implicit binder declarations and
the sort at each projected argument. Equations are counted once. Their enabled
directions and guard instructions are counted separately. MODULE_TYPED=strict
requires at least one checked formation at every such occurrence.
MODULE_SORT_LEVEL sets the finite formation depth, defaulting to zero.
Every available reading at that level is replayed. Each source position
counts once. Separate counts describe the checked formations, their ports
and guards, including alternatives sharing a single source position.

Each source is read as a Lean module command and through the shared LBNF
grammar. Compare the declarations before resolving imports and applying
the entry. A printed count never substitutes for comparison of the trees.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace CheckModuleSources

open Lean.Elab.Command
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef LogicRelationDecl Pattern Premise)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CheckJudgmentSources (readTree)

abbrev Library := List (String × ModuleData)

def safe (text : String) : String :=
  ((text.replace "\n" " ").replace "\t" " ").take 240 |>.toString

def log (s : String) : IO Unit := do
  if let some path ← IO.getEnv "MODULE_LEDGER" then
    IO.FS.withFile path .append (fun h => h.putStrLn s)
  IO.println s

def progress (s : String) : IO Unit := do
  if let some path ← IO.getEnv "MODULE_LEDGER" then
    let now ← IO.monoMsNow
    IO.FS.withFile path .append (fun h => h.putStrLn s!"# {now} {s}")

abbrev Evidence := List (String × Judgments.Blocks)

def grammarDocument (tree : Atom) : Except String (Document × Evidence) := do
  match ← LbnfDecode.node tree with
  | ("MFile",_) =>
    let (src,data) ← CheckJudgmentSources.document tree
    let proof : Evidence := data.map (fun (n,p) => (n,⟨p.declarations,p.formation,p.inferences⟩))
    return (⟨src,[]⟩,proof)
  | _ => return (← LbnfDecode.decodeDocument tree,[])

def firstDifference {α : Type} [DecidableEq α] [Repr α] (xs ys : List α) : String := Id.run do
  for x in xs, y in ys, i in [0:xs.length] do
    if x ≠ y then
      let left := (reprStr x).toList
      let right := (reprStr y).toList
      let n := (left.zip right).takeWhile (fun ab => ab.1 == ab.2) |>.length
      let snippet := fun (zs : List Char) => String.ofList ((zs.drop (n-40)).take 86)
      return safe s!"{i} {snippet left} versus {snippet right}"
  return s!"length {xs.length} versus {ys.length}"

def blockDifference (x y : Block) : String :=
  match x,y with
  | .terms xs bs ps,.terms ys cs qs =>
    if xs ≠ ys then "constructor " ++ firstDifference xs ys
    else if bs ≠ cs then "bare " ++ firstDifference bs cs
    else "priorities " ++ firstDifference ps qs
  | .presentation xs, .presentation ys => "grammar " ++ firstDifference xs ys
  | .rewrites xs,.rewrites ys => "rewrite " ++ firstDifference xs ys
  | .equations xs,.equations ys => "equation " ++ firstDifference xs ys
  | _, _ => "different blocks"

def theoryDifference (p q : Theory) : String := Id.run do
  if let .extend _ xs := p.body then
    if let .extend _ ys := q.body then
      for x in xs, y in ys do
        if x ≠ y then return p.name ++ " " ++ blockDifference x y
  return p.name ++ " expressions differ"

def differences (a b : Document) : String := Id.run do
  let first := a.presentation
  let second := b.presentation
  if first.imports ≠ second.imports then return "imports"
  if first.entry ≠ second.entry then return "entry"
  if first.name ≠ second.name then return "module name"
  for p in first.theories, q in second.theories do
    if p ≠ q then return theoryDifference p q
  if first.theories.length ≠ second.theories.length then return "theory count"
  if a.strategies ≠ b.strategies then return "strategy"
  return ""

abbrev Readings := List (String × ParametricAssembly.Dependency)

structure Loaded where
  readings : Readings := []
  scopes : List (String × ParametricScopes.Notation) := []
  mixed : List (String × ModuleData × Correctness.IndexedSource.Program × List String) := []
  authored : List (String × Correctness.ModuleGrammar.Proofs.Authored) := []
  attached : List String := []

def ordinaryLibrary (rs : Readings) : Library :=
  rs.filterMap fun
    | (f,.ordinary m _) => some (f,m)
    | _ => none

/-- Each import is resolved from its own file. Distinct directories can
use the same spelling without conflating their modules. The supplying
signature determines whether a child also needs sort arguments. -/
unsafe def load (cetta : System.FilePath) (roots : List System.FilePath)
    (cache : IO.Ref Loaded) (path : System.FilePath) (active : List String := []) (tree? : Option Atom := none) :
    CommandElabM ParametricAssembly.Dependency := do
  let path ← IO.FS.realPath path
  let key := path.toString
  if let some previous := (← cache.get).readings.lookup key then return previous
  if key ∈ active then throwError "cyclic module import"
  let name := path.fileName.getD "source"
  progress s!"grammar {name}"
  let tree ← match tree? with
    | none => readTree cetta path
    | some tree => pure tree
  progress s!"tree {name}"
  let source ← IO.FS.readFile path
  let parsed ← ParametricCommands.readSyntax source name
  let (_,imports :: _) ← Lean.ofExcept (LbnfDecode.node tree) | throwError "expected imports"
  let mut dependencies := []
  let mut keys := []
  let mut families := ParametricCommands.hasParameters parsed
  for i in ← Lean.ofExcept (LbnfDecode.list imports) do
    let ("MImport",[f,_]) ← Lean.ofExcept (LbnfDecode.node i) | throwError "expected an import"
    let orig ← Lean.ofExcept (LbnfDecode.token f)
    let child ← Loader.Resolution.importPath (path.parent.getD ".") orig roots
    let id ← IO.FS.realPath child
    let dep ← load cetta roots cache id (key :: active)
    if let .typed _ := dep then families := true
    dependencies := (orig,dep) :: dependencies
    keys := (orig,id.toString) :: keys
  progress s!"command {name}"
  if families then
    let gs ← Lean.ofExcept (ParametricAssembly.decompose tree)
    let prior := (← cache.get).mixed
    let indexed := keys.filterMap fun (f,id) => (prior.lookup id).map fun (m,_) => (f,m)
    if Correctness.IndexedSchemes.hasInductives gs || !indexed.isEmpty then
      let raw ← ParametricCommands.readIndexed parsed
      let blocks ← Lean.ofExcept (Correctness.IndexedSchemes.grammar gs)
      unless raw.spine = blocks.spine && raw.blocks = blocks.blocks do
        throwError "different indexed families or sort schemes for {name}"
      let lib := indexed ++ ordinaryLibrary dependencies
      let result ← Lean.ofExcept (Correctness.IndexedSchemes.compile raw dependencies lib)
      let some (entry,_) := raw.spine.entry | throwError "missing indexed entry"
      let selected : ParametricAssembly.Dependency := .typed ⟨entry,result.context⟩
      let plan ← Lean.ofExcept (ParametricAssembly.plan raw)
      let heads := plan.layers.flatMap fun
        | .own bs => bs.flatMap fun
          | .inl fs => fs.map (·.name)
          | .inr _ => []
        | .imported f _ => ((keys.lookup f >>= fun id => prior.lookup id).map (·.2.2)).getD []
      cache.modify fun c => {c with
        readings := (key,selected) :: c.readings
        mixed := (key,result.source,result.program,heads) :: c.mixed}
      return selected
    let raw ← ParametricCommands.readSource parsed
    unless raw.spine = gs.spine do throwError "theory expressions differ for {name}"
    let declared ← Lean.ofExcept (ParametricAssembly.plan raw)
    let spelled ← Lean.ofExcept (ParametricScopes.sections gs)
    unless declared = spelled do throwError "different declaration sections or bare annotations for {name}"
    let known := (← cache.get).scopes
    let imports := keys.filterMap fun (f,id) => (known.lookup id).map (f, ·)
    let scopes ← Lean.ofExcept (ParametricScopes.read dependencies imports declared)
    let e ← Lean.ofExcept (ParametricDeclarations.assemble raw)
    let actions ← Lean.ofExcept (ParametricAssembly.spellTree tree)
    unless e = actions do throwError "different lexical actions or theory origins for {name}"
    let command ← Lean.ofExcept (ParametricDeclarations.read (ParametricAssembly.sources dependencies) e)
    let grammar ← Lean.ofExcept (ParametricAssembly.read dependencies tree)
    progress s!"compare {name}"
    unless command.target = grammar.target && command.declarations = grammar.declarations do
      throwError "different typed declarations for {name}"
    cache.modify fun c => {c with
      readings := (key,.typed command) :: c.readings
      scopes := (key,scopes) :: c.scopes}
    return .typed command
  let (doc,proof) ← match grammarDocument tree with
    | .ok v => pure v
    | .error msg => throwError "the grammar tree for {name} did not decode, {msg}"
  let hasProof := proof.any fun (_,b) =>
    !(b.declarations.isEmpty && b.formation.isEmpty && b.inferences.isEmpty)
  let lean ← if hasProof then do
    let (src,read) ← Judgments.Commands.readJudgmentText source
    unless read = proof do throwError "judgment declarations or hypotheses differ for {name}"
    let forms := read.flatMap (fun p => p.2.declarations)
    let inferences := read.flatMap (fun p => p.2.inferences)
    let formation := read.flatMap (fun p => p.2.formation)
    log s!"judgments\t{name}\t{forms.length}\t{formation.length}\t{inferences.length}"
    pure ({ presentation := src, strategies := [] } : Document)
  else Commands.readDocumentText source name
  progress s!"compare {name}"
  let discrepancy := differences lean doc
  if !discrepancy.isEmpty then throwError "different declarations for {name}, {discrepancy}"
  let src := lean.presentation
  let edges ← src.imports.mapM fun edge => do
    let some id := keys.lookup edge.file | throwError "missing dependency {edge.file}"
    return {edge with file := id}
  let state ← cache.get
  let base := {src with imports := edges}
  let resolved := ParametricAssembly.Dependency.ordinary base (ordinaryLibrary state.readings)
  let owner : Correctness.ModuleGrammar.Proofs.Authored ← if hasProof then do
    let selected ← Lean.ofExcept (Owned.read tree)
    unless Owned.grouped selected = proof do throwError "wrong proof owner in {name}"
    pure {selected with document.presentation := base}
  else
    pure ⟨{doc with presentation := base},src.theories.map fun t => (t.name,[])⟩
  let carries := hasProof || edges.any (fun edge => state.attached.contains edge.file)
  cache.set {scopes := state.scopes, mixed := state.mixed, readings := (key,resolved) :: state.readings
             authored := (key,owner) :: state.authored
             attached := if carries then key :: state.attached else state.attached}
  return resolved

def requestedLevel : IO (Option Nat) := do
  let some text ← IO.getEnv "MODULE_SORT_LEVEL" | return none
  let some level := text.toNat? | throw (IO.userError "MODULE_SORT_LEVEL expects a natural number")
  return some level

def inspectTyped (cache : Loaded) (path : System.FilePath)
    (file : String) (source : ParametricAssembly.Export)
    (emit : IO String → IO Unit) : IO Bool := do
  let key := (← IO.FS.realPath path).toString
  if let some (_,p,heads) := cache.mixed.lookup key then
    let hdr ← IO.ofExcept (Mettapedia.Validation.GSLT.IndexedRecord.header file p)
    let names := source.declarations.families.map fun f => (f.head.name,f.names)
    let rows ← IO.ofExcept (Mettapedia.Validation.GSLT.IndexedRecord.rows file p)
    let params := source.declarations.signature.constructors.filterMap fun s =>
      if s.names.isEmpty then none else some (s.body.label,s.names)
    let hdr := hdr.setObjValAs! "sortParameters" names
    let hdr := hdr.setObjValAs! "indexedFamilies" heads
    emit (pure (hdr.setObjValAs! "operationParameters" params).compress)
    for line in rows do emit (pure line)
    log s!"{file}\tindexed-schemes\t{p.entry.operations.length}\t{rows.length}"
    return true
  let c ← IO.ofExcept (ParametricRelations.supply source.declarations)
  let some scopes := cache.scopes.lookup key
    | throw (IO.userError s!"{file} has no recorded declaration scopes")
  unless scopes.allowed.size == c.signature.rules.length do
    throw (IO.userError s!"{file} has misaligned declaration scopes")
  let retained := (scopes.marked ++ scopes.allowed.toList.flatten).eraseDups
  let header := Mettapedia.Validation.GSLT.FamilyDeclarations.header file source c
  emit (pure (header.setObjValAs! "retained" retained).compress)
  let d := c.signature
  let level ← requestedLevel
  let mut occurrences := 0
  for i in List.finRange d.rules.length do
    let r := d.rules.get i
    let n := level.getD 0
    if d.rules.length ≥ 256 && i.val % 256 == 0 then progress s!"sort-family {file} {i.val}"
    let some labels := scopes.allowed[i.val]? | throw (IO.userError "missing declaration scope")
    let alternatives := Correctness.ParametricVisits.atLevelIn c.families d i ⟨labels,scopes.marked⟩ n
    let head (side : Correctness.LiteralAmbiguity.Side)
        (v : Correctness.ParametricVisits.Visit c.families d i) :=
      match r.body.goal, v.rule.body.goal with
      | .rewriting l t, .rewriting x y | .equation l t, .equation x y =>
        Correctness.LiteralAmbiguity.unmarked scopes.marked (side.select l t) (side.select x y)
      | _,_ => none
    if let some (_,competing) := Correctness.LiteralAmbiguity.endpoints head alternatives then
      throw (IO.userError s!"{file}/{r.body.label} has ambiguous collection constructors {competing}")
    if alternatives.isEmpty then
      let cause := match Correctness.SortEvidence.ruleGroups d r with
        | .ok _ => "no witness in this finite stage"
        | .error msg => msg
      log s!"{file}\topen-formation\t{r.body.label}\t{n}\t{safe cause}"
      return false
    let mut width := none
    for v in alternatives do
      unless v.site.position.val == i.val && v.rule.body.label == r.body.label &&
          v.rule.names == r.names do throw (IO.userError s!"{file}/{r.body.label} moved")
      let gs ← IO.ofExcept v.replay
      emit (pure (Mettapedia.Validation.GSLT.FamilyRecord.instruction file v.site))
      let count := (Correctness.SortEvidence.polymorphic gs).length
      unless width.getD count == count do
        throw (IO.userError s!"{file}/{r.body.label} changed its polymorphic operation occurrences")
      width := some count
    if alternatives.length > 1 || level.isSome then
      log s!"formations\t{file}\t{i.val}\t{r.body.label}\t{alternatives.length}"
    occurrences := occurrences + width.getD 0
  log s!"{file}\tparametric\t{d.constructors.length}\t{d.judgments.length}\t{d.rules.length}\t{occurrences}"
  return true

def premiseSymbols : Premise → List (String × Nat)
  | .freshness c => c.term.constructorRefs
  | .congruence s t => s.constructorRefs ++ t.constructorRefs
  | .scopedStep p => p.source.constructorRefs ++ p.target.constructorRefs
  | .relationQuery _ args => Pattern.constructorRefsList args
  | .forAll _ _ p => premiseSymbols p

/-- Distinguish references to a missing term constructor from the names
of relations in the premises. -/
def diagnostics (library : Library) (m : ModuleData) : IO Unit := do
  let some (path,args) := m.entry | return
  let .ok (owner,value) := applyTheory library m path args .positiveInclusion | return
  let l := flattenRaw owner value
  let declared := Std.HashSet.ofList (l.terms.map (fun t => (t.label,t.params.length)))
  let symbols := l.rewrites.flatMap fun r =>
    r.left.constructorRefs ++ r.right.constructorRefs ++ r.premises.flatMap premiseSymbols
  let unknown := (symbols.filter (fun x => !declared.contains x)).eraseDups
  let relations := (l.rewrites.flatMap (fun r => r.premises.flatMap Premise.relationCalls)).eraseDups
  let showSignatures := fun (xs : List (String × Nat)) =>
    String.intercalate " " (xs.map fun (symbol,n) => s!"{symbol}/{n}")
  log s!"# {m.name} undeclared operator signatures {unknown.length} {showSignatures unknown}"
  log s!"# {m.name} premise relation signatures {relations.length} {showSignatures relations}"

/-- Try only interfaces read from the companion source. A source
already declaring operations can use only its own declarations. -/
def supplied (interfaces m : ModuleData) : List (String × ModuleData) := Id.run do
  let some parsed := IndexedOperations.select m | return []
  if !parsed.operations.isEmpty then return []
  let mut found := []
  for t in interfaces.theories do
    let inst := {interfaces with entry := some ([t.name],[])}
    let .ok ops := elaborateOperations [] inst | continue
    let attached := IndexedOperations.attach parsed.core ops
    if (IndexedOperations.Corpus.installWith .strict attached).isSome then
      found := (t.name,attached) :: found
  return found.reverse

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.ScopedPremiseCorrespondence
open Mettapedia.OSLF.MeTTaIL

/-- Count a quantified premise once, retaining its inner mode. In-place
calls are distinguished from calls with a written local context. -/
def modeOf : Premise → TypedOccurrences.Demand → String
  | .freshness _,_ => "fresh"
  | .relationQuery ..,_ => "relation"
  | .forAll _ _ p,.each _ _ body => "each/" ++ modeOf p body
  | .congruence s t,.call scope .. =>
    let head := if scope.isEmpty then "root/" else "in-place/"
    let source := match s with | .fvar _ => "variable" | _ => "computed"
    let reply := match t with | .fvar _ => "variable" | _ => "structured"
    head ++ source ++ "/" ++ reply
  | .scopedStep _,_ => "scoped"
  | _,_ => "unmatched"

abbrev Counts := Std.HashMap String Nat

def addCount (m : Counts) (label : String) : Counts :=
  m.insert label (m.getD label 0 + 1)

def logCounts (kind : String) (m : Counts) (expected : Nat) : IO Unit := do
  let total := (m.toList.map Prod.snd).sum
  unless total = expected do throw (IO.userError s!"{kind} accounts for {total} of {expected}")
  for (label,n) in m.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    log s!"{kind}\t{label}\t{n}"

open Mettapedia.Validation.GSLT

structure Audit where
  clients : List (String × IndexedSource.Program) := []
  records : Option IO.FS.Handle := none
  rejected : Option String := none
  promoted : Nat := 0
  capture : Bool := false
  pending : Array String := #[]
  indexed : Nat := 0
  programs : Nat := 0
  inferences : Nat := 0
  checkedInferences : Nat := 0
  covered : Nat := 0
  laws : Nat := 0
  checkedLaws : Nat := 0
  lawReadings : Nat := 0
  ruleReadings : Nat := 0
  orientations : Nat := 0
  lawGuards : Nat := 0
  lawModes : Counts := {}
  rules : Nat := 0
  typed : Nat := 0
  ports : Nat := 0
  siteModes : Counts := {}
  portModes : Counts := {}

def record (state : IO.Ref Audit) (message : IO String) : IO Unit := do
  let a ← state.get
  if a.capture then
    state.set {a with pending := a.pending.push (← message)}
  else if let some f := a.records then f.putStrLn (← message)

def reject (audit : Option (IO.Ref Audit)) (cause : String) : IO Unit := do
  if let some state := audit then
    state.modify fun s => {s with rejected := some cause}

def refused (name cause msg : String) (l : LanguageDef) : IO Unit := do
  log s!"typed-gap\t{name}\tall\t{cause}\t{safe msg}"
  log s!"typed\t{name}\t0\t{l.rewrites.length}\t0"

def ambiguous (state : IO.Ref Audit) (name label : String)
    (issue : Option (LiteralAmbiguity.Side × List String)) : IO Bool := do
  let some (side,ops) := issue | return false
  let endpoint := match side with | .left => "left" | .right => "right"
  let reason := s!"ambiguous collection literal in {label} on the {endpoint}, {String.intercalate ", " ops}"
  reject (some state) reason
  log s!"notation-refusal\t{name}\t{safe reason}"
  return true

/-- Check each orientation of each available law against the instructions
the interpreter will actually use. The ordinal belongs to the source
equation, even for an orientation whose matcher reads the other side. -/
def typedLaws (state : IO.Ref Audit) (name : String) (a : AuthoredCompilation.Family)
    (proof : Option FormationLaws.Program)
    (level : Nat) (verbose : Bool) : IO Bool := do
  let labels := (presented a.source.name (authoredNames a.source.value)).equations.toArray
  let groups := DeclarationFamilies.equations a.source.literals a.reading level
  let mut count := 0
  let mut formations := 0
  let mut guards := 0
  let mut orientations := 0
  let mut promoted := 0
  let mut modes := (← state.get).lawModes
  for (i,readings) in groups do
    let eq := a.signature.equations.get i
    let some header := labels[i.val]? | throw (IO.userError s!"{name} lost an equation origin")
    if ← ambiguous state name header.name
        (LiteralAmbiguity.endpoints (LiteralAmbiguity.equationHead a) readings) then
      return false
    if readings.isEmpty then
      if let some [] := DeterminedReadings.equations a.source.literals a.reading i then
        reject (some state) s!"equation {i.val}"
        log s!"law-refusal\t{name}\t{i.val}\t{eq.name}"
      else log s!"law-open\t{name}\t{i.val}\t{eq.name}\tlevel {level}"
      continue
    for v in readings do
      unless v.offer.position == i && v.law.name == eq.name do
        throw <| IO.userError s!"{name}/{eq.name} moved to another equation"
      let some replay := ResolvedEquations.accept a.source.literals a.reading v.offer
        | throw <| IO.userError s!"{name}/{eq.name} could not replay a selected law"
      unless replay.law == v.law do
        throw <| IO.userError s!"{name}/{eq.name} replayed a different equation"
      if let some s := proof then
        if let some r ← IO.ofExcept (FormationLaws.project s.input.proof a v) then
          unless s.conversions.contains r do
            throw (IO.userError s!"{name}/{eq.name} has no checked inference at this occurrence")
          let demands := FormationLaws.demands a v
          record state (pure (DeclarationRecord.conversion name header.name r demands))
          promoted := promoted + 1
          guards := guards + demands.length
          for p in r.rule.premises,goal in demands do modes := addCount modes (modeOf p goal)
          continue
      record state (IO.ofExcept (DeclarationRecord.equation name header.name v))
      for side in [ScopedEquationExecution.Orientation.forward,.reverse] do
        let some code := EquationFormation.tests (v.compiled.atSide side) | continue
        let demands := (v.direction side).demands
        unless code.length == eq.premises.length && EquationFormation.agrees code demands do
          throw <| IO.userError s!"{name}/{eq.name} changed its guard ports"
        orientations := orientations + 1
        guards := guards + demands.length
        for p in eq.premises,goal in demands do modes := addCount modes (modeOf p goal)
    if readings.length > 1 || verbose then
      log s!"law-formations\t{name}\t{i.val}\t{eq.name}\t{readings.length}"
    count := count + 1
    formations := formations + readings.length
  state.modify fun s => {s with
    checkedLaws := s.checkedLaws + count
    promoted := s.promoted + promoted
    lawReadings := s.lawReadings + formations
    lawGuards := s.lawGuards + guards
    orientations := s.orientations + orientations
    lawModes := modes}
  if !groups.isEmpty then
    log s!"laws\t{name}\t{count}\t{groups.length}\t{orientations}\t{guards}\t{formations}"
  return DeclarationFamilies.covered groups

/-- Replay every applicable formation at its own declaration. Use the selected
judgment declarations before inferring any remaining relations from
their uses. Execution uses the grammar that
retains operations and resolves each unqualified literal at its use. -/
def typedSites (state : IO.Ref Audit) (name : String) (e : ModuleGrammar.Entry)
    (inferred : LanguageDef) (relations : List LogicRelationDecl) (proof : Option FormationLaws.Program) : IO Unit := do
  if inferred.rewrites.isEmpty && inferred.equations.isEmpty then
    log s!"object-signature\t{name}\t{inferred.terms.length}"
    return
  state.modify fun s => {s with
    programs := s.programs + 1
    rules := s.rules + inferred.rewrites.length
    laws := s.laws + inferred.equations.length}
  let signatures ← match LanguageSortInference.inferLanguageSignatures inferred relations with
    | .error msg => refused name "relations" (reprStr msg) inferred; return
    | .ok ss => pure ss
  let family ← match AuthoredCompilation.Family.read e signatures with
    | .error msg =>
      if let .error why := DeterminedReadings.vocabulary e then
        reject (some state) "vocabulary"
        log s!"vocabulary-refusal\t{name}\t{safe why}"
      else refused name "signature" msg inferred
      return
    | .ok a => pure a
  record state (IO.ofExcept (OrdinaryRecord.constructors name family proof))
  let l := family.signature
  let src := presented e.name e.value
  unless (l.terms.map (·.label)) == (src.terms.map (·.label)) &&
      (l.rewrites.map (·.name)) == (src.rewrites.map (·.name)) &&
      (l.equations.map (·.name)) == (src.equations.map (·.name)) &&
      (CoreReduction.bareLabels l).isEmpty do
    throw <| IO.userError s!"{name} lost an operation or declaration during elaboration"
  let labels := (presented e.name (authoredNames e.value)).rewrites.toArray
  let program := TypedFirings.compile Engine.RelationEnv.empty family.sites
  let mut count := 0
  let mut ports := 0
  let mut formations := 0
  let mut sitesSeen := (← state.get).siteModes
  let mut portsSeen := (← state.get).portModes
  let requested ← requestedLevel
  let level := requested.getD 0
  let laws ← typedLaws state name family proof level requested.isSome
  let groups := DeclarationFamilies.rewrites family.source.literals family.reading level
  for (i,variants) in groups do
    if l.rewrites.length ≥ 256 && i.val % 256 == 0 then progress s!"formation {name} {i.val}"
    let r := l.rewrites.get i
    let some header := labels[i.val]? | throw (IO.userError s!"{name} lost a rewrite origin")
    if ← ambiguous state name header.name
        (LiteralAmbiguity.endpoints (LiteralAmbiguity.rewriteHead family) variants) then
      return
    if variants.isEmpty then
      if let some [] := DeterminedReadings.rewrites family.source.literals family.reading i then
        reject (some state) s!"rewrite {i.val}"
        log s!"rule-refusal\t{name}\t{i.val}\t{r.name}"
      else log s!"rule-open\t{name}\t{i.val}\t{r.name}\tlevel {level}"
      continue
    for v in variants do
      let code := program.code v
      let seen := (program.formation v).premises
      unless program.index v == i && v.result.source.name == r.name do
        throw <| IO.userError s!"{name}/{r.name} changed its source occurrence"
      unless code.tests.length == v.result.source.premises.length && seen.length == v.result.intrinsic.1.length &&
          EquationFormation.agrees code.tests seen do
        throw <| IO.userError s!"{name}/{r.name} changed its premise ports"
      let some replay := ResolvedCollections.accept family.source.literals family.reading v.offer
        | throw <| IO.userError s!"{name}/{r.name} could not replay a selected formation"
      unless family.instruction replay == family.instruction v do
        throw <| IO.userError s!"{name}/{r.name} replayed a different typed instruction"
      record state (pure (DeclarationRecord.instruction name header.name v))
      ports := ports + seen.length
      for p in v.result.source.premises, d in seen do portsSeen := addCount portsSeen (modeOf p d)
    if variants.length > 1 || requested.isSome then
      log s!"formations\t{name}\t{i.val}\t{r.name}\t{variants.length}"
    count := count + 1
    formations := formations + variants.length
    let phase := if r.premises.isEmpty then "unconditional" else "conditional"
    let origin := if r.bindings.isSome then "declared/" else "implicit/"
    sitesSeen := addCount sitesSeen (origin ++ phase)
  let ready := laws && DeclarationFamilies.covered groups
  if ready then
    log s!"issued\t{name}\t{l.rewrites.length}\t{l.equations.length}\t{(CoreReduction.bareLabels src).length}\t{level}"
  state.modify fun s => {s with
    covered := s.covered + (if ready then 1 else 0)
    typed := s.typed + count, ports := s.ports + ports
    ruleReadings := s.ruleReadings + formations
    siteModes := sitesSeen, portModes := portsSeen}
  log s!"typed\t{name}\t{count}\t{l.rewrites.length}\t{ports}\t{formations}"

/-- Use the same application as the attached judgments. Retrieve display labels
from declaration origins only when writing the comparison stream. -/
def authored (library : Library) (m : ModuleData) (policy : ApplicationPolicy) :
    Except Error ModuleGrammar.Assembled :=
  let files : ModuleGrammar.Files Document :=
    ⟨library.map (fun (name,doc) => (name,⟨doc,[]⟩)),⟨m,[]⟩⟩
  withEntry library m (fun owner value =>
    .ok ⟨files,owner,value⟩) policy

def ordinaryEntry (audit : Option (IO.Ref Audit)) (relations : List LogicRelationDecl)
    (proof : Option FormationLaws.Program)
    (name policy : String)
    (src : ModuleGrammar.Assembled) : IO Bool := do
  match checked : ContextualApplications.language src.written with
  | .error msg =>
    reject audit "application"
    log s!"{name}\tapplication\t{safe msg}"
    return false
  | .ok l =>
    let e : ModuleGrammar.Entry := ⟨src,l,checked⟩
    if let some fault := BinderArity.first? (flattenRaw src.name src.value) then
      reject audit "binding"
      log s!"{name}\telaboration\t{safe (reprStr fault)}"
      return false
    log s!"{name}\t{policy}\t{l.terms.length}\t{l.equations.length}\t{l.rewrites.length}"
    if l.rewrites.isEmpty && l.equations.isEmpty then
      let .ok family := AuthoredCompilation.Family.read e relations | return false
      if let some state := audit then
        record state (IO.ofExcept (OrdinaryRecord.constructors name family proof))
      return true
    let state ← match audit with
      | some a => pure a
      | none => IO.mkRef ({} : Audit)
    let previous := (← state.get).covered
    typedSites state name e l relations proof
    return (← state.get).covered = previous + 1

/-- Use the same public selection as the external interpreter. A
selection is a proposal. Reading the complete application still has to
succeed, and the original source must identify its own ordered segment. -/
unsafe def clients (cetta : System.FilePath) (roots : List System.FilePath)
    (cache : IO.Ref Loaded) (file group only start : String) :
    CommandElabM (List (String × IndexedSource.Program)) := do
  let mut out : List (String × IndexedSource.Program) := []
  let dir := cetta / "tests" / "tcalc"
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let header :: entries := lines | throwError "empty inventory"
  let some col := (header.trimAscii.toString.splitOn "\t").findIdx? (· == "interpreted_in")
    | throwError "missing interpreted_in column"
  for line in entries do
    let fields := line.splitOn "\t"
    let raw :: "" :: _ := fields | continue
    unless raw.startsWith group do continue
    let key := (raw.drop group.length).toString
    if key < start || !key.contains only then continue
    let some text := fields[col]? | throwError "incomplete application selection"
    let selected := text.trimAscii.toString
    if selected.isEmpty then continue
    let [app,target] := selected.splitOn " " | throwError "expected an application and entry"
    if app == key then continue
    let path ← Loader.Resolution.importPath dir app roots
    let .ordinary selected deps ← load cetta (dir :: roots) cache path
      | throwError "expected an indexed application"
    let p ← IO.ofExcept (IndexedSource.prepareAt deps selected target)
    if out.any (fun x => x.1 == key) then throwError "repeated application for {key}"
    out := (key,p) :: out
  return out

def indexedRecords (state : IO.Ref Audit) (name : String) (p : IndexedSource.Program)
    (part : Option ModuleData := none) : IO Unit := do
  let rows ← IO.ofExcept (IndexedRecord.rows name p)
  if let some body := part then
    let segment ← IO.ofExcept (IndexedRecord.componentRows name body p)
    unless segment.isSublist rows do throw (IO.userError s!"{name} lost its registered declarations")
    log s!"component\t{name}\t{p.entry.owner}\t{segment.length}"
  record state (IO.ofExcept (IndexedRecord.signature name p))
  for line in rows do record state (pure line)
  state.modify fun st => {st with indexed := st.indexed + 1}

def inspectEntry (audit : Option (IO.Ref Audit)) (relations : List LogicRelationDecl)
    (proof : Option FormationLaws.Program)
    (name : String) (library : Library) (m interfaces : ModuleData) : IO Bool := do
  match authored library m .nominal with
  | .ok src => return ← ordinaryEntry audit relations proof name "ordinary" src
  | .error .requiresIndexedAdmission =>
    match IndexedSource.prepare library m with
    | .ok p =>
      let calls := (p.rewrites.map (·.calls.length)).sum
      let slots := p.entry.registration.profiles.length
      log s!"{name}\tindexed\t{slots}\t{p.rewrites.length}\t{p.equations.length}\t{calls}"
      if let some state := audit then indexedRecords state name p
    | .error why =>
      -- A failure to select the indexed declarations precedes any proof search.
      if let .error .requiresIndexedAdmission := IndexedSource.select library m none .staticInclusion then
        reject audit "indexed declarations"
      -- Some fragments describe the bodies of registered operations.
      -- Bind their missing interface only through a matching declaration.
      let [(source,checked)] := supplied interfaces m
        | log s!"{name}\tindexed-refusal\t{safe why}"; return false
      let .ok (.indexed selected) := ModuleAdmission.prepare .strict library checked
        | log s!"{name}\tindexed-refusal\t{safe why}"; return false
      log s!"{name}\tindexed-companion\t{selected.operations.length}\t{source}"
      if let some state := audit then
        let config ← state.get
        if let some client := config.clients.lookup name then
          indexedRecords state name client (some m)
        else if config.capture || config.records.isSome then
          throw (IO.userError s!"{name} needs a declared application in MODULE_INTERPRETATIONS")
        else
          state.modify fun st => {st with indexed := st.indexed + 1}
  | .error (.notInstance ..) =>
    if let .ok src := authored library m .staticInclusion then
      return ← ordinaryEntry audit relations proof name "static" src
    match authored library m .positiveInclusion with
    | .ok src => return ← ordinaryEntry audit relations proof name "positive" src
    | .error e =>
      reject audit "instance"
      log s!"{name}\telaboration\t{safe (reprStr e)}"
      return false
  | .error e =>
    reject audit "application"
    log s!"{name}\telaboration\t{safe (reprStr e)}"
    diagnostics library m
    return false
  return true

/-- Use the same selected theory and imported application instances
for inference formation. The displayed name alone cannot identify
a declaration across a join. -/
def inspectApplication (audit : Option (IO.Ref Audit)) (cache : Loaded) (file : System.FilePath)
    (name : String) (library : Library) (m interfaces : ModuleData) : IO Bool := do
  let key := (← IO.FS.realPath file).toString
  unless cache.attached.contains key && audit.isSome do
    return ← inspectEntry audit [] none name library m interfaces
  let some state := audit | throw (IO.userError "missing audit state")
  let some source := cache.authored.lookup key | throw <| IO.userError s!"{name}: missing declaration source"
  let files := cache.authored.filter fun p => p.1 != key
  let selected := {source with document.presentation := m}
  let docs := ModuleGrammar.Files.mk files selected
  let some assembled := ModuleGrammar.Proofs.select docs
    | throw <| IO.userError s!"{name}: judgment selection failed"
  record state (IO.ofExcept (OrdinaryRecord.judgments name assembled))
  let marked ← if (FormationLaws.annotations assembled).isEmpty then pure none else do
    let p ← IO.ofExcept (FormationLaws.prepare docs ((← requestedLevel).getD 0))
    log s!"formation-readings\t{name}\t{p.rows.length}"
    pure (some p)
  let accepted ← inspectEntry audit (FormationLaws.relations assembled) marked name library m interfaces
  if !accepted then return false
  let c := assembled.typed.context
  let d := c.signature
  let labels := assembled.origins.map (·.inference.name)
  unless (d.rules.map (·.body.label)) = labels do
    throw <| IO.userError s!"{name}: a declaration moved during inference formation"
  let level := (← requestedLevel).getD 0
  let mut count := 0
  let mut covered := 0
  for i in List.finRange d.rules.length do
    let r := d.rules.get i
    let alternatives := InferenceVisits.atLevel assembled i level
    if alternatives.isEmpty then
      log s!"inference-gap\t{name}\t{i.val}\t{r.body.label}\t{level}"
      continue
    for visit in alternatives do
      unless visit.site.position.val = i.val do throw <| IO.userError s!"{name}: the selected occurrence moved"
      let _ ← IO.ofExcept visit.replay
      record state (pure (FamilyRecord.instruction name visit.site))
      count := count + 1
    covered := covered + 1
  state.modify fun s => {s with
    inferences := s.inferences + d.rules.length
    checkedInferences := s.checkedInferences + covered}
  log s!"typed-inferences\t{name}\t{covered}\t{d.rules.length}\t{count}"
  return covered == d.rules.length

/-- An open theory needs actual arguments. Select a companion whose
entry retains a value of that theory, checking the canonical source
file and all the arguments under the normal application policy. A
mention of the theory in a discarded expression is insufficient. -/
def realizes (path : String) (m : ModuleData) (t : Theory) (deps : Library) (client : ModuleData) : Bool :=
  let names := deps.filter fun p => p.2.name == m.name
  (names.map Prod.fst == [path]) && client.name != m.name &&
    client.imports.any (fun edge => edge.file == path) &&
    match withEntry deps client (fun _ v => .ok v.instanceOf) .positiveInclusion with
    | .ok origins => origins.contains (m.name ++ "." ++ t.name)
    | .error _ => false

section
open scoped Commands
declare_syntax_cat applicationHeader
syntax moduleImport* "Module" ident : applicationHeader

/-- Only the import prefix selects possible arguments. The full body
belongs to the parser for that source's declaration grammar. -/
def applicationImports (path : System.FilePath) : CommandElabM (Array (Lean.TSyntax `moduleImport)) := do
  Lean.activateScoped `Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
  let env ← Lean.getEnv
  let text := Commands.stripBlockComments (← IO.FS.readFile path)
  let ctx := Lean.Parser.mkInputContext text (path.fileName.getD "source")
  let parse := Lean.Parser.andthenFn Lean.Parser.whitespace
    (Lean.Parser.categoryParserFnImpl `applicationHeader)
  let st := parse.run ctx {env,options := {}} (Commands.formatTokens env) (Lean.Parser.mkParserState text)
  unless st.allErrors.isEmpty do throwError "{st.toErrorMsg ctx}"
  let tree : Lean.TSyntax `applicationHeader := ⟨st.stxStack.back⟩
  let `(applicationHeader| $imports:moduleImport* Module $_:ident) := tree
    | throwError "expected a module declaration"
  return imports

def directlyImports (path : System.FilePath) (roots : List System.FilePath)
    (source : String) : CommandElabM Bool := do
  for i in ← applicationImports path do
    let `(moduleImport| import $f:str as $_:ident) := i | throwError "expected an import"
    let dep ← Loader.Resolution.importPath (path.parent.getD ".") f.getString roots
    if (← IO.FS.realPath dep).toString == source then return true
  return false
end

unsafe def instances (cetta : System.FilePath) (roots : List System.FilePath)
    (cache : IO.Ref Loaded) (examples path : System.FilePath) (m : ModuleData) (t : Theory) :
    CommandElabM (List (System.FilePath × Library × ModuleData)) := do
  let key := (← IO.FS.realPath path).toString
  let candidates ← match ← IO.getEnv "MODULE_APPLICATION" with
    | some f => pure #[System.FilePath.mk f]
    | none => do pure ((← examples.readDir).map (·.path) |>.filter (·.extension == some "module"))
  let mut found := []
  for p in candidates.qsort (fun x y => x.toString < y.toString) do
    unless ← directlyImports p roots key do continue
    let .ordinary app deps ← load cetta roots cache p | continue
    if realizes key m t deps app then found := (p,deps,app) :: found
  return found.reverse

/-- Fixture selection is external to the language. The two readers
receive the same file and the same theory name. The expected status is
consulted only after elaboration. -/
structure Trial where
  file : String
  choice : String
  recorded : String

def trials (path : System.FilePath) : IO (List Trial) := do
  let mut out := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if !line.startsWith "fixtures/" then continue
    let file :: choice :: recorded :: _ := line.splitOn "\t"
      | throw (IO.userError "malformed fixture selection")
    unless ["refusal","formation","conversion","derivation","negative","replay","sequent"].contains recorded do
      throw (IO.userError s!"{file} has an unresolved comparison, {recorded}")
    out := out.push (Trial.mk (file.drop "fixtures/".length).toString choice recorded)
  return out.toList

def importsOf (roots : List System.FilePath) (path : System.FilePath) (tree : Atom) :
    IO (List (String × System.FilePath)) := do
  let (_,xs :: _) ← IO.ofExcept (LbnfDecode.node tree) | throw (IO.userError "expected imports")
  (← IO.ofExcept (LbnfDecode.list xs)).mapM fun i => do
    let ("MImport",[f,_]) ← IO.ofExcept (LbnfDecode.node i) | throw (IO.userError "expected an import")
    let key ← IO.ofExcept (LbnfDecode.token f)
    return (key,← Loader.Resolution.importPath (path.parent.getD ".") key roots)

/-- The names of the families declared under `Inductives`. -/
private partial def inductives : Atom → LbnfDecode.Decode (List String)
  | .expression [.symbol "LbnfAstNodeV1",_,.grounded (.string "IFamily"),_,xs] => do
    match ← LbnfDecode.items xs with
    | name :: _ => return [← LbnfDecode.token name]
    | [] => throw "an inductive family needs a name"
  | .expression xs => return (← xs.mapM inductives).flatten
  | _ => return []

def checkTelescope (audit : IO.Ref Audit) (cetta : System.FilePath) (name : String) (which : Option String)
    (path : System.FilePath) (tree : Atom) (edges : List (String × System.FilePath)) : IO Unit := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw (IO.userError "no module grammar")
  let library ← edges.mapM fun (key,file) => do return (key,← readTree cetta file)
  let sources ← edges.mapM fun (key,file) => do return (key,← IO.FS.readFile file)
  let raw : ModuleGrammar.Files Atom := ⟨library,tree⟩
  let input : ModuleGrammar.Files String := ⟨sources,← IO.FS.readFile path⟩
  let alternatives ← IO.ofExcept (ModuleTelescope.compare reader input raw 32768)
  let original ← IO.ofExcept (TelescopeRecord.issue raw which)
  let header ← IO.ofExcept (TelescopeRecord.signature name original)
  let calls ← IO.ofExcept (TelescopeRecord.rows name original)
  let families ← IO.ofExcept ((tree :: library.map (·.2)).mapM inductives)
  let hdr ← IO.ofExcept (Lean.Json.parse header)
  record audit (pure (hdr.setObjValAs! "inductives" families.flatten).compress)
  for line in calls do record audit (pure line)
  let sites := original.program.source.sites
  let origins := sites.map (·.origin)
  for (_,p) in alternatives do
    let c ← IO.ofExcept (TelescopeRecord.issue p which)
    unless c.program.source.sites.map (·.origin) == origins do
      throw (IO.userError s!"{name} moved a dependent declaration")
    let checked ← IO.ofExcept (TelescopeRecord.signature name c)
    let rows ← IO.ofExcept (TelescopeRecord.rows name c)
    unless checked == header && rows == calls do
      throw (IO.userError s!"{name} changed a dependent telescope or one of its typed applications")
  log s!"telescopes\t{name}\t{original.theory.judgments.length}\t{sites.length}\t{alternatives.length}"

private partial def declares (block : String) : Atom → Bool
  | .expression [.symbol "LbnfAstNodeV1",_,.grounded (.string label),_,xs] =>
    label == block || declares block xs
  | .expression xs => xs.any (declares block)
  | _ => false

/-- Neither ordinary nor indexed sections can hold a judgment beside an
inductive family. The dependent reader decides these sources, even when
no declaration writes its telescope. -/
private def isDependent (tree : Atom) : Bool :=
  ModuleTelescope.telescopeSyntax tree || declares "BInductives" tree &&
    (declares "BJudgments" tree || declares "BInferences" tree)

section
open scoped Commands

/-- A module can declare several theories without an entry. The reader
of sort parameters needs one, so make the requested theory the entry.
Keep the theories that it mentions, as written. -/
private def requested (text name : String) : CommandElabM (Option String) := do
  let parsed ← ParametricCommands.readSyntax text name
  unless ParametricCommands.hasParameters parsed do return none
  let `(moduleFile| $imports:moduleImport* Module $m:ident {
      $ts:moduleTheory* $_:moduleStrategy* }) := parsed | return none
  let written := fun (x : Lean.Syntax) => match x.getRange? with
    | some r => String.Pos.Raw.extract text r.start r.stop
    | none => ""
  let rows := ts.toList.map fun t => Id.run do
    let mut names : List String := []
    for x in t.topDown do
      if x.isIdent then names := x.getId.toString (escape := false) :: names
    return (names.reverse,written t)
  let mut kept := [name]
  for _ in rows do
    for (names,_) in rows do
      if names.head?.any kept.contains then kept := (names ++ kept).eraseDups
  let body := rows.filterMap fun (names,source) =>
    if names.head?.any kept.contains then some source else none
  return "\n".intercalate (imports.toList.map written ++
    [s!"Module {m.getId} \{"] ++ body ++ [s!"theory {name}()","}"])
end

unsafe def checkTrial (cetta : System.FilePath) (roots : List System.FilePath)
    (cache : IO.Ref Loaded) (interfaces : ModuleData) (a : IO.Ref Audit)
    (path : System.FilePath) (file selector : String) : CommandElabM Bool := do
  let name := if selector.isEmpty then file else file ++ "/" ++ selector
  unless selector.isEmpty do
    let text := Commands.stripBlockComments (← IO.FS.readFile path)
    if let some source ← requested text selector then
      return ← IO.FS.withTempDir fun dir => do
        let only := dir / (path.fileName.getD "source.module")
        IO.FS.writeFile only source
        checkTrial cetta (path.parent.getD "." :: roots) cache interfaces a only name ""
  let tree ← readTree cetta path
  let edges ← importsOf roots path tree
  for (key,dependency) in edges do
    unless ← dependency.pathExists do
      reject (some a) "missing import"
      log s!"{name}\tmissing-import\t{key}"
      return false
  let which := if selector.isEmpty then none else some selector
  if isDependent tree then
    checkTelescope a cetta name which path tree edges
    return true
  match ← load cetta roots cache path [] (some tree) with
  | .typed typed =>
    if which.isSome then throwError "expected a selected sort family"
    return ← inspectTyped (← cache.get) path name typed (record a)
  | .ordinary raw library =>
    let selected ← match which,raw.entry,raw.theories with
      | some t,_,_ => pure {raw with entry := some ([t],[])}
      | none,some _,_ => pure raw
      | none,none,[t] => pure {raw with entry := some ([t.name],[])}
      | _,_,_ => throwError "expected a unique theory"
    inspectApplication (some a) (← cache.get) path name library selected interfaces

unsafe def fixtures (cetta : System.FilePath) (roots : List System.FilePath) (cache : IO.Ref Loaded)
    (interfaces : ModuleData) (inventory : String) (only start : String)
    (output : Option IO.FS.Handle) : CommandElabM Unit := do
  let dir := cetta / "tests" / "tcalc"
  let files := (← dir.walkDir).filter (·.extension == some "module")
  let keys := (files.map fun p => (p.toString.drop (dir.toString.length + 1)).toString).toList
  let all ← trials inventory
  let attached ← clients cetta roots cache inventory "fixtures/" only start
  unless (all.map Trial.file).eraseDups.mergeSort (· ≤ ·) = keys.mergeSort (· ≤ ·) do
    throwError "the recorded inventory differs from the module files in the fixture directory"
  unless ((all.map fun t => (t.file,t.choice)).eraseDups.length == all.length) do
    throwError "repeated fixture selection"
  let mut total := 0
  let mut positive := 0
  let mut negative := 0
  let mut failures := []
  for t in all do
    if t.file < start || !t.file.contains only then continue
    total := total+1
    let path := dir / t.file
    let a ← IO.mkRef ({capture := output.isSome,clients := attached} : Audit)
    progress s!"reading {t.file} {t.choice}"
    try
      let issued ← checkTrial cetta (dir :: roots) cache interfaces a path t.file t.choice
      let cause := (← a.get).rejected
      let outcome := if issued then "formed" else if cause.isSome then "refused" else "open"
      log s!"comparison\t{t.file}\t{t.choice}\t{outcome}\t{t.recorded}"
      if issued then
        positive := positive+1
        if let some h := output then
          for record in (← a.get).pending do h.putStrLn record
      else if let some rejection := cause then
        negative := negative+1
        if let some h := output then
          let entry := if t.choice.isEmpty then t.file else t.file ++ "/" ++ t.choice
          h.putStrLn (Lean.Json.mkObj [("owner",.str entry),("format",.str "refusal"),
            ("reason",.str rejection)]).compress
      if outcome == "open" || issued == (t.recorded == "refusal") then failures := t.file :: failures
    catch err =>
      log s!"{t.file}\treader\t{safe (← err.toMessageData.toString)}"
      failures := t.file :: failures
  if let some h := output then h.flush
  log s!"fixture-entries\t{total}\t{positive}\t{negative}\t{failures.length}"
  unless total > 0 && failures.isEmpty do
    throwError "source comparison failed on {failures.reverse}"

unsafe def check : CommandElabM Unit := do
  let some rootDir ← IO.getEnv "CETTA_ROOT" | throwError "set CETTA_ROOT"
  let cetta ← IO.FS.realPath rootDir
  let root : System.FilePath := "../../metta/gslt/module"
  let roots := [root, root / "../examples", "artifacts/upstream-authoring-20261008", "artifacts/oslf-languages"]
  if let some path ← IO.getEnv "MODULE_LEDGER" then IO.FS.writeFile path ""
  let selected ← IO.getEnv "MODULE_FILE"
  let files ← match selected with
    | some file => pure #[System.FilePath.mk file]
    | none => do pure ((← root.walkDir).filter (·.extension == some "module"))
  let only := (← IO.getEnv "MODULE_ONLY").getD ""
  let start := (← IO.getEnv "MODULE_FROM").getD ""
  let cache ← IO.mkRef ({} : Loaded)
  let .ordinary interfaces _ ← load cetta roots cache (root / "../examples/IndexedOperationInterfaces.module")
    | throwError "expected the indexed operation interfaces"
  let mode := (← IO.getEnv "MODULE_TYPED").getD ""
  let records ← match ← IO.getEnv "MODULE_READINGS" with
    | none => pure none
    | some target => do
      if mode.isEmpty then throwError "MODULE_READINGS requires MODULE_TYPED=1 or strict"
      pure (some (← IO.FS.Handle.mk target .write))
  if let some inventory ← IO.getEnv "MODULE_FIXTURES" then
    return ← fixtures cetta roots cache interfaces inventory only start records
  let attached ← match ← IO.getEnv "MODULE_INTERPRETATIONS" with
    | none => pure []
    | some inventory => clients cetta roots cache inventory "module/" only start
  let state ← IO.mkRef ({records,clients := attached} : Audit)
  let audit := if mode = "1" || mode = "strict" then some state else none
  let mut total := 0
  let mut agreed := 0
  let mut passed := 0
  let mut families := 0
  for path in files.qsort (fun x y => x.toString < y.toString) do
    let file := if selected.isSome then path.fileName.getD "source"
      else (path.toString.drop (root.toString.length + 1)).toString
    if file < start || !file.contains only then continue
    total := total+1
    try
      let loaded ← load cetta roots cache path
      agreed := agreed+1
      progress s!"elaborate {file}"
      let mut ok := true
      if let .typed c := loaded then
        if ← inspectTyped (← cache.get) path file c (record state) then
          passed := passed+1
          families := families + c.declarations.signature.rules.length
        continue
      let .ordinary src library := loaded | throwError "expected an ordinary presentation"
      if src.entry.isSome then
        ok ← inspectApplication audit (← cache.get) path file library src interfaces
      else
        for t in src.theories do
          let direct := {src with entry := some ([t.name],[])}
          let uses ← if t.params.isEmpty then pure [(path,library,direct)]
            else instances cetta roots cache (root / "../examples") path src t
          if uses.isEmpty then throwError "no supplied application of {src.name}.{t.name}"
          for (ownerPath,deps,data) in uses do
            let label := if t.params.isEmpty then s!"{file}/{t.name}"
              else s!"{file}/{t.name}@{data.name}"
            let accepted ← inspectApplication audit (← cache.get) ownerPath label deps data interfaces
            ok := ok && accepted
      if ok then passed := passed+1
    catch err =>
      let detail := safe (← err.toMessageData.toString)
      log s!"{file}\treader\t{detail}"
  if let some out := records then out.flush
  log s!"readers\t{agreed}\t{total}"
  log s!"elaborated\t{passed}\t{total}"
  if audit.isSome then
    let tally ← state.get
    log s!"indexed-entries\t{tally.indexed}"
    log s!"family-positions\t{families}"
    log s!"inference-positions\t{tally.checkedInferences}\t{tally.inferences}"
    log s!"programs\t{tally.covered}\t{tally.programs}"
    log s!"sites\t{tally.typed}\t{tally.rules}\t{tally.ports}"
    log s!"laws\t{tally.checkedLaws}\t{tally.laws}\t{tally.orientations}\t{tally.lawGuards}"
    log s!"readings\t{tally.ruleReadings}\t{tally.lawReadings}"
    log s!"formation-laws\t{tally.promoted}"
    logCounts "law-mode" tally.lawModes tally.lawGuards
    logCounts "site-mode" tally.siteModes tally.typed
    logCounts "port-mode" tally.portModes tally.ports
    if mode = "strict" && tally.checkedInferences ≠ tally.inferences then
      throwError "an inference lacks a checked formation"
    if mode = "strict" && tally.programs = 0 && families = 0 && tally.inferences = 0 && tally.indexed = 0 then
      throwError "the selection contains no formed rewrite, equation or inference"
    if mode = "strict" && (tally.typed ≠ tally.rules ||
        tally.checkedLaws ≠ tally.laws || tally.covered ≠ tally.programs) then
      throwError "a rewrite or equation lacks a checked formation"
  unless total > 0 && agreed = total do throwError "not all selected source readers agree"
  unless passed = total do throwError "source readers agree but some entries failed elaboration"

#eval check

end CheckModuleSources
