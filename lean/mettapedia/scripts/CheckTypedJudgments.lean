import Mettapedia.Validation.GSLT.ClosedApplications
import Mettapedia.Validation.GSLT.ApplicationRoles
import Mettapedia.Validation.GSLT.SortExports
import Mettapedia.Validation.GSLT.TypedPaths
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality
import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationAgreement
import Mettapedia.Validation.GSLT.DependentMovementChoices
import Mettapedia.Validation.GSLT.DependentOrder
import Mettapedia.Validation.GSLT.DisplayScopes
import Mettapedia.Validation.GSLT.ScopedFreshness
import Mettapedia.Validation.GSLT.SharedVocabularies
import Mettapedia.Validation.GSLT.CollectionJudgments
import Mettapedia.Validation.GSLT.FormationProfileTransport
import Mettapedia.Validation.GSLT.FormationProfileExclusion
import Mettapedia.Validation.GSLT.FormationProfileScopes
import Mettapedia.Validation.GSLT.FormationProfileApplication
import Mettapedia.Validation.GSLT.MixedReplacements
import Mettapedia.Validation.GSLT.OverlappingDeclarations
import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
import Mettapedia.Tools.Formats.GSLT.ModuleTree

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
The test compares both readers, then reconstructs every ordinary
inference with its local variables and hypotheses. Each altered
conclusion has an additional argument and should be refused.
TYPED_JUDGMENT_GROUP can select library, applications, dependent, members, mixed, profiles, selections, roles, freshness or owners.
-/

set_option autoImplicit false

namespace CheckTypedJudgments

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open ModuleGrammar (Files)
open ModuleGrammar.Proofs (Authored)
open Lean.Elab.Command

unsafe def file (root : System.FilePath) (name : String) : CommandElabM Authored := do
  let path : System.FilePath := System.FilePath.mk "../../metta/gslt/module" / (name ++ ".module")
  let tree ← CheckJudgmentSources.readTree root path
  let command ← Judgments.Commands.readJudgmentText (← IO.FS.readFile path)
  let parsed ← Lean.ofExcept (Owned.read tree)
  unless command = (parsed.document.presentation,Owned.grouped parsed) do
    throwError "different syntax or judgments for {name}"
  return parsed

/-- The application selects the ordered imports and blocks. A
neighboring theory contributes no rules unless it occurs in the
selected theory expression. -/
def inspect (name : String) (m : Authored) (dependencies : List (String × Authored) := []) : IO Unit := do
  let files : Files Authored := ⟨dependencies,m⟩
  let some assembled := ModuleGrammar.Proofs.select files
    | throw (IO.userError s!"failed theory application of {name}")
  let blocks := assembled.family.contents
  let l := assembled.entry.language
  let read := assembled.typed
  let d := read.context.signature
  let mut premises := 0
  let mut binders := 0
  let mut assumptions := 0
  let mut failures := 0
  let mut changed := 0
  let originals := blocks.flatMap Judgments.Blocks.inferences
  unless originals.map (·.name) = d.rules.map (·.body.label) do
    throw (IO.userError "inference order changed")
  for r in d.rules do
    let label := r.body.label
    match ParametricSource.elaborate d r.body with
    | .error msg =>
      IO.println s!"refused\t{name}\t{label}\t{msg}"
      failures := failures+1
    | .ok ⟨sorts,intrinsic⟩ =>
      let _ ← IO.ofExcept (SortEvidence.ruleGroups d r)
      let .judgment j := r.body.goal | throw (IO.userError "missing judgment")
      let extra ← match j.args with
        | arg :: _ => pure arg
        | [] => do
          let some ctor := l.terms.find? (·.params.isEmpty)
            | throw (IO.userError "the nullary control needs a ground term")
          pure (.apply ctor.label [])
      let bad := {r.body with goal := .judgment {j with args := j.args ++ [extra]}}
      let .error _ := ParametricSource.elaborate d bad
        | throw (IO.userError s!"{name}/{label} accepted an extra argument")
      changed := changed+1
      let code := ParametricSource.inference (ParametricSource.atSorts d r.body sorts) intrinsic
      premises := premises + code.premises.length
      for p in code.premises do
        binders := binders + p.binders.length
        assumptions := assumptions + p.hypotheses.length
  if failures ≠ 0 then throw (IO.userError s!"{name} had {failures} failed formations")
  if ok : ParametricSource.scopedAdmitted d then
    let family := ParametricSource.scopedFamily d ok
    let presentation := family.instances Empty
    let mut compiled := 0
    for i in List.finRange d.rules.length do
      if h : (d.rules.get i).names = [] then
        let absent : Parameter (d.rules.get i).names → Ty (ParametricDecode.heads read.context.families) Empty :=
          fun ⟨_,member⟩ => by
            rw [h] at member
            exact False.elim (List.not_mem_nil member)
        let out := (presentation.ruleAt ⟨i,absent⟩ []).compile.body
        let specs := (family.rule i).premises.map (fun p => (p.binders.length,p.hypotheses.length))
        let actual := out.read.map (fun p => (p.context.length,p.head.1.length))
        unless actual = specs && out.produce.length = 1 do
          throw (IO.userError s!"the compiled scope changed at {(d.rules.get i).body.label}")
        compiled := compiled + out.read.length
      else throw (IO.userError "an ordinary declaration gained a sort variable")
    unless compiled = premises && d.rules.length = originals.length do
      throw (IO.userError "the compiled program changed its premise counts")
    IO.println s!"{name}\t{d.rules.length}\t{premises}\t{binders}\t{assumptions}\t{changed}"
  else throw (IO.userError s!"{name} is missing a hypothetical inference")

unsafe def library (root : System.FilePath) : CommandElabM Unit := do
  for name in ["OpenTheory","ProofReconstruction"] do
    inspect name (← file root name)
  let core ← file root "LeanLogic"
  inspect "LeanLogic.Extended" (core.select ["Extended"])
  inspect "LeanLogicFixtures" (← file root "LeanLogicFixtures") [("LeanLogic.module",core)]

open Mettapedia.Validation.GSLT

def applications (root : System.FilePath) : IO Unit := do
  let base := root / "tests" / "tcalc"
  let names : List String := [
    "argument_maps.module","collection_replacement.module","equation_images.module",
    "formation_equations.module","guarded_equations.module","guarded_images.module",
    "hypothetical_conversion.module","judgment_apartness.module","judgment_assumptions.module",
    "judgment_collections.module","judgment_search.module","judgment_telescopes.module",
    "logical_framework/dependent.module","proof_graph.module","theory_maps.module"]
  let files ← names.mapM fun name => do
    return (name,← CheckJudgmentSources.readTree root (base / System.FilePath.mk name))
  let mut t : ClosedApplications.Totals := {}
  for (name,tree) in files do
    t ← IO.ofExcept ((ClosedApplications.inspect t name tree).mapError fun msg => s!"{name} {msg}")
  unless t.refused == ["judgment_telescopes.module/WrongIndex"] do
    throw <| IO.userError s!"unexpected refutations {t.refused}"
  unless t.unread.map (·.1) == ["judgment_telescopes.module/CrossedSorts"] do
    throw <| IO.userError s!"unexpected sources without a reading {t.unread}"
  IO.println s!"{t.ordinary} ordinary applications, {t.heads} judgment heads"
  IO.println s!"{t.steps} rewrites, {t.equations} equations, {t.inferences} inferences"
  IO.println s!"{t.indexed} dependent applications, {t.indexedHeads} heads, {t.indexedInferences} inferences"
  IO.println s!"Rigid index refutations {t.refused}"
  let some images := files.lookup "guarded_images.module" | throw <| IO.userError "missing equations"
  let some graph := files.lookup "proof_graph.module" | throw <| IO.userError "missing graph"
  let tests ← IO.ofExcept (MovementProofs.both images graph)
  IO.println s!"{tests} checks on typed paths, equations and renamed declarations"

open CheckJudgmentSources (readText)

unsafe def bothSignatures (root : System.FilePath) (text : String) :
    CommandElabM Mettapedia.Languages.MeTTa.OSLFCore.Atom := do
  let tree ← readText root text
  let syntaxTree ← ParametricCommands.readSyntax text "application"
  let file ← ParametricCommands.readSource syntaxTree
  let entry ← Lean.ofExcept (ParametricDeclarations.assemble file)
  let actions ← Lean.ofExcept (ParametricAssembly.spellTree tree)
  unless entry = actions do throwError "the command and chart changed the source origins or lexical actions"
  match ParametricAssembly.read [] tree, ParametricDeclarations.read [] entry with
  | .ok grammar, .ok command =>
    unless grammar.target == command.target && grammar.declarations = command.declarations do
      throwError "the command and chart changed the sort telescope"
  | .error first, .error second =>
    unless first == second do throwError "the declaration readers gave different reasons for refusal"
  | _, _ => throwError "the command and chart disagreed about the sort declarations"
  return tree

private def paths {A : Type} : ParametricDecode.Hypothesis A → Nat
  | .proving .path .. => 1
  | .each _ _ p => paths p
  | .fresh _ _ ps | .assuming _ ps => (ps.map paths).sum
  | _ => 0

/-- Select the actual theory in a file with other applications. A
conditional equation, member or opened binder can each use a path. -/
unsafe def pathScopes (root : System.FilePath) : CommandElabM Unit := do
  let read := fun name => IO.FS.readFile (root / "tests" / "tcalc" / name)
  let images ← read "guarded_images.module"
  let _ ← Lean.ofExcept (TypedPaths.confirm (← readText root images))
  let graph ← read "proof_graph.module"
  let scopeText ← read "sort_scope.module"
  let examples := [
    (images.replace "theory Source()" "theory TypedPaths()",6,4),
    (graph.replace "theory Source()" "theory Target()",5,2),
    (scopeText.replace "scopedStep" "scopedPath",6,1),
    (scopeText.replace "| (Id x) ~> x" "| (Id x) ~>* x",6,1),
    (scopeText.replace "(Good x) ~> Yes" "(Good x) ~>* Yes",6,1)]
  for (text,count,expected) in examples do
    let tree ← bothSignatures root text
    let read ← Lean.ofExcept (ParametricAssembly.read [] tree)
    let rs := read.declarations.signature.rules
    unless rs.length == count && (rs.map fun r => (r.body.hypotheses.map paths).sum).sum == expected do
      throwError "a path premise or an authored rule was lost"
  let source := fun rule : String =>
    "Module Captured { Theory Tasks() { Types { Name; Term; Box(A); } " ++
    "Terms { Lam . ^x.p:[Name -> Term] |- \"lam\" p : Term; " ++
    "Wrap . p:Term, n:Name |- \"app\" p n : Term; Out. |- \"out\" : Term; } " ++
    "Judgments { Seen(Term); } " ++ rule ++ " } theory Tasks() }"
  let condition := fun arg : String => source ("Rewrites { Step . p:Term,n:Name | Seen(" ++ arg ++
    ") |- \"Wrap\"(\"Lam\"(^x.p),n) ~> \"Out\"(); }")
  let tree ← bothSignatures root (condition "(subst p n)")
  let _ ← Lean.ofExcept (ParametricAssembly.read [] tree)
  for text in [condition "?p[n]",
      source "Inferences { Step . p:Term,n:Name | fresh z:Term in {Seen(?p[n])} |- Seen(p); }",
      source "Inferences { Step . p:Term,n:Name |- Seen(?p[n]); }"] do
    let tree ← readText root text
    let syntaxTree ← ParametricCommands.readSyntax text "formal"
    let .error why := ParametricAssembly.read [] tree
      | throwError "an explicit application was read as an opening"
    let refused ← try
      let _ ← ParametricCommands.readSource syntaxTree
      pure false
    catch err => pure ((← err.toMessageData.toString).contains why)
    unless refused && why.contains "requires an arrow sort" do
      throwError "the declaration readers disagree on the required arrow"
  IO.println "Both declaration readers agreed on scoped paths and the distinction between openings and formal calls"

unsafe def roles (root : System.FilePath) : CommandElabM Unit := do
  let original ← IO.FS.readFile (root / "tests" / "tcalc" / "application_roles.module")
  let mut count := 0
  for name in ApplicationRoles.names do
    let text := ((original.replace "$eval" name).replace "^a." "^renamed.").replace "?f[a]" "?f[renamed]"
    let tree ← readText root text
    count := count + (← IO.ofExcept (ApplicationRoles.replay name ⟨[],tree⟩))
  let base ← readText root (original.replace "$eval" "Pair")
  let image ← readText root ApplicationRoles.throughImport
  count := count + (← IO.ofExcept (ApplicationRoles.replay "$$eval" ⟨[("Base.module",base)],image⟩))
  for (label,text,keep) in ApplicationRoles.nestedForms do
    let tree ← readText root text
    count := count + (← IO.ofExcept (ApplicationRoles.nested label keep tree))
  let invalid ← readText root ApplicationRoles.wrongArgument
  IO.ofExcept (ApplicationRoles.wrongSort invalid)
  for text in ApplicationRoles.unboundForms do
    let tree ← readText root text
    if (ModuleGrammar.Reader.ordinary .nominal ⟨[],tree⟩).isSome then
      throwError "an unsupplied body or nonfunction was applied"
  IO.println s!"Application roles passed {count} checks and all malformed application controls"
  for (text,exposed) in SortExports.positive do
    IO.ofExcept (SortExports.accept exposed (← bothSignatures root text))
  for text in SortExports.laws do
    IO.ofExcept (SortExports.accept false (← bothSignatures root text))
  for text in SortExports.malformed do
    IO.ofExcept (SortExports.reject (← bothSignatures root text))
  for text in SortExports.conflicting do
    if (ParametricAssembly.read [] (← bothSignatures root text)).isOk then
      throwError "the export used an absent source or a duplicate target"
  IO.println "Both declaration readers agreed on 19 application, equation and export controls"
  pathScopes root

def order (root : System.FilePath) : IO Unit := do
  let moduleTree ← readText root DependentOrder.text
  let direct ← IO.ofExcept (DependentOrder.inspect ⟨[],moduleTree⟩)
  for (label,src) in DependentOrder.altered do
    let bad ← readText root src
    unless DependentOrder.refused ⟨[],bad⟩ do
      throw <| IO.userError s!"ill-formed constructor replacement admitted at {label}"
  let chart ← IO.ofExcept DependentOrder.chart
  IO.println s!"Reordered constructors passed {direct} checks from CeTTa syntax and {chart} from the Lean chart, with {DependentOrder.altered.length} malformed declarations refused"

def members (root : System.FilePath) : IO Unit := do
  let tree ← readText root IndexedMembers.text
  let direct ← IO.ofExcept (IndexedMembers.inspect ⟨[],tree⟩)
  let chart ← IO.ofExcept IndexedMembers.chart
  let mut total := 0
  for (program,order) in IndexedMembers.examples do
    let tree ← readText root program
    total := total + (← IO.ofExcept (IndexedMembers.inspect ⟨[],tree⟩ order))
  for (program,names) in IndexedMembers.edits do
    let tree ← readText root program
    total := total + (← IO.ofExcept (IndexedMembers.inspect ⟨[],tree⟩ (names := names)))
  for program in IndexedMembers.independent do
    let tree ← readText root program
    let .error reason := Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards.read ⟨[],tree⟩
      | throw <| IO.userError "the joined arms allocated independent copies of one sort"
    unless reason == "incompatible object declarations in a joint theory" do
      throw <| IO.userError s!"unexpected refusal of the two independent theories, {reason}"
  for (program,expected) in SharedVocabularies.tests, i in [0:SharedVocabularies.tests.length] do
    let tree ← readText root program
    IO.ofExcept ((SharedVocabularies.inspect ⟨[],tree⟩ expected).mapError fun msg =>
      s!"joint declaration {i} failed, {msg}")
  IO.println s!"{SharedVocabularies.tests.length} shared declaration and lexical scope checks"
  IO.println s!"Indexed member proofs passed {direct} checks from CeTTa syntax and {chart} from the Lean chart"
  IO.println s!"Shared arguments passed {total} additional checks, with {IndexedMembers.independent.length} colliding applications refused"

def profiles (root : System.FilePath) : IO Unit := do
  let base := root / "tests" / "tcalc"
  let key := "logical_framework/dependent.module"
  let parent := base / System.FilePath.mk key
  let moduleFile := base / "formation_profiles.module"
  let library ← CheckJudgmentSources.readTree root parent
  let entry ← CheckJudgmentSources.readTree root moduleFile
  let verify : Files Mettapedia.Languages.MeTTa.OSLFCore.Atom → IO Nat := fun files => do
    let n ← IO.ofExcept (FormationProfiles.inspect files)
    IO.ofExcept (FormationProfiles.Inversion.inspect files)
    let m ← IO.ofExcept (FormationProfiles.Applications.inspect files)
    return n + m
  let count ← verify ⟨[(key,library)],entry⟩
  let shadow ← readText root FormationProfiles.Scopes.shadow
  unless ← IO.ofExcept (FormationProfiles.Scopes.inspect ⟨[],shadow⟩) do
    throw (IO.userError "the object operation captured the generated universe")
  let some reader := ModuleGrammar.Notation.moduleReader | throw (IO.userError "missing module grammar")
  let source : Files String := ⟨[(key,← IO.FS.readFile parent)],← IO.FS.readFile moduleFile⟩
  let some trees := reader.packed source 32768 some
    | throw (IO.userError "incomplete chart for the logical framework profiles")
  if trees.isEmpty then throw (IO.userError "no parse of the logical framework profiles")
  for (_,files) in trees do
    let n ← verify files
    unless n == count do throw (IO.userError "different numbers of formation checks")
  IO.println s!"LF, polymorphism and CoC passed {count} checks from CeTTa syntax and each of {trees.length} chart readings"

def mixed (root : System.FilePath) : IO Unit := do
  let mut count := 0
  for (program,test) in CollectionJudgments.cases, i in [0:CollectionJudgments.cases.length] do
    let tree ← readText root program
    count := count + (← IO.ofExcept ((CollectionJudgments.inspect test ⟨[],tree⟩).mapError fun msg =>
      s!"mixed case {i} failed: {msg}"))
  let chart ← IO.ofExcept ((CollectionJudgments.chart CollectionJudgments.crossed CollectionJudgments.applies).mapError fun msg =>
    s!"crossed chart failed: {msg}")
  let depChart ← IO.ofExcept
    ((CollectionJudgments.chart CollectionJudgments.dependentCollectionSource
      CollectionJudgments.dependentCollectionChecks).mapError fun msg =>
      s!"dependentCollection chart failed: {msg}")
  IO.println s!"Mixed judgment proofs passed {count} checks from CeTTa syntax, {chart} on the joined Lean chart, and {depChart} on the dependent collection Lean chart"

def dependent (root : System.FilePath) : IO Unit := do
  order root
  let doc ← readText root DependentMovement.text
  let n ← IO.ofExcept (DependentMovement.inspect ⟨[],doc⟩)
  let a ← IO.ofExcept (DependentMovementChoices.inspect ⟨[],doc⟩)
  let (m,b) ← IO.ofExcept DependentMovementChoices.charts
  let summary ← IO.ofExcept (ClosedApplications.inspect {} "IndexedRoutes" doc)
  unless summary.indexed == 2 && summary.indexedSteps == 3 &&
      summary.indexedEquations == 1 && summary.indexedInferences == 3 &&
      summary.refused == ["IndexedRoutes/Bad"] && summary.unread.isEmpty do
    throw <| IO.userError "the chosen application lost a declaration or a refusal"
  IO.println s!"Dependent movements passed {n} checks from CeTTa syntax and {m} from the Lean chart"
  IO.println s!"Finite tables passed {a} and {b} checks, including stage formation at the parser"

def selections (root : System.FilePath) : IO Unit := do
  for reverseOrder in [false,true] do
    let tree ← readText root (DisplayScopes.source reverseOrder)
    let named ← IO.ofExcept (DisplayScopes.parsed reverseOrder ⟨[],tree⟩)
    let packed ← IO.ofExcept (DisplayScopes.chart reverseOrder)
    let order := if reverseOrder then "B A" else "A B"
    IO.println s!"DisplayScopes {order} passed {named} checks from CeTTa syntax and {packed} from the Lean chart"
  let arity ← readText root MixedReplacements.text
  let before ← IO.ofExcept (MixedReplacements.inspect ⟨[],arity⟩)
  let after ← IO.ofExcept MixedReplacements.verify
  let shadow ← readText root MixedReplacements.binderText
  let direct ← IO.ofExcept (MixedReplacements.binder ⟨[],shadow⟩)
  let chart ← IO.ofExcept MixedReplacements.binderChart
  let tree ← readText root OverlappingVisits.first
  let options ← IO.ofExcept (OverlappingDeclarations.inspect ⟨[],tree⟩)
  let readings ← IO.ofExcept OverlappingDeclarations.verify
  IO.println s!"Replacement checks passed {before} from CeTTa syntax and {after} from the Lean chart"
  IO.println s!"Lexical binding checks passed {direct} and {chart} positions"
  IO.println s!"Simultaneous collection readings reached {options} and {readings} alternatives"

def freshness (root : System.FilePath) : IO Unit := do
  let file := root / "tests" / "tcalc" / "freshness_scopes.module"
  let direct ← CheckJudgmentSources.readTree root file
  let a ← IO.ofExcept (ScopedFreshness.inspect ⟨[],direct⟩)
  let b ← IO.ofExcept (ScopedFreshness.chart (← IO.FS.readFile file))
  IO.println s!"Freshness under shadowing passed {a} checks from CeTTa syntax and {b} from the Lean chart"

unsafe def check : CommandElabM Unit := do
  let some rootDir ← IO.getEnv "CETTA_ROOT" | throwError "set CETTA_ROOT"
  let root ← IO.FS.realPath rootDir
  let sectionName := (← IO.getEnv "TYPED_JUDGMENT_GROUP").getD "all"
  unless ["all","library","applications","dependent","members","mixed","profiles","selections","roles","freshness","owners"].contains sectionName do
    throwError "choose all, library, applications, dependent, members, mixed, profiles, selections, roles, freshness or owners"
  if sectionName == "all" || sectionName == "library" then library root
  if sectionName == "all" || sectionName == "applications" then applications root
  if sectionName == "all" || sectionName == "dependent" then dependent root
  if ["all","dependent","members"].contains sectionName then members root
  if ["all","mixed"].contains sectionName then mixed root
  if ["all","profiles"].contains sectionName then profiles root
  if sectionName == "all" || sectionName == "selections" then selections root
  if sectionName == "all" || sectionName == "roles" then roles root
  if sectionName == "all" || sectionName == "freshness" then freshness root
  if sectionName == "all" || sectionName == "owners" then
    let n ← IO.ofExcept DeclarationChoices.verify
    IO.println s!"{n} checks on source owners and lexical replacements"

#eval check

end CheckTypedJudgments
