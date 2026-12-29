import Mettapedia.Tools.Formats.GSLT.SourceFiles
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.LanguageDef.ModuleSource.SuppliedNotation
import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceDiagnostics

/-! Source formation, binding and shared-import controls for authored modules. -/
set_option autoImplicit false

open Mettapedia.Tools.Formats.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SourceFiles (sourceFiles)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open DependentJudgments

private def openingControls (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => SourceInstallation.install r input pick p (.symbol "relations")
  let rewritten := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom)
      (text : String) => do
    if text == input.main then throw (IO.userError "the mutation did not change the fixture")
    let changed ← CheckJudgmentSources.readText root text
    IO.ofExcept (read {input with main := text} {raw with main := changed})
  let fixtures := root / "tests/tcalc"
  let (input,docs) ← sourceFiles root (fixtures / "modules/gslt/GuardedPermutingRule.module")
  let installation ← IO.ofExcept (read input docs)
  let exchange ← IO.ofExcept (installation none)
  let [site] := exchange.program.source.sites | throw (IO.userError "one exchange expected")
  let .movement row := site.statement | throw (IO.userError "one movement expected")
  let [.call ⟨"Allowed",[.fvar "k"]⟩] := row.premises
    | throw (IO.userError "the exchange lost its guard")
  let nested := fun (label : String) (fields : List Pattern) (x y : String) (i j : Nat) =>
    Pattern.apply label (fields ++ [.apply "Nu" [.lambda (some x) (.apply "Nu"
      [.lambda (some y) (.apply Pattern.evalHead [.fvar "p",.bvar i,.bvar j])])]])
  unless row.left == nested "Start" [.fvar "k"] "x" "y" 0 1 &&
      row.right == nested "Result" [] "y" "x" 1 0 do
    throw (IO.userError "the exchange did not transport its binder arguments")
  let wrong ← rewritten input docs (input.main.replace "Exchange\" . p:Proc" "Exchange\" . p:Name")
  if (wrong none).isOk then throw (IO.userError "a changed body sort passed")
  let (input,docs) ← sourceFiles root (fixtures / "freshness_scopes.module")
  let scopes ← IO.ofExcept (read input docs)
  for name in ["Lexical","Literals","Exchange"] do
    let _ ← IO.ofExcept (scopes (some name))
  for name in ["LostName","Contradiction"] do
    if (scopes (some name)).isOk then throw (IO.userError s!"{name} passed")
  let mixed := input.main.replace "Renamed . p:Term | A # p" "Renamed . p:Term | A # p, \"A\"() ~> \"B\"()"
  let wrong ← rewritten input docs mixed
  if (wrong (some "LostName")).isOk then throw (IO.userError "a second premise evaded a local exclusion")
  let fixed ← rewritten input docs (mixed.replace "^C.p" "^B.p")
  let corrected ← IO.ofExcept (fixed (some "LostName"))
  unless corrected.program.source.sites.any fun s => match s.statement with
    | .movement m => m.label == "Renamed" && m.premises.length == 1
    | _ => false do throw (IO.userError "the remaining step was lost")
  let (input,docs) ← sourceFiles root (fixtures / "freshness_premises.module")
  let check ← IO.ofExcept (read input docs)
  let plan := (← IO.ofExcept (check none)).program.root
  let word := Atom.grounded (.string "a")
  let name := fun t => Atom.expression [.expression [.symbol "Free",.grounded (.string t)],word]
  let (_,u) ← IO.ofExcept (SourceOperands.value plan 0 [] (name "Name"))
  let (_,v) ← IO.ofExcept (SourceOperands.value plan 0 [] (name "Term"))
  if u == v then throw (IO.userError "a literal lost its sort")
  for raw in [Motion.nominalHead "Name" "a",remainderHead,"$$b1/X"] do
    if (SourceOperands.value plan 0 [] (.expression [.grounded (.string raw)])).isOk then
      throw (IO.userError "a private constructor escaped through a displayed string")
  let (input,docs) ← sourceFiles root (fixtures / "modules/gslt/AllOk.module")
  let scopedEntry ← IO.ofExcept (read input docs)
  let enabled ← IO.ofExcept (scopedEntry (some "Scoped"))
  unless enabled.program.source.sites.any fun s => match s.statement with
    | .movement m => m.label == "AllUnder" && match m.premises with
      | [.fresh slot (.base "Term") [.each "L" "x" _]] => slot == scopeSlot 0
      | _ => false
    | _ => false do throw (IO.userError "a quantified operand lost its binder-local collection")
  if (scopedEntry none).isOk then throw (IO.userError "a dangling index passed")
  let roots ← ["../../metta/gslt/module","../../metta/gslt/examples"].mapM IO.FS.realPath
  let (input,docs) ← sourceFiles root (fixtures / "indexed_append.module") roots
  let checked ← IO.ofExcept (read input docs)
  for pick in [none,some "Typed",some "Converted"] do
    let _ ← IO.ofExcept (checked pick)
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let app ← IO.ofExcept (IndexedApplications.ordinary r input none p (.symbol "relations"))
  let supplied := IndexedApplications.discharge app "IndexedOperationInterfaces.module"
  let _ ← IO.ofExcept (supplied (some "NatVectors"))
  if (supplied (some "WrongVectors")).isOk then throw (IO.userError "wrong result index supplied")
  let wrong ← rewritten input docs (input.main.replace "Signatures.NatVectors()" "Signatures.WrongVectors()")
  if (wrong none).isOk then throw (IO.userError "the wrong append operation was admitted")
  let (input,docs) ← sourceFiles root (fixtures / "indexed_folds.module") roots
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let annotated := fun name =>
    IndexedApplications.install r input (some name) p (.symbol "relations") IndexedSource.Notation.folds
  for (name,interfaceName) in [("Search","SearchTrees"),("VectorTree","VectorTrees")] do
    let a ← IO.ofExcept (annotated name)
    let _ ← IO.ofExcept (IndexedApplications.discharge a.submission
      "IndexedOperationInterfaces.module" (some interfaceName))
  if (annotated "WrongIndex").isOk then throw (IO.userError "the wrong vector length passed")
  if (SourceInstallation.install r input (some "Search") p (.symbol "relations")).isOk then
    throw (IO.userError "an external operation was supplied without its notation")
  let changed := input.main.replace "Delay x" "Postpone x"
  let raw ← CheckJudgmentSources.readText root changed
  let supplied := {input with main := changed}
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r supplied {docs with main := raw})
  let some defs ← IO.ofExcept (SourceFiles.readNotation r#"((definition "Postpone" ("v") "^u.v"))"#)
    | throw (IO.userError "missing supplied abstraction")
  let _ ← IO.ofExcept (IndexedApplications.install r supplied (some "Notation") p (.symbol "relations") defs)
  for body in ["^v.v","^u.missing"] do
    let bad := r#"((definition "Postpone" ("v") ""# ++ body ++ r#""))"#
    if (SourceFiles.readNotation bad).isOk then throw (IO.userError "a formal changed its scope")
  IO.println "Binder permutations, literal freshness, scoped members and indexed applications checked"


private def boundaryControls (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => SourceInstallation.install r input pick p (.symbol "relations")
  let judged := fun text => do
    let raw ← CheckJudgmentSources.readText root text
    let (_,docs) ← IO.ofExcept (ContextualInputs.Guided.check r ⟨[],text⟩ ⟨[],raw⟩)
    pure docs.main
  let tree ← judged r#"Module GuardedJoin {
    Theory Base() {
      Types { T; }
      Terms {
        A . |- "a" : T;
        B . |- "b" : T;
        Pair . u:T, v:T |- "pair" u v : T;
        Box . ^v.p:[T -> T] |- "box" p : T;
      }
    }
    Theory Good() {
      Base()
      Rewrites { Keep . p:T | A # p |- "Box"(^A."Box"(^B.p)) ~> "Box"(^B.p); }
    }
    Theory Bad() {
      Base()
      Rewrites { Lost . p:T | A # p |- "Box"(^A."Box"(^B.p)) ~> "Box"(^C.p); }
    }
    Theory Clash() {
      Base()
      Rewrites { Free . p:T | A # "Pair"(p,A) |- "Box"(^A."Box"(^B.p)) ~> "Box"(^B.p); }
    }
    theory Good()
  }"#
  let joined := fun pick => IndCompiler.Contextual.Joined.select [] tree (some pick)
  let v ← IO.ofExcept (joined "Good")
  let _ ← IO.ofExcept (IndCompiler.Contextual.compile v [] Motion.Binders.advise)
  if (joined "Bad").isOk || (joined "Clash").isOk then
    throw (IO.userError "the joined reader accepted a local exclusion with a lost or free name")
  let family ← judged r#"Module VariadicGuards {
    Theory Base() {
      Types { T; }
      Terms { A . |- "a" : T; B . |- "b" : T; C . |- "c" : T; }
      Judgments { received(T* -> T); }
      Inferences { Good . |- received(^[a,b].a); }
    }
    Theory Clashing() {
      Base()
      Rewrites { Pick : "A" ~> "B"; Pick : "A" ~> "C"; }
    }
    theory Base()
  }"#
  let _ ← IO.ofExcept (Variadic.select [] family (some "Base") [])
  if (Variadic.select [] family (some "Clashing") []).isOk then
    throw (IO.userError "the variadic reader accepted two different declarations in one slot")
  let text := r#"Module Spelling {
    Theory Main() {
      Types { T; }
      Terms {
        "$$remainder" . |- "r" : T;
        "$$slot0" . |- "s" : T;
        "$$eval" . |- "e" : T;
      }
      Rewrites { Visit : "$$remainder"() ~> "$$slot0"(); Choose : "$$slot0"() ~> "$$eval"(); }
    }
    theory Main()
  }"#
  let raw ← CheckJudgmentSources.readText root text
  let ready ← IO.ofExcept (read ⟨[],text⟩ ⟨[],raw⟩)
  let t := (← IO.ofExcept (ready none)).program.root
  for x in [remainderHead,scopeSlot 0,Pattern.evalHead] do
    let some _ := constructor t.entry (Pattern.literalHead x)
      | throw (IO.userError "a quoted constructor was lost")
    if (constructor t.entry x).isSome then throw (IO.userError "internal spelling used as a constructor")
    let readHead := fun label => SourceOperands.value t 0 [] (.expression [.grounded (.string label)])
    let (actual,_) ← IO.ofExcept (readHead x)
    unless actual == Pattern.apply (Pattern.literalHead x) [] do
      throw (IO.userError "the displayed head changed its declaration")
    if (readHead (Pattern.literalHead x)).isOk then
      throw (IO.userError "a quoted label accessed an internal head")
  let file ← IO.FS.realPath "../../metta/gslt/examples/FormationAlternatives.module"
  let (input,docs) ← sourceFiles root file
  let plans ← IO.ofExcept (read input docs)
  for (pick,expected) in [("Values",[0,1]),("Arrows",[0,1]),("Projections",[0,1,0,1])] do
    let plan ← IO.ofExcept (plans (some pick))
    unless plan.program.source.sites.map (·.origin.reading) == expected do
      throw (IO.userError s!"{pick} has different projection choices")
  let file ← IO.FS.realPath "../../metta/gslt/module/DatalogIRLookup.module"
  let (input,docs) ← sourceFiles root file
  let plans ← IO.ofExcept (read input docs)
  let t := (← IO.ofExcept (plans none)).program.root
  unless (SourceOperands.carrier t "LookupFact").isSome &&
      (SourceOperands.carrier t "Program").isNone do
    throw (IO.userError "the source collection representation changed")
  IO.println "Joined freshness, variadic collisions, private spellings, projection choices and bare collections checked"


/-- Some early refusals simply report that a clause cannot be formed.
Check the conflicting syntax or telescope independently in those cases. -/
private def refusalSites (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let clashes : List (String × Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Clash) :=
    [("refused_inductives",.repeated "Bad" "f"),("refused_inductive_shadowing",.shadow "Cons" "Zero")]
  for (file,issue) in clashes do
    let path := root / "tests/tcalc/modules/gslt" / (file ++ ".module")
    let (source,raw) ← sourceFiles root path
    let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check r source raw)
    let data ← IO.ofExcept (LbnfDecode.decode docs.main)
    unless issue.directEntry data do throw (IO.userError s!"missing telescope failure in {file}")
    if (SourceInstallation.install r source none p (.symbol "relations")).isOk then
      throw (IO.userError s!"malformed telescope installed at {file}")
  for (file,label) in [("AllOk","BoundOk"),("Chains","Opaque"),
      ("refused_equation_untyped","Loose"),("refused_exports","Open"),
      ("refused_ill_sorted","Swap"),("refused_rewrite_binder_sort","Exchange")] do
    let path := root / "tests/tcalc/modules/gslt" / (file ++ ".module")
    let (source,raw) ← sourceFiles root path
    let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check r source raw)
    if (SourceInstallation.install r source none p (.symbol "relations")).isOk then
      throw (IO.userError s!"{file} unexpectedly installed")
    let src ← IO.ofExcept (Motion.writtenSites docs.library docs.main none)
    let some site := src.sites.find? (fun s => s.statement.name == label)
      | throw (IO.userError s!"missing {label}")
    let some m := IndCompiler.Contextual.Ordinary.ordinary site
      | throw (IO.userError "expected an ordinary movement")
    let l := IndCompiler.Contextual.Ordinary.grammar src site.afterObjects
    let checked := CheckedBindingRead.namedRow (IndCompiler.Contextual.Ordinary.direction m) [] l
      (IndCompiler.Contextual.Ordinary.asRule m)
    let explains : Bool ← match label with
      | "BoundOk" | "Loose" => pure (!m.left.isWellScoped)
      | "Opaque" => pure <| match m.right with
        | .apply f [.fvar x,_] => f == Pattern.evalHead && m.context.lookup x == some (.base "Term")
        | _ => false
      | "Open" => do
        let e ← IO.ofExcept (assemble src.parts (Motion.collections src))
        let some current := e.atPosition (some site.afterObjects)
          | throw (IO.userError "missing export position")
        pure (m.context.lookup "x" == some (.base "Elem") &&
          (types current "Elem").isNone && (types current "Proc").isSome)
      | "Swap" => pure <| match checked with
        | .error (.unsorted _ (.illSorted "y" (.base "B") (.base "A"))) => true
        | _ => false
      | _ => do
        let capture := fun (t : Pattern) => do
          let [a] := Mettapedia.OSLF.MeTTaIL.CoreReduction.bindingSites .left [] t | none
          Mettapedia.OSLF.MeTTaIL.CoreReduction.bindingAt l m.context [] []
            (Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve [] t) a
        let (some a,some b) := (capture m.left,capture m.right)
          | throw (IO.userError "missing binder occurrence")
        let some args := Mettapedia.OSLF.MeTTaIL.CoreReduction.arguments a b.names
          | throw (IO.userError "this control permutes two existing names")
        let assigned := args.mapM fun
          | .bvar i => b.sorts[i]?
          | _ => none
        pure (assigned == some a.sorts.reverse && a.sorts != a.sorts.reverse)
    unless explains do throw (IO.userError s!"the rejection no longer identifies the defect at {label}")
  IO.println "Telescope clashes, loose indices, nonfunction use, stale export and ill-sorted rows checked"


private def guardedSources (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  refusalSites root r
  openingControls root r
  boundaryControls root r
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => SourceInstallation.install r input pick p (.symbol "relations")
  let altered := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom)
      (text : String) (accept : Bool) => do
    unless text != input.main do throw (IO.userError "mutation no longer matches the fixture")
    let changed ← CheckJudgmentSources.readText root text
    let install ← IO.ofExcept (read {input with main := text} {raw with main := changed})
    unless (install none).isOk == accept do throw (IO.userError "unexpected mutated entry verdict")
  let (input,docs) ← sourceFiles root (root / "tests/tcalc/guarded_images.module")
  let install ← IO.ofExcept (read input docs)
  let entry ← IO.ofExcept (install none)
  for t in ["Source","TargetSignature","Target","PathTarget","TypedPaths"] do
    let _ ← IO.ofExcept (install (some t))
  let names := entry.program.source.sites.map (·.statement.name)
  unless names == ["Show","Inspect","Cross","Pick","AuditAll","Beneath"] do
    throw (IO.userError s!"unexpected rule order {names}")
  let ports := entry.program.root.judgments.map fun d =>
    (d.header.name, d.header.fields.map fun a => a.result)
  let t := InductiveSyntax.Term.name "Term"
  unless ports.lookup "Allowed" == some [t] &&
      ports.lookup "Member" == some [.app (.name "HashSet") t, t] do
    throw (IO.userError "the inferred external relation signatures changed")
  unless entry.program.services.isEmpty do
    throw (IO.userError "inferring a premise unexpectedly installed an answer provider")
  let member := "\"Member\"(items,x)"
  altered input docs (input.main.replace member ("\"Allowed\"(items), " ++ member)) false
  let wrapped := input.main.replace "\"}\" : Pool;" "\"}\" : Pool ![wrapped];"
  altered input docs wrapped false
  altered input docs (wrapped.replace "#{...items}" "\"Tray\"(#{...items})") true
  let file ← IO.FS.realPath "../../metta/gslt/examples/JoinedSortParameters.module"
  let (source,trees) ← sourceFiles root file
  let joined ← IO.ofExcept (read source trees)
  let both ← IO.ofExcept (joined none)
  let sites := both.program.source.sites
  unless sites.map (·.statement.name) ==
      ["First","Mirror","Absent","Open","PairSeen","@Extract@2:rewrite","@Extract@3:rewrite"] do
    throw (IO.userError "the shared ancestor or sibling rules changed multiplicity")
  let [left,right] := sites.filter (·.statement.name.startsWith "@Extract@")
    | throw (IO.userError "missing projection")
  if left.origin == right.origin then throw (IO.userError "sibling projections share an origin")
  altered source trees (source.main.replace "Right(x)" "Right(fam.Families())") false
  IO.println "Guarded movements, explicit carriers, shared import and both projections checked"
  let (input,docs) ← sourceFiles root (root / "examples/ActingRewrites.module")
  let install ← IO.ofExcept (read input docs)
  let actual ← IO.ofExcept (install none)
  let expanded := input.main.replace "(a ~> b)" "\"~>\"(a,b)"
  unless expanded != input.main do throw (IO.userError "missing infix rewrite")
  let explicitTree ← CheckJudgmentSources.readText root expanded
  let explicitInstall ← IO.ofExcept (read {input with main := expanded} {docs with main := explicitTree})
  let explicitEntry ← IO.ofExcept (explicitInstall (some "Workshop"))
  let movements := fun (sites : List MovementTelescopes.Site) => sites.filterMap fun site =>
    match site.statement with
    | .movement m => some (site.origin,m)
    | _ => none
  let found := movements actual.program.source.sites
  unless found.any (fun (_,m) => m.label == "Install") &&
      found == movements explicitEntry.program.source.sites do
    throw (IO.userError "infix and explicit rewrites gave different movements")
  altered input docs (input.main.replace "(a ~> b)" "(k ~> b)") false
  altered input docs (input.main.replace "\"~>\" . a:Atom" "\"Deferred\" . a:Atom") false
  IO.println "Rewrite terms, constructor declarations and operand sorts checked"

def main : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  guardedSources (← IO.FS.realPath root)
