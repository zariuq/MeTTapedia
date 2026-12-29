import Mettapedia.Validation.GSLT.AuthoredMotion
import Mettapedia.Validation.GSLT.InferenceReceiptControls
import Mettapedia.Validation.GSLT.TelescopeRecordControls
import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.Validation.GSLT.MovementReceiptControls
import Mettapedia.Validation.GSLT.ContextualMovement
import Mettapedia.Validation.GSLT.MemberRouteInvariantSource
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.GSLT.Compilation.Correctness.Presentations.IndexedApplications
import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceDiagnostics
import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationReceipts
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.Tools.Formats.GSLT.SourceFiles
import Mettapedia.Validation.GSLT.JudgmentAnswers
import Mettapedia.Validation.GSLT.ReceiptGraph
import Mettapedia.Validation.GSLT.MovementParameters

/-!
Run from the Lean package with CETTA_ROOT set to the checkout supplying
the authored examples. Optional arguments select the named cases.
Members replays the emitted movement receipts and certifies the closed
refusal on the same source with the Lean chart. It is included in the default run.
Alternatives matches the issued clauses, then replays scoped and mixed proofs.
Formations checks typed conversion, its images and their shifted ordinals.
Execution compiles and replays paths and judgments under binders, with
negative checks on the scope, intermediate type and provenance.
TwoVisits checks the joint example under two binders with a change of
result sort, an equation before the first firing and an ordered pair.
MixedPaths imports the same typed paths into a binding context. It checks
conversion at the root and inside a premise, including a third binder.
JudgmentModes compares the two parsers and checks the parametric reader
for computed declarations and lexical scope in theory joins.
Computed replays filtered and unfiltered answers for polymorphic steps
and equality, including conversion and heterogeneous endpoints.
InferenceSchemes checks inferred sort arguments at ordinary conclusions.
OmittedDomains checks unused assumptions and unassigned results.
EquationSites checks the ordinals of generated inferences after a join.
UniverseNames checks a family living above the default sort universe.
DependentAnswers checks term applications across dependent telescopes.
SuppliedFold checks a higher-order vector fold. Replication checks one
communication after an equation on a parallel collection.
GuardedSources checks open predicate signatures, collection spellings
and the two projections of a shared family import.
ConditionalSchemes checks calls, repeated premises and nested applications
in the original sort-parameter examples and their imported extension.
The default run also checks a complete Lean chart for the conditional
conversion. Pass `--chart` for the chart of every selected file.

Use `--execute FILE THEORY QUERY ...` to compile once and check actual
positive answers on every grammar reading. The module path is relative
to CETTA_ROOT. Each query is a closed prove or derive request. For example

    --execute tests/tcalc/guarded_images.module TypedPaths \
      '(prove "Verdict" ("Ask" ("Key")) ~> ("Grant" ("Key")))' \
      '(derive arrived ("Key"))'

For a step-backed predicate give its environment before the questions.

    --execute examples/IndexedGate.module Target \
      --relations '(relations (relation-step "view" (sorts "Nat" ("TagValue" ("Zero"))) (from "Nat" 0) (to ("TagValue" ("Zero")) 1)))' \
      '(derive finish ("Job"))'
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
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private def emitProgram (root : System.FilePath) (target action : String) : IO String :=
  IO.FS.withTempFile fun _ path => do
    let code := action ++ " (let $written (fs:write " ++
      (Lean.toJson path.toString).compress ++ " $text) compiled)) ($error $error)))"
    let output ← runCeTTa root #["-e",code]
    unless output.trimAscii.toString.splitOn "\n" == ["true","compiled"] do
      throw (IO.userError s!"{target} did not compile")
    IO.FS.readFile path

private def compile (root file : System.FilePath) (target : String)
    (relations : Option String := none) : IO String := do
  let quote (s : String) := (Lean.toJson s).compress
  let args := quote file.toString ++ " " ++ quote target
  let action := match relations with
    | none => "!(import! &self \"lib/tcalc_gslt_transform.metta\")\n" ++
      "!(case (gslt:compile-transform " ++ args ++ " LNil) (((Compiled $rules $frames $text)"
    | some rel => "!(import! &self \"lib/tcalc_gslt_stage_search.metta\")\n" ++
      "!(case (gslt:compile-probe-stage (stage " ++ args ++ " " ++ rel ++
      ") LNil) (((Ok (StageProgram $_ $_ $text))"
  emitProgram root target action

private def runGoal (root : System.FilePath) (program goal : String)
    (profile : Option String := none) : IO String :=
  IO.FS.withTempFile fun handle path => do
    handle.putStr (program ++ "\n" ++ goal ++ "\n")
    handle.flush
    let mode := (profile.map fun name => #["--profile",name]).getD #[]
    runCeTTa root (#["--lang","tcalc"] ++ mode ++ #[path.toString])

open Mettapedia.Tools.Formats.GSLT.SourceFiles (sourceFiles readNotation)

private abbrev ReadAnswer := Atom → List Atom → LbnfDecode.Decode (Nat × Nat × Nat)

/-- Use a complete checked packet at each visible line. Changing the
observation must never turn a conversion into a firing, or vice versa. -/
private def observations (P : IndCompiler.Contextual.Program) (lines : P.code.Lines) :
    LbnfDecode.Decode Nat := do
  let mut refused := 0
  for (q,_) in lines do
    let proof : P.Packet := (q,lines)
    match P.view q with
    | .equation x y =>
      let rev : P.Conversion := [(proof,true)]
      let w : P.Action := ⟨x,x,y,y,[],proof,[]⟩
      unless P.verify x y .equivalent [(proof,false)] && P.verify y x .modulo (y,[],rev) do
        throw "a directed equation or its reverse was lost"
      if P.verify x y .contraction w then throw "an equation was charged as a firing"
      refused := refused + 1
      if x != y then
        if P.verify x y .same () || P.verify x y .reach [] || P.verify x y .equivalent rev then
          throw "a change of representative became literal equality"
        refused := refused + 3
    | .step x y =>
      let w : P.Action := ⟨x,x,y,y,[],proof,[]⟩
      unless P.verify x y .contraction w && P.verify x y .reach [w] &&
          P.verify x y .modulo (y,[w],[]) do throw "a checked action failed as a run"
      if P.verify x y .equivalent [(proof,false)] then throw "a firing became a conversion"
      refused := refused + 1
      if x != y then
        if P.verify x y .reach [w,w] || P.verify y x .contraction w then
          throw "a run crossed a broken endpoint"
        refused := refused + 2
    | _ => pure ()
  return refused

private def planFor (reader : ModuleGrammar.Reader) (source : ModuleGrammar.Files String)
    (target : String) (p : ModuleGrammar.Reader.Parse) (env : Option Atom)
    (controls : Bool) : LbnfDecode.Decode ReadAnswer := do
  let read := ContextualMovement.install reader source (some target) p
  let plan ← read (env.getD (.symbol "relations"))
  if controls then
    if let some (.expression [.symbol "relations",item]) := env then
      if (read (.expression [.symbol "relations",item,item])).isOk then
        throw "a duplicate provider was admitted"
      if let .expression [kind,name,sorts,.expression [tk,ty,_],right] := item then
        let absent := plan.program.root.judgments.foldl (fun n j => max n j.count) 0
        let wrong := Atom.expression [kind,name,sorts,
          .expression [tk,ty,.grounded (.int (Int.ofNat absent))],right]
        if (read (.expression [.symbol "relations",wrong])).isOk then
          throw "a provider outside its argument list was admitted"
  return fun request receipt => do
    let P := plan.program
    let checked ← ContextualMovement.results P request receipt
    let accept := RuleExecution.accepts P.system P.read
    let mut refused := 0
    let mut size := 0
    for v in checked do
      let goal := v.claim
      let lines := v.lines
      size := size + lines.length
      if controls then
        refused := refused + (← observations P lines)
        unless accept [goal] goal [(goal,none)] do throw "the caller premise was lost"
        if accept [] goal (lines ++ [(goal,none)]) then throw "an undeclared premise was accepted"
        refused := refused + 1
        for (x,label) in lines do
          let changed ← match label with
            | some (.inl (ticket,_::_)) => pure (some (.inl (ticket,[]) : P.Label))
            | some (.inr (.inl (.inl _,y))) => pure (some (.inr (.inl (.inl P.source.sites.length,y))))
            | some (.inr (.inl (.inr _,y))) => pure (some (.inr (.inl (.inr P.services.length,y))))
            | some (.inr (.inr _)) => pure (some (.inr (.inr (.inl (.inl x)))))
            | _ => pure none
          if let some bad := changed then
            if accept [] goal (lines ++ [(x,some bad)]) then
              throw "an omitted premise or missing permission was accepted"
            refused := refused + 1
    return (checked.length,size,refused)

/-- One compilation, any number of positive questions. The native process
does not supply the types, rules or permissions used to check its answer. -/
private def execute (root file : System.FilePath) (target : String)
    (queries : List (String × List (String × String))) (relations : Option String := none)
    (substitutions : List (String × String) := []) : IO Unit := do
  if queries.isEmpty then throw (IO.userError "expected a query")
  let file ← IO.FS.realPath (if file.isAbsolute then file else root / file)
  let (input,raw) ← sourceFiles root file
  let some reader := ModuleGrammar.Notation.moduleReader | throw (IO.userError "missing module grammar")
  let parses ← IO.ofExcept (ModuleTelescope.compare reader input raw 32768)
  let env ← relations.mapM fun raw => do
    let [ops] ← IO.ofExcept (MovementReceipt.parse raw) | throw (IO.userError "expected one environment")
    return ops
  let plans ← parses.mapM fun (p,_) =>
    IO.ofExcept (planFor reader input target p env (queries.any fun q => !q.2.isEmpty))
  let program ← compile root file target relations
  let mut refused := 0
  let mut positives := 0
  for (query,changes) in queries do
    let [request] ← IO.ofExcept (MovementReceipt.parse query)
      | throw (IO.userError "expected one request")
    let answers ← runGoal root program query
    let receipt ← IO.ofExcept (MovementReceipt.parse answers)
    let mut prior := none
    for plan in plans do
      let (count,size,controls) ← IO.ofExcept (plan request receipt)
      if prior.any (· != count) then throw (IO.userError "the parses disagree on answer count")
      prior := some count
      refused := refused + controls
      for (before,after) in changes do
        let changed := answers.replace before after
        if changed == answers then throw (IO.userError s!"no occurrence of {before}")
        let edited ← IO.ofExcept (MovementReceipt.parse changed)
        if (plan request edited).isOk then
          throw (IO.userError s!"accepted {after} in place of {before} for {query}")
        refused := refused + 1
      for (before,after) in substitutions do
        let [bad] ← IO.ofExcept (MovementReceipt.parse (query.replace before after))
          | throw (IO.userError "the altered request is malformed")
        let edited ← IO.ofExcept (MovementReceipt.parse (answers.replace before after))
        if bad == request || edited == receipt || (plan bad edited).isOk then
          throw (IO.userError s!"did not reject the joint substitution of {after} for {before}")
        refused := refused + 1
      IO.println s!"{target} checked {query} ({count} answers, {size} checked local rules)"
    positives := positives + prior.getD 0
  IO.println s!"{positives} positive answers, {plans.length} full parses, {refused} altered certificates refused"

/-- The receiving stage has two occurrences under two binders.
Both the equation and the proper step must be at the indicated place. -/
private def twoVisits (root : System.FilePath) : IO Unit := do
  let pair := fun op => "(\"Under\" (x. (\"Under\" (y. (\"Pair\" (\"" ++ op ++
    "\" x y) (\"" ++ op ++ "\" x y))))))"
  let env := "(relations (relation-step \"mark\" (sorts \"Nat\" (\"Ticket\" (\"Zero\"))) " ++
    "(from \"Nat\" 0) (to (\"Ticket\" (\"Zero\")) 1)))"
  execute root "examples/TwoVisits.module" "D" [
    ("(prove \"Term\" " ++ pair "Request" ++ " ~>* " ++ pair "Job" ++ ")",
      [("~>*","~>"), ("forward \"Wake\"","reverse \"Wake\""),
       ("reverse \"Wake\"","forward \"Wake\""),
       ("(at 0 0 0 0 1)","(at 0 0 0 0 0)")]),
    ("(prove \"Term\" " ++ pair "Request" ++ " ~>* " ++ pair "Done" ++ ")",
      [("forward \"Wake\" (at 0 0 0 0 1)", "forward \"Wake\" (at 0 0 0 0 0)"),
       ("rewrite \"Release\" (at 0 0 0 0 0)", "rewrite \"Release\" (at 0 0 0 0 1)"),
       ("forward \"Wake\"", "reverse \"Wake\""),
       ("rewrite \"Open\"", "rewrite \"Closed\""),
       ("(\"Waiting\" ^1 ^0)", "(\"Waiting\" ^0 ^1)"),
       ("(sorts \"Term\" \"Term\")", "(sorts \"Term\" \"Nat\")")]),
    ("(derive finish (\"Request\" (\"Seed\") (\"Seed\")) (\"Done\" (\"Seed\") (\"Seed\")))",
      [("(parents 1)", "(parents 2)"), ("rewrite \"Release\"", "rewrite \"Admit\""),
       ("(\"Green\" (\"Zero\"))", "(\"Red\" (\"Zero\"))")])] (some env)

private def contextChecks (root : System.FilePath) : IO Unit := do
  let atPair (op : String) :=
    "(prove \"Test\" (\"Under\" (x. (\"Pair\" x (\"Job\")))) " ++ op ++
    " (\"Under\" (y. (\"Pair\" y (\"Done\")))))"
  let env := "(relations (relation-step \"view\" (sorts \"Nat\" (\"TagValue\" (\"Zero\"))) " ++
    "(from \"Nat\" 0) (to (\"TagValue\" (\"Zero\")) 1)))"
  execute root "examples/IndexedGate.module" "Target" [
    (atPair "~>", [("(at 0 0 1)","(at 0 0 0)"),("(at 0 0 1)","(at 0 1)"),
      ("(at 0 0 1)","(at 0 1 1)"),("(sorts \"Test\")","(sorts \"Nat\")"),
      ("(\"Pair\" ^0 (\"Done\"))","(\"Pair\" (\"Job\") (\"Done\"))")]),
    (atPair "~>*", [("(at 0 0 1)","(at)"),("rewrite \"Wrap\"","rewrite \"Call\""),
      ("(\"TagValue\" (\"Zero\"))","(\"TagValue\" (\"Succ\" (\"Zero\")))")]),
    ("(derive finish (\"Job\"))", [("Finish","Other"),("(parents 1)","(parents 2)"),
      ("(sequent 2","(sequent 1")])] (some env)

/-- Extend the native fixture in a separate module. The import is local
to the test so the source checkout remains read-only. -/
private def mixedPaths (root : System.FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  let base := "guarded_images.module"
  let file := dir / "ObserveAt.module"
  IO.FS.writeFile (dir / base) (← IO.FS.readFile (root / "tests" / "tcalc" / base))
  IO.FS.writeFile file "import \"guarded_images.module\" as Rules
Module ObserveAt {
  Theory Observed() {
    Rules.TypedPaths()
    Terms { ObserveAt . ^v.k:[Index -> Verdict] |- \"observeAt\" k : Verdict; }
    Rewrites { Beneath : if P ~> Q then \"ObserveAt\"(^.P) ~> \"ObserveAt\"(^.Q); }
  }
  theory Observed()
}"
  execute root file "Observed" [
    ("(prove \"Input\" (\"Begin\" (\"Key\")) = (\"Alias\" (\"Key\")))",
     [("forward \"Represent\"","reverse \"Represent\"")]),
    ("(prove (sorts \"Input\" \"Output\") (\"Begin\" (\"Key\")) ~>* (\"Finish\" (\"Key\")))",
     [("\"Middle\"","\"Output\""),("rewrite \"Return\"","rewrite \"Kick\"")]),
    ("(prove \"Verdict\" (\"Ask\" (\"Key\")) ~> (\"Grant\" (\"Key\")))",
     [("forward \"Represent\"","reverse \"Represent\"")]),
    ("(prove \"Verdict\" (\"ObserveAt\" (x. (\"Ask\" x))) ~> (\"ObserveAt\" (y. (\"Grant\" y))))",
     [("(at 0 0)","(at 0)"),("(\"Grant\" ^0)","(\"Grant\" (\"Key\"))"),
      ("(sorts \"Index\" \"Index\" \"Index\")","(sorts \"Index\" \"Index\")"),
      ("(\"Begin\" ^0)","(\"Begin\" ^1)")]),
    ("(derive arrived (\"Key\"))",
     [("(parents 1)","(parents 2)"),("Observe","Other")])]

/-- Exercise the declaration reader separately from proof replay.
The same instance occurs on both sides of the nested join. -/
private def judgmentModes (root : System.FilePath) : IO Unit := do
  let some R := ModuleGrammar.Notation.moduleReader | throw (IO.userError "missing grammar")
  let read (body modes : String) : IO Atom := do
    let text := "Module Modes {
      Theory Rows() { Types { A; } Judgments { " ++ modes ++ " } }
      Theory Joint() { " ++ body ++ " }
      theory Joint()
    }"
    let tree ← CheckJudgmentSources.readText root text
    let [(_,doc)] ← IO.ofExcept (ModuleTelescope.compare R ⟨[],text⟩ ⟨[],tree⟩ 32768)
      | throw (IO.userError "expected one reading of the let scope")
    return doc.main
  let declarations := "step[S](S) ~> (S); eq[T](T) == (T);"
  let tree ← read "let n = Rows() in n \\/ let m = n in m \\/ n" declarations
  let out ← IO.ofExcept (ParametricAssembly.read [] tree)
  let modes : List (String × List String × Judgments.Observation) :=
    out.declarations.signature.judgments.map fun j =>
      (j.body.form.label,j.names,j.body.observation)
  unless modes = [("step",["S"],.step),("eq",["T"],.equation)] do
    throw (IO.userError "the shared declarations lost a mode, a parameter or their identity")
  let escaped ← read "(let n = Rows() in n) \\/ n" declarations
  if (ParametricAssembly.read [] escaped).isOk then
    throw (IO.userError "a theory variable escaped its parenthesized scope")
  for bad in ["step[S]() ~> (S);","step[S](S,S) ~> (S);","step[S](S) ~> (S,S);",
      "eq[S,T](S) == (T);"] do
    let invalid ← read "Rows()" bad
    if (MovementTelescopes.select [] invalid).isOk then
      throw (IO.userError s!"invalid computed declaration accepted {bad}")
  IO.println "Computed declarations, four invalid modes, shared join and escaped scope checked"

private def computedChecks (root : System.FilePath) : IO Unit := do
  execute root "tests/tcalc/computed_schemes.module" "Dynamic" [
    ("(derive step (\"A\") (\"X\") (out (\"Y\")))",
     [("(arguments (\"A\")","(arguments (\"B\")"),("(sequent 0","(sequent 1"),
      ("(context)) 0","(context)) 1"),("(evidence 1))","(evidence 2))")]),
    ("(derive hop (\"A\") (\"B\") (\"X\") (out (\"Z\")))",
     [("(sorts \"A\" \"B\")","(sorts \"B\" \"A\")"),("rewrite \"Shift\"","rewrite \"R\""),
      ("(arguments (\"A\") (\"B\")","(arguments (\"A\") (\"A\")")]),
    ("(derive eq (\"A\") (\"Y\") (out (\"X\")))",
     [("(evidence 2))","(evidence 1))"),("forward \"E\"","reverse \"E\""),
      ("(evidence 2 eq","(evidence 2 step")]),
    ("(derive eq (\"A\") (\"X\") (out (\"Y\")))",
     [("reverse \"E\"","forward \"E\"")]),
    ("(derive step (\"A\") (\"X\") (out (\"X\")))",
     [("forward \"E\"","reverse \"E\""),("rewrite \"R\"","rewrite \"Shift\"")]),
    ("(derive eq (\"A\") (\"X\"))",
     [("(evidence 2))","(evidence 1))"),("(parents)","(parents 1)")]),
    ("(derive step (\"A\") (\"X\"))",
     [("(answer step (arguments (\"Y\"))","(answer step (arguments (\"X\"))"),
      ("(answer step (arguments (\"X\"))","(answer step (arguments (\"Y\"))"),
      ("(evidence 2 step","(evidence 3 step"),("(queried step answered)","(queried step refused)")])]
  IO.FS.withTempDir fun dir => do
    let file := dir / "Mixed.module"
    IO.FS.writeFile (dir / "Computed.module")
      (← IO.FS.readFile (root / "tests" / "tcalc" / "computed_schemes.module"))
    IO.FS.writeFile file "import \"Computed.module\" as M
Module Mixed {
  Theory Outer() {
    M.Dynamic()
    Judgments { audit(A); ready(A); same(A) == (A); move(A) ~> (A); }
    Inferences { Check . | same(\"Y\"(), \"X\"()), move(\"X\"(), \"Y\"()) |- audit(\"X\"()); }
  }
  theory Outer()
}"
    execute root file "Outer" [
      ("(derive same (\"Y\") (out (\"X\")))",[("(context)) 4","(context)) 5")]),
      ("(derive move (\"X\") (out (\"Y\")))",[("(sequent 6","(sequent 5")]),
      ("(derive audit (\"X\"))",[("(parents 2 3)","(parents 1 3)"),
        ("(parents 1 2)","(parents 2 1)"),("(parents 2 3)","(parents 2 4)"),
        ("(evidence 4))","(evidence 3))"),("rewrite \"R\"","rewrite \"Shift\"")])]

/-- The declaration order T,U differs from the occurrence order U,T.
Altering the sort on both sides leaves the request and printed sequent
in agreement, but the object will fail independent formation. -/
private def inferenceSchemes (root : System.FilePath) : IO Unit := IO.FS.withTempFile fun h file => do
  h.putStr "Module Generic {
  Theory Rules() {
    Types { A; B; }
    Terms { X . |- \"x\" : A; Y . |- \"y\" : A; Z . |- \"z\" : B; }
    Judgments { rel[S](S) -> (S); second[V,W](V,W) -> (W); }
    Inferences {
      Refl[T] . x:T |- rel(x,x);
      Choose[T,U] . x:T, y:U |- second(y,x,x);
    }
  }
  theory Rules()
}"
  h.flush
  execute root file "Rules" [
    ("(derive rel (\"A\") (\"X\") (out (\"X\")))",
     [("Refl","Choose"),("(sequent 0","(sequent 1"),("(context)) 0","(context)) 1")]),
    ("(derive second (\"A\") (\"B\") (\"X\") (\"Z\") (out (\"Z\")))",
     [("(\"A\") (\"B\")","(\"B\") (\"A\")"),("(context)) 1","(context)) 0"),
      ("(arguments (\"Z\"))","(arguments (\"X\"))")])]
    (substitutions := [("(\"A\")","(\"B\")")])

/-- The imported theory has introduction rules for pairs and boxes. A
client supplies only the two base facts needed for one actual proof. -/
private def conditionalSchemes (root : System.FilePath) : IO Unit := do
  let base ← IO.FS.realPath "../../metta/gslt"
  let dir := base / "examples"
  IO.FS.withTempDir fun tmp => do
    IO.FS.createDirAll (tmp / "examples")
    IO.FS.createDirAll (tmp / "module")
    for path in ["module/KernelPrim.module","examples/SortParameters.module",
                 "examples/ImportedSortParameters.module"] do
      IO.FS.writeFile (tmp / path) (← IO.FS.readFile (base / path))
    let file := tmp / "examples" / "WithSeed.module"
    IO.FS.writeFile file "import \"ImportedSortParameters.module\" as M
Module WithSeed {
  Theory Test() {
    M.Client()
    Inferences { Zed . |- Seen(\"nat.z\"()); Token . |- Seen(\"Atom\"()); }
  }
  theory Test()
}"
    let pair := "(\"Pair\" (\"Nat\") (\"Expr\"))"
    let value := "(\"pr.mk\" (\"Nat\") (\"Expr\") (\"nat.z\") (\"Atom\"))"
    let box := s!"(\"Box\" {pair})"
    let packed := s!"(\"Pack\" {pair} {value})"
    execute root file "Test" [
      (s!"(derive Seen {box} {packed})",
       [("(parents 1 2)","(parents 2 1)"),("(parents 3)","(parents 2)"),
        ("PairSeen","PackSeen"),(pair,"(\"Pair\" (\"Expr\") (\"Nat\"))")]),
      (s!"(prove {box} (\"Initial\") ~> {packed})",
       [("rewrite \"Start\"","rewrite \"Unbox\""),("(\"nat.z\")","(\"Atom\")")]),
      (s!"(prove \"Nat\" (\"Read\" {value}) ~>* (\"nat.z\"))",
       [("rewrite \"ReadFirst\"","rewrite \"First\""),
        ("(\"Fst\" (\"Nat\") (\"Expr\")","(\"Fst\" (\"Expr\") (\"Nat\")")])]
  execute root (dir / "ExplicitSortArguments.module") "Results" [
    ("(prove \"Bool\" (\"res.isOk\" (\"Bool\") (\"res.no\" (\"Bool\"))) ~> (\"false\"))",
      [("rewrite \"Failed\"","rewrite \"Both\"")]),
    ("(prove (\"Res\" (\"Bool\")) (\"res.outOrNo\" (\"Res\" (\"Bool\")) (\"Bool\") " ++
      "(\"res.no\" (\"Res\" (\"Bool\")))) ~> (\"res.no\" (\"Bool\")))",
      [("(\"res.no\" (\"Bool\"))","(\"res.no\" (\"Res\" (\"Bool\")))")])]
  execute root (dir / "SortParameterContexts.module") "Operations" [
    ("(derive Copy (\"Expr\") (\"Atom\") (out (\"Atom\")))",
     [("(parents 1 1)","(parents 1)"),("(fresh 0 0)","(fresh 0 1)"),("Distinct","CopySeen")]),
    ("(prove \"Expr\" (\"force\" (\"Expr\") (\"delay\" (\"Expr\") (\"Atom\"))) = (\"Atom\"))",
      [("forward \"Force\"","reverse \"Force\"")])]

private def executionChecks (root : System.FilePath) : IO Unit := do
  execute root "tests/tcalc/guarded_images.module" "TypedPaths" [
    ("(prove (sorts \"Input\" \"Middle\") (\"Alias\" (\"Key\")) ~> (\"Running\" (\"Key\")))",
     [("^0","^1"),("(at)","(at 0)")]),
    ("(prove (sorts \"Input\" \"Output\") (\"Begin\" (\"Key\")) ~>* (\"Finish\" (\"Key\")))",
     [("forward \"Represent\"","backward \"Represent\""),("\"Middle\"","\"Output\""),
      ("rewrite \"Return\"","rewrite \"Kick\"")]),
    ("(prove \"Verdict\" (\"Ask\" (\"Key\")) ~> (\"Grant\" (\"Key\")))",
     [("(sorts \"Index\" \"Index\")","(sorts \"Index\")"),("~>* ^0","~> ^0"),
      ("(\"Running\" ^0) ~>","(\"Alias\" ^0) ~>")]),
    ("(derive arrived (\"Key\"))",
     [("(parents 1)","(parents 2)"),("answered","unanswered"),("Observe","Other")])]
  execute root "tests/tcalc/proof_graph.module" "Target" [
    ("(prove \"Term\" (\"Begin\" (\"Zero\")) ~>* (\"End\" (\"Zero\")))",
      [("rewrite \"Prime\"","rewrite \"Other\"")]),
    ("(derive checkedRoute (\"Zero\"))",
      [("(evidence 2)","(evidence 1)"),("(fresh 0 0)","(fresh 0 1)")])]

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


open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open DependentJudgments

private def openingControls (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => ContextualMovement.install r input pick p (.symbol "relations")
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
  let (_,u) ← IO.ofExcept (MovementReceipt.value plan 0 [] (name "Name"))
  let (_,v) ← IO.ofExcept (MovementReceipt.value plan 0 [] (name "Term"))
  if u == v then throw (IO.userError "a literal lost its sort")
  for raw in [Motion.nominalHead "Name" "a",remainderHead,"$$b1/X"] do
    if (MovementReceipt.value plan 0 [] (.expression [.grounded (.string raw)])).isOk then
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
  if (ContextualMovement.install r input (some "Search") p (.symbol "relations")).isOk then
    throw (IO.userError "an external operation was supplied without its notation")
  let changed := input.main.replace "Delay x" "Postpone x"
  let raw ← CheckJudgmentSources.readText root changed
  let supplied := {input with main := changed}
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r supplied {docs with main := raw})
  let some defs ← IO.ofExcept (readNotation r#"((definition "Postpone" ("v") "^u.v"))"#)
    | throw (IO.userError "missing supplied abstraction")
  let _ ← IO.ofExcept (IndexedApplications.install r supplied (some "Notation") p (.symbol "relations") defs)
  for body in ["^v.v","^u.missing"] do
    let bad := r#"((definition "Postpone" ("v") ""# ++ body ++ r#""))"#
    if (readNotation bad).isOk then throw (IO.userError "a formal changed its scope")
  IO.println "Binder permutations, literal freshness, scoped members and indexed applications checked"


private def boundaryControls (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => ContextualMovement.install r input pick p (.symbol "relations")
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
    let readHead := fun label => MovementReceipt.value t 0 [] (.expression [.grounded (.string label)])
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
  unless (MovementReceipt.carrier t "LookupFact").isSome &&
      (MovementReceipt.carrier t "Program").isNone do
    throw (IO.userError "the source collection representation changed")
  IO.println "Joined freshness, variadic collisions, private spellings, projection choices and bare collections checked"


/-- The order on the wire places all written inferences before those
obtained from equations, including an equation in an earlier module. -/
private def equationSites (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let file := root / "tests/tcalc/formation_equations.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let parse := fun txt => do
    let [t] ← IO.ofExcept (MovementReceipt.parse txt) | throw (IO.userError "expected one form")
    pure t
  for (target,right,position,wrong,law,other) in
      [("Joined","Right",9,7,"@SameIndex@1","@SameIndex@3"),
       ("Extended","Alias",11,10,"Cited","Unlicensed")] do
    let inst ← IO.ofExcept (ContextualMovement.install r input (some target) p (.symbol "relations"))
    let code ← compile root file target
    let query := "(derive convertible (\"Left\") (\"" ++ right ++ "\") (out (\"Here\")))"
    let request ← parse query
    let trace ← runGoal root code query
    let read := fun s => do ReceiptGraph.derive inst.program request (← MovementReceipt.parse s)
    let [_] ← IO.ofExcept (read trace) | throw (IO.userError "expected one conversion result")
    let swap := fun (i : Nat) => s!" {i} (fresh"
    for altered in [trace.replace (swap position) (swap wrong), trace.replace law other] do
      if altered == trace || (read altered).isOk then throw (IO.userError s!"changed formation at {target}")
    let some proof := (trace.splitOn "\n").find? (·.startsWith "(derivation ")
      | throw (IO.userError "missing inference graph")
    let replay := "(read-judgment " ++ proof ++ ")"
    let printed ← runGoal root code replay
    let _ ← IO.ofExcept (ReceiptGraph.replay inst.program (← parse replay) (← IO.ofExcept (MovementReceipt.parse printed)))
  IO.println "Joined and extended formation proofs and their changed ordinals checked"


/-- The selected universe name denotes its original level. Neither a
different public universe nor either private spelling is admissible. -/
private def universeNames (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let file := root / "tests/tcalc/indexed_formation.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let inst ← IO.ofExcept (ContextualMovement.install r input (some "Families") p (.symbol "relations"))
  let code ← compile root file "Families"
  let q := r#"(prove "Higher" ("Marker") = ("Marker"))"#
  let [w,_] ← IO.ofExcept (MovementReceipt.parse (← runGoal root code q))
    | throw (IO.userError "expected reflexive conversion")
  let check := fun name => do
    let [query] ← IO.ofExcept (MovementReceipt.parse (q.replace "Higher" name))
      | throw (IO.userError "expected one request")
    pure (ReceiptGraph.checkMovement inst.program [] query w).isOk
  unless ← check "Higher" do throw (IO.userError "lost family universe")
  for name in ["Type","Undeclared","$$universe#0","$$universe/Higher#0"] do
    if ← check name then throw (IO.userError "accepted an altered universe")
  IO.println "Original universe retained, wrong sorts and private names refused"


/-- Resolve an applied formal from its scope before using clues from
a reduced result. The application and its proof are checked separately. -/
private def dependentAnswers (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let read := fun (file : System.FilePath) target => do
    let (input,docs) ← sourceFiles root file
    let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
    let stage ← IO.ofExcept (ContextualMovement.install r input (some target) p (.symbol "relations"))
    return (stage.program,← compile root file target)
  let parse := fun txt => do
    let [t] ← IO.ofExcept (MovementReceipt.parse txt) | throw (IO.userError "expected one form")
    pure t
  let fixtures := root / "tests/tcalc"
  let (lf,source) ← read (fixtures / "logical_framework/dependent.module") "RelocatedProofs"
  let ask := r#"(derive productConversion ("Pi" ("Const" ("Nat")) (a. ("AliasFamily" a))) ("Pi" ("Const" ("Nat")) (b. ("App" ("Const" ("Fibre")) b))))"#
  let request ← parse ask
  let trace ← runGoal root source ask
  let [_] ← IO.ofExcept (ReceiptGraph.derive lf request (← IO.ofExcept (MovementReceipt.parse trace)))
    | throw (IO.userError "expected one product conversion")
  let bad := trace.replace "(parents 6 3)" "(parents 3 6)"
  if bad == trace || (ReceiptGraph.derive lf request (← IO.ofExcept (MovementReceipt.parse bad))).isOk then
    throw (IO.userError "changed parent order in higher-order application")
  let some proof := (trace.splitOn "\n").find? (·.startsWith "(derivation ")
    | throw (IO.userError "missing dependent derivation")
  let recheck := fun p => do
    let q ← parse ("(read-judgment " ++ p ++ ")")
    pure (ReceiptGraph.recheck lf q)
  let _ ← IO.ofExcept (← recheck proof)
  -- The product rule uses the same ambient context for its domain,
  -- then opens a new name for its body. A row cannot serve both scopes.
  for (refs,reason) in [("2 2","shared parent under incompatible openings"),
      ("2 10","missing or forward parent"),("2 11","missing or forward parent"),
      ("0 9","row references start at one")] do
    let changed := proof.replace "(parents 2 9)" ("(parents " ++ refs ++ ")")
    let .error message ← recheck changed | throw (IO.userError "invalid graph citation accepted")
    unless message == reason do throw (IO.userError s!"unexpected parent rejection {message}")
  let (tel,program) ← read (fixtures / "judgment_telescopes.module") "Data"
  let one := r#"("Succ" ("Zero"))"#
  let tag := "(\"Tag\" " ++ one ++ ")"
  let cert := "(\"Cert\" " ++ one ++ " " ++ tag ++ ")"
  let trace ← runGoal root program ("(derive copied " ++ one ++ ")")
  let some proof := (trace.splitOn "\n").find? (·.startsWith "(derivation ")
    | throw (IO.userError "missing copied derivation")
  let whole := "(arguments " ++ one ++ " " ++ tag ++ " " ++ cert ++ ")"
  let splitAt := fun (xs ys : List String) => "(arguments " ++ String.intercalate " " xs ++
    ") (arguments " ++ String.intercalate " " ys ++ ")"
  unless proof.contains whole do throw (IO.userError "the named telescope was not present")
  for (parts,valid) in [(whole,true),(splitAt [one] [tag,cert],true),(splitAt [one,tag] [cert],false)] do
    let q := "(read-judgment " ++ proof.replace whole parts ++ ")"
    let a ← runGoal root program q
    let accepted := ReceiptGraph.replay tel (← parse q) (← IO.ofExcept (MovementReceipt.parse a))
    unless a.startsWith "(judgment-proof checked " == valid && accepted.isOk == valid &&
        (ReceiptGraph.recheck tel (← parse q)).isOk == valid do throw (IO.userError "wrong mode boundary")
  let (index,program) ← read (fixtures / "indexed_formation.module") "Operations"
  let nested := r#"(prove ("TaggedValue" ("Zero")) ("PickNested" ("Zero") (i. (v. ("Tag" i))) ("Tag" ("Zero"))) ~> ("Tag" ("Zero")))"#
  let [w,_] ← IO.ofExcept (MovementReceipt.parse (← runGoal root program nested))
    | throw (IO.userError "missing nested dependent application")
  let _ ← IO.ofExcept (ReceiptGraph.checkMovement index [] (← parse nested) w)
  let changed := nested.replace r#"("Tag" i)"# r#"("Tag" ("Succ" i))"#
  if (ReceiptGraph.checkMovement index [] (← parse changed) w).isOk then
    throw (IO.userError "a changed dependent result was accepted")
  IO.println "Relocated application, both telescope formats and dependent binder bodies checked"


/-- The receiving declaration fixes the arguments of the dependent
operation. A change of binder spelling in a displayed type is harmless.
Changing the identity of a rigid operation is observable. -/
private def suppliedFold (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let file := root / "tests/tcalc/indexed_folds.module"
  let roots ← ["../../metta/gslt/module","../../metta/gslt/examples"].mapM IO.FS.realPath
  let (input,docs) ← sourceFiles root file roots
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let defs := r#"((definition "Apply" ("f" "x") "?f[x]") (definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]"))"#
  let some forms ← IO.ofExcept (readNotation defs) | throw (IO.userError "missing operations")
  let inst ← IO.ofExcept (IndexedApplications.install r input (some "VectorTree") p (.symbol "relations") forms)
  let quoted := fun (f : System.FilePath) => (Lean.toJson f.toString).compress
  let lib := roots.foldr (fun path xs => "(LCons " ++ quoted path ++ " " ++ xs ++ ")") "LNil"
  let action := "!(import! &self \"lib/tcalc_gslt_transform.metta\")\n" ++
    "!(case (gslt:compile-transform-using-notation " ++ quoted file ++ " \"VectorTree\" " ++
    lib ++ " " ++ defs ++ ") (((Compiled $rules $frames $text)"
  let code ← emitProgram root "VectorTree" action
  let node := r#"((Free (Pi ("Nat") (n. (Arrow ("Vector" n ("VectorTree")) (Arrow ("Vector" n ("Answer")) ("Answer")))))) "node")"#
  let branches := r#"("vcons" ("Zero") ("VectorTree") ("solved" ("Yes")) ("vnil" ("VectorTree")))"#
  let size := r#"("Succ" ("Zero"))"#
  let alg := "(\"Answer\") (x. x) (i. (cs. (rs. (@apply " ++ node ++ " i cs rs))))"
  let args := size ++ " " ++ branches
  let q := "(prove \"Answer\" (\"Fold\" " ++ alg ++ " (\"branch\" " ++ args ++ ")) ~> (@apply " ++
    node ++ " " ++ args ++ " (\"AllFold\" " ++ alg ++ " " ++ args ++ ")))"
  let [request] ← IO.ofExcept (MovementReceipt.parse q) | throw (IO.userError "invalid fold request")
  let trace ← runGoal root code q
  let [proof,_] ← IO.ofExcept (MovementReceipt.parse trace) | throw (IO.userError "missing fold result")
  let _ ← IO.ofExcept (ReceiptGraph.checkMovement inst.program [] request proof)
  let [wrong,_] ← IO.ofExcept (MovementReceipt.parse (trace.replace "\"node\"" "\"other\""))
    | throw (IO.userError "malformed altered fold")
  if (ReceiptGraph.checkMovement inst.program [] request wrong).isOk then
    throw (IO.userError "fold accepted an undeclared reply function")
  IO.println "Dependent vector fold and rigid operation checked"

/-- A computation under equations still has exactly one firing.
A remainder used outside a binder cannot capture the local name. -/
private def replication (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let check := fun (file name query : String) (changes : List (String × String)) => do
    let path := root / "tests/tcalc/modules/gslt" / file
    let (input,docs) ← sourceFiles root path
    let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
    let inst ← IO.ofExcept (ContextualMovement.install r input none p (.symbol "relations"))
    let code ← compile root path name
    let [q] ← IO.ofExcept (MovementReceipt.parse query) | throw (IO.userError "invalid request")
    let raw ← runGoal root code query (some "budget=1000000")
    let read := fun proof => do
      let [w,_] ← IO.ofExcept (MovementReceipt.parse proof) | throw (IO.userError s!"missing {name} proof {proof}")
      pure (ReceiptGraph.checkMovement inst.program [] q w)
    let _ ← IO.ofExcept (← read raw)
    for (old,new) in changes do
      let bad := raw.replace old new
      if bad == raw || (← read bad).isOk then throw (IO.userError s!"unchanged or accepted evidence {old}")
  let a := r#"((Free "Name") "a")"#
  let b := r#"((Free "Name") "b")"#
  let rep := "(\"PiRep\" (\"PiInp\" " ++ a ++ " (x. (\"PiOut\" x " ++ a ++ "))))"
  let pair := fun x y => "(\"PiPar\" " ++ rep ++ " (\"PiOut\" " ++ x ++ " " ++ y ++ "))"
  check "Pi.module" "PiCalc" ("(prove \"Proc\" " ++ pair a b ++ " ~> " ++ pair b a ++ ")")
    [("forward \"ReplicationUnfold\"","reverse \"ReplicationUnfold\""),
     ("rewrite \"Comm\"","forward \"Comm\""),("rewrite \"Comm\"","rewrite \"Other\"")]
  let zero := r#"("AZero")"#
  let ambient := fun x p => "(\"AAmb\" " ++ x ++ " " ++ p ++ ")"
  let nu := fun body => "(\"ANu\" (lam " ++ body ++ "))"
  let move := "(\"AIn\" " ++ b ++ " " ++ zero ++ ")"
  let subject := "(\"APar\" " ++ ambient a (nu move) ++ " " ++ ambient b zero ++ ")"
  let target := nu (ambient b (ambient a zero))
  check "AmbientNu.module" "MobileAmbientsNu" ("(prove \"Proc\" " ++ subject ++ " ~> " ++ target ++ ")")
    [("reverse \"ScopeExtrusion\"","forward \"ScopeExtrusion\""),("(at 0 1)","(at 0 0)"),
     ("(\"APar\" " ++ move ++ " " ++ nu zero ++ ")",nu zero),
     (nu (ambient a zero),nu (ambient "^0" zero))]
  IO.println "Replication, communication, extrusion and changed scope certificates checked"

private def providers (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let file := root / "tests/tcalc/modules/ordered/Dispatch.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let code ← compile root file "Desk"
  let route := r#"(relation-step "route" (sorts "T" "T") (from "Request" "Ask" 0) (to "Reply" "Answer" 1))"#
  let install := fun rows => do
    let [env] ← IO.ofExcept (MovementReceipt.parse ("(relations " ++ rows ++ ")"))
      | throw (IO.userError "invalid provider declarations")
    pure (ContextualMovement.install r input (some "Desk") p env)
  for (kind,head,rel,second,wrong) in [
      ("HashBag","Bag","bagMember","1","2"),("Vec","Sequence","atMember","2","1"),
      ("HashSet","Set","setMember","0","1")] do
    let membership := "(collection-members \"" ++ rel ++ "\" (sorts (" ++ kind ++ " \"T\") \"T\"))"
    let declarations := membership ++ " " ++ route
    let inst ← IO.ofExcept (← install declarations)
    let lhs := "(\"" ++ head ++ "\" ((" ++ kind ++ " \"T\") (\"A\") (\"B\") (\"A\")))"
    let request := "(prove \"T\" " ++ lhs ++ " ~> (\"Accept\" (\"A\")))"
    let [q] ← IO.ofExcept (MovementReceipt.parse request) | throw (IO.userError "missing query")
    let raw ← runGoal root code (declarations ++ "\n" ++ request)
    let proof := fun pos => do
      let text := raw.replace "(member-proof 0)" ("(member-proof " ++ pos ++ ")")
      let [w,_] ← IO.ofExcept (MovementReceipt.parse text) | throw (IO.userError "missing witness")
      pure w
    unless raw.contains "(member-proof 0)" do throw (IO.userError "unexpected first occurrence")
    for pos in ["0",second] do
      let _ ← IO.ofExcept (ReceiptGraph.checkMovement inst.program [] q (← proof pos))
    for pos in [wrong,"3"] do
      if (ReceiptGraph.checkMovement inst.program [] q (← proof pos)).isOk then
        throw (IO.userError "changed occurrence accepted")
    let displayed := fun values => do
      let mark := "(member-at ((" ++ kind ++ " \"T\") " ++ values ++ ") 0)"
      let [w,_] ← IO.ofExcept (MovementReceipt.parse (raw.replace "(member-proof 0)" mark))
        | throw (IO.userError "missing displayed membership")
      pure (ReceiptGraph.checkMovement inst.program [] q w)
    let _ ← IO.ofExcept (← displayed r#"("A") ("B") ("A")"#)
    if (← displayed r#"("A")"#).isOk then throw (IO.userError "changed member carrier accepted")
    let withdrawn ← IO.ofExcept (← install route)
    if (ReceiptGraph.checkMovement withdrawn.program [] q (← proof "0")).isOk then
      throw (IO.userError "unsupported membership accepted")
    for bad in [membership.replace "\"T\"))" "\"Reply\"))",
                declarations.replace "\"Ask\" 0" "\"Ask\" 1",
                declarations.replace "\"Ask\" 0" "\"Missing\" 0",
                declarations.replace "(sorts \"T\" \"T\")" "(sorts \"T\" \"Request\")",
                declarations ++ " " ++ membership] do
      if (← install bad).isOk then throw (IO.userError s!"changed provider accepted {bad}")
  IO.println "Bag, vector and set positions, projected steps and provider withdrawals checked"
  let file := root / "tests/tcalc/modules/ordered/FunctionDispatch.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let code ← compile root file "Earlier"
  let choice := r#"(collection-members "choice" (sorts (HashBag (Arrow "T" "T")) (Arrow "T" "T")))"#
  let solver := r#"(relation-step "solve" (sorts (Arrow "T" "T") "T") (from "Request" "Ask" 0) (to "T" 1))"#
  let [env] ← IO.ofExcept (MovementReceipt.parse ("(relations " ++ choice ++ " " ++ solver ++ ")"))
    | throw (IO.userError "missing provider pair")
  let inst ← IO.ofExcept (ContextualMovement.install r input (some "Earlier") p env)
  let terms := r#"(x. ("Tie" v x)) (y. ("Tie" y v)) (z. ("Tie" v z))"#
  let q := "(prove \"T\" (\"Box\" (v. (\"Samples\" ((HashBag (Arrow \"T\" \"T\")) " ++
    terms ++ ")))) ~> (\"Box\" (v. (\"Done\" (\"Tie\" v (\"A\"))))))"
  let [request] ← IO.ofExcept (MovementReceipt.parse q) | throw (IO.userError "missing request")
  let trace ← runGoal root code (choice ++ "\n" ++ solver ++ "\n" ++ q)
  unless trace.contains "(member-proof 0)" do throw (IO.userError "missing functional choice")
  for (pos,ok) in [("0",true),("1",true),("2",false)] do
    let [proof,_] ← IO.ofExcept (MovementReceipt.parse
      (trace.replace "(member-proof 0)" ("(member-proof " ++ pos ++ ")")))
      | throw (IO.userError "missing membership result")
    unless (ReceiptGraph.checkMovement inst.program [] request proof).isOk == ok do
      throw (IO.userError s!"unexpected functional answer at {pos}")
  IO.println "Scoped function choices retained duplicate occurrences and refused capture"
  let file := root / "tests/tcalc/guarded_images.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let code ← compile root file "Source"
  let inst ← IO.ofExcept (ContextualMovement.install r input (some "Source") p (.symbol "relations"))
  let q := r#"(prove "Term" ("Audit" ("Tray" ("A") ("B"))) ~> ("Done" ("B")))"#
  let [request] ← IO.ofExcept (MovementReceipt.parse q) | throw (IO.userError "missing group query")
  let raw ← runGoal root code q
  unless raw.contains "(each-proof " do throw (IO.userError "missing group proof")
  for (items,ok) in [(r#"("A") ("B")"#,true),(r#"("A")"#,false)] do
    let marker := "(each-at ((HashSet \"Term\") " ++ items ++ ") "
    let [proof,_] ← IO.ofExcept (MovementReceipt.parse (raw.replace "(each-proof " marker))
      | throw (IO.userError "missing group result")
    unless (ReceiptGraph.checkMovement inst.program [] request proof).isOk == ok do
      throw (IO.userError "incorrect displayed group check")
  IO.println "Displayed member and group carriers checked"

private def convertedFacts (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let file := root / "tests/tcalc/modules/ordered/IndexedScopes.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let code ← compile root file "Converted"
  let zero := r#"("Zero")"#
  let succ := r#"("Succ" ("Zero"))"#
  let fiber := r#"(Pi "Nat" (z. ("TagValue" ("Zero"))))"#
  let value := r#"(z. ("Tag" ("Zero")))"#
  let sorts := "(sorts \"Nat\" " ++ fiber ++ ")"
  let tuple := "(tuple " ++ succ ++ " " ++ value ++ ")"
  let fields := "\"mark\" " ++ sorts ++ " " ++ tuple
  let table := "(relation-table " ++ fields ++ ")"
  let index := "(prove \"Nat\" " ++ succ ++ " = " ++ zero ++
    " (witness (forward \"Down\" (at) " ++ zero ++ ")))"
  let body := "(prove " ++ fiber ++ " " ++ value ++ " = " ++ value ++ " (witness))"
  let proof := "(witness (rewrite \"Ask\" (at) " ++ succ ++
    " (premises (presented-fact (fact " ++ fields ++ ") " ++ index ++ " " ++ body ++ "))))"
  let goal := "(prove \"Nat\" " ++ zero ++ " ~> " ++ succ
  let submitted := "(check-proof " ++ goal ++ " " ++ proof ++ "))"
  let unlicensed ← runGoal root code (table ++ "\n" ++ submitted)
  unless unlicensed.contains "(proof invalid-witness " do throw (IO.userError unlicensed)
  let result ← runGoal root code (table ++ "\n" ++ submitted) (some "internal=equational")
  unless result.contains "(proof checked " do throw (IO.userError result)
  let parse := fun text => do
    let [v] ← IO.ofExcept (MovementReceipt.parse text) | throw (IO.userError "expected one form")
    pure v
  let install := fun t => do
    let env ← parse ("(relations " ++ t ++ ")")
    IO.ofExcept (ContextualMovement.install r input (some "Converted") p env)
  let a ← install table
  let q ← parse (goal ++ ")")
  let w ← parse proof
  let row ← parse table
  let accepted ← IO.ofExcept (ReceiptGraph.checkMovement a.program [row] q w)
  unless accepted.hypotheses.isEmpty do throw (IO.userError "equational row became a raw hypothesis")
  let replacement ← install (table.replace succ zero)
  if (ReceiptGraph.checkMovement replacement.program [row] q w).isOk ||
     (ReceiptGraph.checkMovement a.program [] q w).isOk then
    throw (IO.userError "a changed or withdrawn provider accepted the old proof")
  for wrong in [proof.replace index "", proof.replace body "", proof.replace "Down" "Other",
      proof.replace (index ++ " " ++ body) (body ++ " " ++ index),
      proof.replace tuple ("(tuple " ++ zero ++ " " ++ value ++ ")")] do
    if wrong == proof || (ReceiptGraph.checkMovement a.program [row] q (← parse wrong)).isOk then
      throw (IO.userError "changed tuple or conversion accepted")
  IO.println "Dependent table row, exact argument conversions and changed authority checked"



/-- A variable that occurs only in the result stands for every value of its
sort, and the proof cites the value. A variable absent from both endpoints
requires an element of its sort as well. -/
private def omittedDomains (root : System.FilePath) : IO Unit := do
  let text := r#"Module Domains {
    Theory Bare() {
      Types { T; }
      Rewrites { Choose . x:T, y:T |- x ~> y; }
    }
    Theory Needs() {
      Types { T; U; }
      Terms { A . |- "a" : T; B . |- "b" : T; }
    }
    Theory ExtraStep() { Needs() Rewrites { Choose . x:U |- "A"() ~> "B"(); } }
    Theory ExtraLaw() { Needs() Equations { Choose . x:U |- "A"() = "B"(); } }
    Theory EnabledStep() { ExtraStep() Terms { Given . |- "given" : U; } }
    Theory EnabledLaw() { ExtraLaw() Terms { Given . |- "given" : U; } }
    Theory Made() { Needs() Terms { Mark . x:T |- "mark" x : U; } }
    Theory Scoped() {
      Needs()
      Terms { Under . ^x.p:[U -> T] |- "under" p : T; }
      Rewrites {
        Inside : if P ~> Q then "Under"(^.P) ~> "Under"(^.Q);
        Choose . r:U |- "A"() ~> "B"();
      }
    }
    Theory Composite() { Made() Rewrites { Choose . x:U |- "A"() ~> "B"(); } }
    Theory CompositeLaw() { Made() Equations { Choose . x:U |- "A"() = "B"(); } }
    Theory Derived() {
      Made()
      Judgments { val(U); }
      Inferences { Intro . |- val("Mark"("A"())); }
      Rewrites { Choose . x:U, y:U | val(x) |- "A"() ~> x; }
    }
    Theory Table() {
      Made()
      Judgments { val(U); }
      Inferences { Intro . |- val("Mark"("A"())); }
      Rewrites { Choose . x:U, y:U | val(x), "gate"(x) |- "A"() ~> x; }
    }
    Theory Higher() { Needs() Rewrites { Choose . x:U -> U |- "A"() ~> "B"(); } }
    Theory Mixed() {
      Made()
      Types { V; }
      Terms { C . |- "c" : V; }
      Rewrites { Choose . k:V, x:U, w:T |- "A"() ~> "B"(); }
    }
    Theory Reused() { Needs() Rewrites { Choose . x:U, y:U |- x ~> x; } }
    theory Bare()
  }"#
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  let input : ModuleGrammar.Files String := ⟨[],text⟩
  let raw ← CheckJudgmentSources.readText root text
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input ⟨[],raw⟩)
  let install := fun k => ContextualMovement.install r input (some k) p (.symbol "relations")
  let verify := fun k q w => do
    let inst ← IO.ofExcept (install k)
    let [query] ← IO.ofExcept (MovementReceipt.parse q) | throw (IO.userError "expected one request")
    let [answer,_] ← IO.ofExcept (MovementReceipt.parse w) | throw (IO.userError "missing proof")
    pure (ReceiptGraph.checkMovement inst.program [] query answer).isOk
  IO.FS.withTempDir fun dir => do
    let file := dir / "Domains.module"
    IO.FS.writeFile file text
    let emit := fun k q => do
      let code ← compile root file k
      let trace ← runGoal root code q
      unless ← verify k q trace do throw (IO.userError s!"lost {k} proof")
      pure trace
    let q := r#"(prove "T" ((Free "T") "x") ~> ((Free "T") "y"))"#
    let trace ← emit "Bare" q
    let replace := fun (s : String) => s.replace "\"y\"" "\"z\""
    unless ← verify "Bare" (replace q) (replace trace) do throw (IO.userError "lost a value of the result")
    if ← verify "Bare" (replace q) trace then throw (IO.userError "a proof served another result")
    let _ ← emit "Reused" r#"(prove "U" ((Free "U") "w") ~> ((Free "U") "w"))"#
    for (name,op) in [("Step","~>"),("Law","=")] do
      let query := "(prove \"T\" (\"A\") " ++ op ++ " (\"B\"))"
      let w ← emit ("Enabled" ++ name) query
      if ← verify ("Extra" ++ name) query w then throw (IO.userError "empty domain supplied a value")
    let scopedGoal := r#"(prove "T" ("Under" (x. ("A"))) ~> ("Under" (x. ("B"))))"#
    let under ← emit "Scoped" scopedGoal
    for replacement in [r#"(scope (sorts "T") (lam ^0))"#,r#"(scope (sorts "U") (lam ("A")))"#,
        r#"(scope (sorts "U" "U") (lam ^0))"#] do
      let bad := under.replace r#"(scope (sorts "U") (lam ^0))"# replacement
      if bad == under || (← verify "Scoped" scopedGoal bad) then throw (IO.userError "altered witness scope")
    let related := r#"(prove (sorts "T" "U") ("A") ~> ("Mark" ("A")))"#
    let derived ← emit "Derived" related
    let extra := r#"(inhabitant ("Mark" ("A")))"#
    unless derived.contains extra do throw (IO.userError "missing explicit domain after relation call")
    if ← verify "Derived" related (derived.replace extra "") then
      throw (IO.userError "a premise answer hid an omitted domain")
    let table := r#"(relation-table "gate" (sorts "U") (tuple ("Mark" ("A"))))"#
    let trace ← runGoal root (← compile root file "Table") (table ++ "\n" ++ related)
    let stage ← IO.ofExcept (install "Table")
    let [q] ← IO.ofExcept (MovementReceipt.parse related) | throw (IO.userError "bad request")
    let authorized := fun permission reply => do
      let rows ← IO.ofExcept (MovementReceipt.parse permission)
      let [w,_] ← IO.ofExcept (MovementReceipt.parse reply) | throw (IO.userError "bad proof")
      pure (ReceiptGraph.checkMovement stage.program rows q w).isOk
    unless ← authorized table trace do throw (IO.userError "authorized table row was lost")
    for config in ["",table.replace "\"A\"" "\"B\""] do
      if ← authorized config trace then throw (IO.userError "the answer supplied its own authority")
    for (old,new) in [("(judgment 1)","(judgment 2)"),("(parents 1)","(parents)")] do
      let altered := trace.replace old new
      if altered == trace || (← authorized table altered) then
        throw (IO.userError "a changed proof reference was accepted")
    for k in ["Composite","CompositeLaw","Higher","Mixed"] do
      let eq := k == "CompositeLaw"
      let q := "(prove \"T\" (\"A\") " ++ (if eq then "=" else "~>") ++ " (\"B\"))"
      let w ← emit k q
      let body := if k == "Higher" then "(lam ^0)" else "(\"Mark\" (\"A\"))"
      unless w.contains ("(inhabitant " ++ body ++ ")") do throw (IO.userError s!"missing witness at {k}")
      if ← verify k q (w.replace body "(\"A\")") then throw (IO.userError "ill-typed inhabitant")
      if ← verify k q (w.replace ("(inhabitant " ++ body ++ ")") "") then
        throw (IO.userError "omitted inhabitant")
  IO.println "Typed omissions, empty domains, reused operands and unassigned results checked"


/-- The result of `next-any` is a parameter of the rule. So every node is a
reply, and a proof for one reply does not serve another. -/
private def openOutputs (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let file := root / "tests/tcalc/modules/refused_unbound.module"
  let (input,docs) ← sourceFiles root file
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input docs)
  let program := (← IO.ofExcept (ContextualMovement.install r input (some "Calc") p (.symbol "relations"))).program
  let [s] := program.source.sites | throw (IO.userError "expected one directional clause")
  let .movement m := s.statement | throw (IO.userError "expected a rewrite")
  unless m.context.map Prod.fst == ["x","w"] && m.right == .fvar "w" do
    throw (IO.userError "the result is not a parameter")
  let native ← compile root file "Calc"
  let ask := fun (reply : String) => "(prove \"Node\" (\"n:next\" (\"n:a\")) ~> " ++ reply ++ ")"
  let proves := fun (query trace : String) => do
    let [request] ← IO.ofExcept (MovementReceipt.parse query) | throw (IO.userError "invalid request")
    let [witness,_] ← IO.ofExcept (MovementReceipt.parse trace) | throw (IO.userError "missing proof")
    pure (ReceiptGraph.checkMovement program [] request witness).isOk
  let replies := [r#"((Free "Node") "w")"#,r#"((Free "Node") "z")"#,r#"("n:a")"#,r#"("n:next" ("n:a"))"#]
  for reply in replies do
    let trace ← runGoal root native (ask reply)
    for other in replies do
      unless (← proves (ask other) trace) == (reply == other) do
        throw (IO.userError s!"the proof for {reply} and the reply {other}")
  let text := r#"Module Assignments {
    Theory Rules() {
      Types { Node; }
      Terms { A . |- "a" : Node; Next . x:Node |- "next" x : Node; }
      Judgments { select(Node,Node); }
      Rewrites {
        Fact . x:Node,y:Node | select(x,y) |- "Next"(x) ~> y;
        Request . x:Node,y:Node | y ~> x |- "Next"(x) ~> y;
        Answer . x:Node,y:Node | x ~> y |- "Next"(x) ~> y;
        Unused . x:Node,y:Node |- "Next"(x) ~> x;
        Open . x:Node,y:Node |- "Next"(x) ~> y;
      }
      Equations { Backwards . x:Node,y:Node |- "Next"(x) = y; }
    }
    theory Rules()
  }"#
  let raw ← CheckJudgmentSources.readText root text
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r ⟨[],text⟩ ⟨[],raw⟩)
  let host ← IO.ofExcept (ContextualMovement.install r ⟨[],text⟩ none p (.symbol "relations"))
  unless host.program.source.sites.length == 6 do throw (IO.userError "missing assignment case")
  for site in host.program.source.sites do
    let .movement row := site.statement | throw (IO.userError "expected a movement")
    let output := if row.label == "Unused" then "x" else "y"
    unless row.right == .fvar output && row.context.map Prod.fst == ["x","y"] do
      throw (IO.userError s!"a formal changed at {row.label}")
  IO.println "Every value was a reply of an open result, and all formals stayed parameters"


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
    if (ContextualMovement.install r source none p (.symbol "relations")).isOk then
      throw (IO.userError s!"malformed telescope installed at {file}")
  for (file,label) in [("AllOk","BoundOk"),("Chains","Opaque"),
      ("refused_equation_untyped","Loose"),("refused_exports","Open"),
      ("refused_ill_sorted","Swap"),("refused_rewrite_binder_sort","Exchange")] do
    let path := root / "tests/tcalc/modules/gslt" / (file ++ ".module")
    let (source,raw) ← sourceFiles root path
    let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check r source raw)
    if (ContextualMovement.install r source none p (.symbol "relations")).isOk then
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


open scoped CategoryTheory
open IndCompiler.Contextual (Offer Submission systems)

private def providerStep (root : System.FilePath) (r : ModuleGrammar.Reader) : IO Unit := do
  let file := root / "examples/IndexedGate.module"
  let original ← IO.FS.readFile file
  let text := original.replace "Judgments { view[" "Judgments { spare(Test,Test); view["
  unless original != text do throw (IO.userError "the extra provider declaration was lost")
  let view := r#"(relation-step "view" (sorts "Nat" ("TagValue" ("Zero"))) (from "Nat" 0) (to ("TagValue" ("Zero")) 1))"#
  let spare := r#"(relation-step "spare" (sorts "Test" "Test") (from "Test" 0) (to "Test" 1))"#
  let old := "(relations " ++ view ++ ")"
  let new := "(relations " ++ spare ++ " " ++ view ++ ")"
  let pick := some "Target"
  let parse := fun txt => do
    let [t] ← IO.ofExcept (MovementReceipt.parse txt) | throw (IO.userError "expected one form")
    pure t
  let raw ← CheckJudgmentSources.readText root text
  let input : ModuleGrammar.Files String := ⟨[],text⟩
  let (p,_) ← IO.ofExcept (ContextualInputs.Guided.check r input ⟨[],raw⟩)
  let s ← IO.ofExcept (IndexedApplications.ordinary r input pick p (← parse old))
  let t ← IO.ofExcept (Offer.check s (ContextualMovement.selection pick (← parse new)).providers)
  if t.addresses id then throw (IO.userError "an obsolete provider slot was accepted")
  if good : t.addresses Nat.succ then
    let lifted := t.pairAction Nat.succ ((t.addresses_iff _).mp good)
    let diagram := lifted.diagram Offer.free
    let mapped : s.language ⟶ t.submission.language := diagram.map Offer.next
    let q := r#"(prove "Test" ("Job") ~> ("Done"))"#
    let req ← parse q
    IO.FS.withTempDir fun dir => do
      let path := dir / "IndexedGate.module"
      IO.FS.writeFile path text
      let priorRun ← runGoal root (← compile root path "Target" (some old)) q
      let into ← runGoal root (← compile root path "Target" (some new)) q
      let [first,_] ← IO.ofExcept (MovementReceipt.parse priorRun) | throw (IO.userError "missing source proof")
      let [second,_] ← IO.ofExcept (MovementReceipt.parse into) | throw (IO.userError "missing target proof")
      let source ← IO.ofExcept (ReceiptGraph.checkMovement s.program [] req first)
      let target ← IO.ofExcept (ReceiptGraph.checkMovement t.program [] req second)
      let image : t.program.Claim := (systems.map mapped).map source.claim
      unless image == target.claim do throw (IO.userError "the two proofs have different conclusions")
      if closed : source.hypotheses = [] then
        have proof : RuleExecution.accepts s.program.system s.program.read [] source.claim source.lines := by
          simpa only [closed] using source.accepted
        let sent := t.packet Nat.succ ((t.addresses_iff _).mp good) source.claim source.lines proof
        let moved := sent.val
        let accepts := RuleExecution.accepts t.program.system t.program.read target.hypotheses image
        if accepts source.lines then throw (IO.userError "the original proof cited the wrong provider")
        unless accepts moved do throw (IO.userError "the reindexed source proof was lost")
        let .step x y := s.program.view source.claim | throw (IO.userError "missing observable step")
        let fire : s.program.Action := ⟨x,x,y,y,[],(source.claim,source.lines),[]⟩
        if verified : s.program.verify x y .modulo (y,[fire],[]) then
          let stage := Nat.succ
          let carried := t.evidenceAt stage .modulo (y,[fire],[])
          have _ := t.moveEvidence stage ((t.addresses_iff _).mp good) x y .modulo (y,[fire],[]) verified
          unless t.program.verify x y .modulo carried do throw (IO.userError "the action image was lost")
          if t.program.verify x y .modulo (y,[t.actionAt id fire],[]) then
            throw (IO.userError "stale service accepted")
        else throw (IO.userError "source action did not verify")
        IO.println s!"Provider moved from slot 0 to 1, {moved.length} checked lines survived, stale citation rejected"
      else throw (IO.userError "the proof introduced an assumption")
  else throw (IO.userError "valid provider extension refused")


private def guardedSources (root : System.FilePath) : IO Unit := do
  let some r := ContextualLexer.reader | throw (IO.userError "missing grammar")
  providerStep root r
  openOutputs root r
  refusalSites root r
  openingControls root r
  boundaryControls root r
  let read := fun (input : ModuleGrammar.Files String) (raw : ModuleGrammar.Files Atom) => do
    let (p,_) ← ContextualInputs.Guided.check r input raw
    return fun pick => ContextualMovement.install r input pick p (.symbol "relations")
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

def main (args : List String) : IO Unit := do
  let some location ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let root ← IO.FS.realPath location
  if let "--execute" :: file :: target :: qs := args then
    if let "--relations" :: env :: goals := qs then
      return ← execute root file target (goals.map (·,[])) (some env)
    return ← execute root file target (qs.map (·,[]))
  let allCharts := args.contains "--chart"
  let names := args.filter (· != "--chart")
  let wanted := examples.filter fun (_,_,name) => names.isEmpty || names.contains name
  for name in names do
    unless ["Members","Formations","Alternatives","Execution","Contexts","MixedPaths",
            "JudgmentModes","Computed","InferenceSchemes","ConditionalSchemes","TwoVisits","GuardedSources","OmittedDomains","EquationSites","UniverseNames","DependentAnswers",
            "SuppliedFold","Replication","Providers","ConvertedFacts"].contains name ||
        wanted.any (fun c => c.2.2 == name) do throw (IO.userError s!"unknown example {name}")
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
  if names.isEmpty || names.contains "GuardedSources" then guardedSources root
  if names.isEmpty || names.contains "OmittedDomains" then omittedDomains root
  if names.isEmpty || names.contains "EquationSites" then equationSites root
  if names.isEmpty || names.contains "UniverseNames" then universeNames root
  if names.isEmpty || names.contains "DependentAnswers" then dependentAnswers root
  if names.isEmpty || names.contains "SuppliedFold" then suppliedFold root
  if names.isEmpty || names.contains "Replication" then replication root
  if names.isEmpty || names.contains "Providers" then providers root
  if names.isEmpty || names.contains "ConvertedFacts" then convertedFacts root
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
  if names.isEmpty || names.contains "Execution" then
    executionChecks root
  if names.isEmpty || names.contains "TwoVisits" then
    twoVisits root
  if names.isEmpty || names.contains "Contexts" then
    contextChecks root
  if names.isEmpty || names.contains "MixedPaths" then
    mixedPaths root
  if names.isEmpty || names.contains "JudgmentModes" then
    judgmentModes root
  if names.isEmpty || names.contains "Computed" then
    computedChecks root
  if names.isEmpty || names.contains "InferenceSchemes" then
    inferenceSchemes root
  if names.isEmpty || names.contains "ConditionalSchemes" then
    conditionalSchemes root
  if count > 0 then IO.println s!"{count} joint inference controls passed"
