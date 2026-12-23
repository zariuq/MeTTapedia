import Mettapedia.Tools.Formats.GSLT.ModuleTree
import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality
import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationAgreement

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Read the sort parameter example through the shared module grammar.
-/

set_option autoImplicit false

namespace CheckSortParameters

namespace Examples
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../metta/gslt/module/KernelPrim.module"
#module_file "../../../metta/gslt/examples/SortParameters.module"
#module_file "../../../metta/gslt/examples/ExplicitSortArguments.module"
#module_file "../../../metta/gslt/examples/SortParameterContexts.module"
#module_file "../../../metta/gslt/examples/ImportedSortParameters.module"
#module_file "../../../metta/gslt/examples/JoinedSortParameters.module"
#module_file "../../../metta/gslt/module/Radix16.module"
#module_file "../../../metta/gslt/module/gold/SouffleDatalog/GroundKernel.module"
#module_file "../../../metta/gslt/module/CollectionIndependentMonoids.module"
#module_file "../../../metta/gslt/module/CollectionNamedSets.module"
#module_file "../../../metta/gslt/module/CollectionQuantifiedWorkflow.module"
#module_file "../../../metta/gslt/module/CollectionPetri.module"
#module_file "../../../metta/gslt/module/controls/ScopedPremises.module"
#module_file "../../../metta/gslt/module/controls/Spellings.module"
#guard Radix16.language.toOption.isSome
end Examples

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode
open SortInference
open Mettapedia.GSLT.Compilation.Correctness

abbrev SurfaceSort := SortExpr String

def namedSort {H : Sorts} {xs : List String} (s : Ty H (Parameter xs)) : SurfaceSort :=
  s.expr.subst (fun x => .param x.val)

/-- Compare the spelling of each lexical block before any library
resolution. In particular a pair of renamed application indices can
leave the eventual exported signature unchanged. -/
def checkEntry (tree : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (entry : ParametricAssembly.Entry ParametricDeclarations.Batch) : IO Unit := do
  unless (← IO.ofExcept (ParametricAssembly.spellTree tree)) = entry do
    throw <| IO.userError "the grammar and command used different declarations or application sites"

def inspect : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let tree ← CheckJudgmentSources.readTree root "../../metta/gslt/examples/SortParameters.module"
  checkEntry tree Examples.SortParameters.module
  let ctx := (← IO.ofExcept (ParametricAssembly.read [] tree)).declarations
  unless ctx = (← IO.ofExcept Examples.SortParameters.language) do
    throw (IO.userError "the command and grammar disagree on SortParameters")
  let d := ctx.signature
  unless ctx.families.map (fun f => (f.head.name, f.names.length)) =
      [("Expr",0),("Exprs",0),("Pair",2),("Opt",1),("Res",1)] do
    throw (IO.userError "sort constructors or their arities changed")
  unless d.constructors.map (·.body.label) =
      ["Atom","Nil","pr.mk","opt.none","opt.some","res.ok","Fst","Both","Missing","Gather","Bind"] do
    throw (IO.userError "the constructor declarations changed")
  let some first := d.rules.find? (fun r => r.body.label == "First")
    | throw (IO.userError "missing First")
  let ("A",a) :: _ := first.body.context | throw (IO.userError "missing term variable A")
  let .param x := a.expr | throw (IO.userError "A is a sort parameter")
  unless x.val = "A" do throw (IO.userError "wrong parameter in the type of A")
  let some gather := d.constructors.find? (fun c => c.body.label == "Gather")
    | throw (IO.userError "missing Gather")
  let [field] := gather.body.fields | throw (IO.userError "expected one field")
  let .collection .hashBag (.con "Pair" [.param a, .param b]) := field.body.expr
    | throw (IO.userError "expected a bag of pairs")
  unless a.val = "A" && b.val = "B" do throw (IO.userError "the bag's parameters changed")
  let some binder := d.constructors.find? (fun c => c.body.label == "Bind")
    | throw (IO.userError "missing Bind")
  let [_,body] := binder.body.fields | throw (IO.userError "wrong binding arity")
  let [(some "x",dom)] := body.binders | throw (IO.userError "wrong binder name")
  let .param a := dom.expr | throw (IO.userError "expected a variable domain")
  let .param b := body.body.expr | throw (IO.userError "expected a variable range")
  unless a.val = "A" && b.val = "B" do throw (IO.userError "wrong binder scope")
  let [rel] := d.judgments | throw (IO.userError "wrong judgment signature")
  unless rel.names = ["A"] && rel.body.form.label = "Seen" do
    throw (IO.userError "wrong judgment scope")
  let some proof := d.rules.find? (fun r => r.body.label == "PairSeen")
    | throw (IO.userError "missing PairSeen")
  let [.call p,.call q] := proof.body.hypotheses | throw (IO.userError "expected two hypotheses")
  unless p.args = [.fvar "a"] && q.args = [.fvar "b"] do
    throw (IO.userError "wrong ordered hypotheses")
  for site in d.rules do
    let label := site.body.label
    let .determined uses ← IO.ofExcept (check d site)
      | throw (IO.userError s!"{label} has no determined sort arguments")
    let gs ← IO.ofExcept (SortEvidence.ruleGroups d site)
    unless gs = uses.map (SortEvidence.project Subtype.val) do
      throw (IO.userError s!"{label} changed its ordered sort arguments during replay")
    let atHead := fun head => (uses.filter (fun u => u.label == head)).map
      (fun u => u.arguments.map (fun p => namedSort p.2))
    match label with
    | "Mirror" =>
      let a := SortExpr.param "A"
      let b := SortExpr.param "B"
      unless atHead "pr.mk" = [[.con "Pair" [a,b],.con "Pair" [b,a]], [a,b], [b,a]] do
        throw (IO.userError "the three pair occurrences must use distinct instances")
    | "Absent" =>
      unless atHead "opt.none" = [[.con "Expr" []]] do
        throw (IO.userError "the expected output must determine the nullary occurrence")
    | "PairSeen" =>
      unless atHead "Seen" = [[.param "A"], [.param "B"], [.con "Pair" [.param "A",.param "B"]]] do
        throw (IO.userError "the judgment occurrences must use independent instances")
    | _ => pure ()
    let ⟨sorts,rule⟩ ← IO.ofExcept (ParametricSource.elaborate d site.body)
    let env := ParametricSource.atSorts d site.body sorts
    let .ok inference := ParametricSource.contextual (ParametricSource.inference env rule)
      | throw (IO.userError "the local presentation has no hypothetical assumptions")
    let compiled := inference.compile.body
    unless compiled.read.length = site.body.hypotheses.length &&
        compiled.produce.length = 1 && compiled.take.isEmpty do
      throw (IO.userError "the number of cited hypotheses or produced judgments changed")
    IO.println s!"{label} {uses.map (·.label)}"
  if ok : ParametricSource.admitted d then
    let program := ParametricSource.family d ok
    for i in List.finRange d.rules.length do
      let code := program.compile i
      unless code.body.produce.length = 1 do throw (IO.userError "unexpected number of products")
  else throw (IO.userError "an inferred family did not compile")
  let problem ← IO.ofExcept (constraints d first.body)
  let choices ← IO.ofExcept (ParametricSource.choices problem)
  let _ :: _ :: _ := choices | throw (IO.userError "expected two sort parameters")
  let good ← IO.ofExcept (SortEvidence.replayRule d first choices)
  unless good = (← IO.ofExcept (SortEvidence.ruleGroups d first)) do
    throw (IO.userError "the principal and replayed occurrences differ")
  let .error _ := SortEvidence.replayRule d first choices.reverse
    | throw (IO.userError "sort replay accepted a modified telescope")
  let .error _ := SortEvidence.replayRule d first choices.tail
    | throw (IO.userError "sort replay accepted a truncated telescope")
  let .error _ := ParametricSource.reconstruct d first.body choices.reverse
    | throw (IO.userError "reconstruction accepted reversed sort arguments")
  let .rewriting l _ := first.body.goal | throw (IO.userError "expected a rewrite")
  let swapped := {first with body := {first.body with goal := .rewriting l (.fvar "y")}}
  let .inconsistent ← IO.ofExcept (check d swapped .sameSort)
    | throw (IO.userError "the rule cannot identify rigid A and B")
  let _ ← IO.ofExcept (ParametricSource.elaborate d swapped.body)
  let equation_ := {swapped.body with goal := .equation l (.fvar "y")}
  let .error _ := ParametricSource.elaborate d equation_
    | throw (IO.userError "an equation changed sort")
  let transition := Hypothesis.proving (.holds .step) [] none l (.fvar "y")
  let between := {first.body with hypotheses := [transition]}
  let _ ← IO.ofExcept (ParametricSource.elaborate d between)
  let .error _ := ParametricSource.elaborate d between .sameSort
    | throw (IO.userError "a same-sort step premise changed sort")
  let noneTerm := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.apply "opt.none" []
  let typedNone ← IO.ofExcept (SortEvidence.termGroups d noneTerm
    (some (.con "Opt" [.con "Expr" []])))
  unless typedNone = [("opt.none", [.con "Expr" []])] do
    throw (IO.userError "the nullary constructor lost its expected sort")
  let .error _ := SortEvidence.termGroups d noneTerm
    | throw (IO.userError "an unconstrained constructor silently acquired a sort")
  let pair := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.apply "pr.mk" [.apply "Atom" [],.apply "Nil" []]
  let read ← IO.ofExcept (SortEvidence.callGroups d ⟨"Seen",[pair]⟩)
  let a : SurfaceSort := .con "Expr" []
  let b : SurfaceSort := .con "Exprs" []
  unless read = [("Seen",[.con "Pair" [a,b]]), ("pr.mk",[a,b]), ("Atom",[]), ("Nil",[])] do
    throw (IO.userError "judgment, constructor and leaf visits have different order")
  let .error _ := SortEvidence.termGroups d pair
      (some (.con "Pair" [.con "Exprs" [],.con "Expr" []]))
    | throw (IO.userError "the reversed pair was accepted at a closed query")
  let ambiguous := {first with body := {first.body with goal := .rewriting noneTerm noneTerm}}
  let .residual (_ :: _) ← IO.ofExcept (check d ambiguous)
    | throw (IO.userError "an unconstrained sort must remain unknown")
  let some opening := d.rules.find? (fun r => r.body.label == "Open")
    | throw (IO.userError "missing Open")
  let .rewriting _ r := opening.body.goal | throw (IO.userError "expected a rewrite")
  let noBinder := {opening with body := {opening.body with
    goal := .rewriting (.apply "Bind" [.fvar "a",.fvar "f"]) r}}
  let .error _ := check d noBinder
    | throw (IO.userError "an arrow variable was accepted at a binder position")
  let .error _ := applyHead (heads ctx.families) [] "Pair" []
    | throw (IO.userError "wrong family arity accepted")
  IO.println s!"{ctx.families.length} sort declarations, {d.constructors.length} constructors, {d.judgments.length} judgment, {d.rules.length} rules"

def richer : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let tree ← CheckJudgmentSources.readTree root "../../metta/gslt/examples/SortParameterContexts.module"
  checkEntry tree Examples.SortParameterContexts.module
  let ctx := (← IO.ofExcept (ParametricAssembly.read [] tree)).declarations
  unless ctx = (← IO.ofExcept Examples.SortParameterContexts.language) do
    throw (IO.userError "the command and grammar disagree on SortParameterContexts")
  let d := ctx.signature
  unless d.rules.map (·.body.label) =
      ["Force","Bind","No","Apply","Entries","Abstract","CopySeen","Distinct"] do
    throw (IO.userError "unexpected parametric rule family")
  if ok : ParametricSource.scopedAdmitted d then
    let schemas := ParametricSource.scopedFamily d ok
    let g := schemas.instances Empty
    if ex : heads ctx.families "Expr" = some 0 then
      let e : Ty (heads ctx.families) Empty := Ty.con "Expr" [] ex
      for i in List.finRange d.rules.length do
        let inst : g.Site := ⟨i,fun _ => e⟩
        let instanceRule := g.rule inst
        let firing := (g.ruleAt inst []).compile
        unless firing.body.produce.length = 1 &&
            firing.body.read.length = instanceRule.premises.length do
          throw (IO.userError "the specialised sequent changed its arity")
        if (d.rules.get i).body.label = "Abstract" then
          let [p] := firing.body.read | throw (IO.userError "expected one read")
          unless p.context = [e] && p.head.1.length = 1 do
            throw (IO.userError "the local hypothesis or its binder escaped the compiled premise")
          unless firing.body.produce.all (fun a => a.head.1.isEmpty && a.context.isEmpty) do
            throw (IO.userError "a local hypothesis escaped to the conclusion")
    else throw (IO.userError "missing Expr")
  else throw (IO.userError "the scoped presentation did not elaborate")
  for r in d.rules do
    let label := r.body.label
    let _ ← IO.ofExcept (SortEvidence.ruleGroups d r)
    let ⟨sorts,b⟩ ← IO.ofExcept (ParametricSource.elaborate d r.body)
    let env := ParametricSource.atSorts d r.body sorts
    let source := ParametricSource.inference env b
    if label = "Abstract" then
      let [p] := source.premises | throw (IO.userError "expected one local obligation")
      unless p.binders.length = 1 && p.hypotheses.length = 1 do
        throw (IO.userError "a local hypothesis or its binder was lost")
      let .error _ := ParametricSource.contextual source
        | throw (IO.userError "a hypothetical rule cannot be used unconditionally")
    else
      let .ok inference := ParametricSource.contextual source
        | throw (IO.userError "unexpected local assumptions")
      if label = "CopySeen" && inference.compile.body.read.length ≠ 2 then
        throw (IO.userError "a repeated premise was dropped")
    if label = "Distinct" then
      let [p] := source.premises | throw (IO.userError "missing disequality")
      let .inr .apart := p.judgment.head.index
        | throw (IO.userError "disequality became an ordinary judgment")
    if label = "Entries" then
      let wrong := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.collection .vec
        [.apply "pr.mk" [.apply "Nil" [],.apply "Atom" []]] none
      let bad := {r.body with goal := .rewriting (.apply "entries" []) wrong}
      let .error _ := ParametricSource.elaborate d bad .sameSort
        | throw (IO.userError "reversed product accepted under a vector")
      let mixed := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.collection .vec
        [.apply "pr.mk" [.apply "Nil" [],.apply "Atom" []],
          .apply "pr.mk" [.apply "Atom" [],.apply "Nil" []]] none
      let .error _ := ParametricSource.elaborate d
          {r.body with goal := .rewriting (.apply "entries" []) mixed}
        | throw (IO.userError "one vector accepted two conflicting element sorts")
    if label = "Bind" then
      let .rewriting lhs _ := r.body.goal | throw (IO.userError "missing Bind")
      let bad := {r.body with goal := .rewriting lhs (.apply "res.ok" [.fvar "x"])}
      let .error _ := ParametricSource.elaborate d bad .sameSort
        | throw (IO.userError "a continuation changed its codomain")
    IO.println s!"context {label} {source.premises.length} premises"

def imported : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let parse := fun (path : String) =>
    CheckJudgmentSources.readTree root (System.FilePath.mk "../../metta/gslt" / path)
  let prim ← IO.ofExcept (LbnfDecode.decode (← parse "module/KernelPrim.module"))
  let base ← IO.ofExcept (ParametricAssembly.read [] (← parse "examples/SortParameters.module"))
  let tree ← parse "examples/ImportedSortParameters.module"
  checkEntry tree Examples.ImportedSortParameters.module
  let deps : List (String × ParametricAssembly.Dependency) :=
    [("../module/KernelPrim.module",.ordinary prim []), ("SortParameters.module",.typed base)]
  let joined ← parse "examples/JoinedSortParameters.module"
  checkEntry joined Examples.JoinedSortParameters.module
  let both ← IO.ofExcept (ParametricAssembly.read deps joined)
  unless both.declarations = (← IO.ofExcept Examples.JoinedSortParameters.language) do
    throw (IO.userError "the command and grammar disagree about the shared import")
  let entry := Examples.JoinedSortParameters.module
  let next (x : ParametricAssembly.Link) := {x with id := x.id + 1, parents := x.parents.map Nat.succ}
  let moved := {entry with nodes := entry.nodes.map (Prod.map next id)
                           checks := entry.checks.map (List.map Nat.succ)}
  let changed ← IO.ofExcept (ParametricDeclarations.read (ParametricAssembly.sources deps) moved)
  unless entry ≠ moved && both.declarations = changed.declarations do
    throw <| IO.userError "renumbering the graph should change its addresses alone"
  let shared := both.declarations.signature
  unless both.declarations.families.map (·.head.name) = ["Value","Exprs","Pair","Opt","Res"] &&
      shared.rules.map (·.body.label) =
        ["First","Mirror","Absent","Open","PairSeen","Extract","Extract"] do
    throw (IO.userError "a join changed an inherited declaration or merged two projections")
  for site in shared.rules do
    let _ ← IO.ofExcept (SortEvidence.ruleGroups shared site)
    let .ok _ := ParametricSource.site shared site
      | throw (IO.userError s!"could not reconstruct the joined {site.body.label}")
  let text ← IO.FS.readFile "../../metta/gslt/examples/JoinedSortParameters.module"
  let separate := text.replace "Right(x)" "Right(fam.Families())"
  unless separate != text do throw (IO.userError "the shared import fixture changed")
  let other ← CheckJudgmentSources.readText root separate
  let .error _ := ParametricAssembly.read deps other
    | throw (IO.userError "independent imports were merged after exporting the same name")
  IO.println "One shared import, two independent projections, seven typed rule occurrences"
  let target ← IO.ofExcept (ParametricAssembly.read deps tree)
  unless target.declarations = (← IO.ofExcept Examples.ImportedSortParameters.language) do
    throw (IO.userError "the command and grammar disagree after linking")
  let d := target.declarations.signature
  unless target.target = ["Client"] && target.declarations.families.length = 12 &&
      d.constructors.length = 36 && d.judgments.length = 1 && d.rules.length = 36 do
    throw (IO.userError s!"unexpected imported declarations {d.constructors.length} {d.rules.length}")
  for site in d.rules do
    let _ ← IO.ofExcept (SortEvidence.ruleGroups d site)
    let .ok _ := ParametricSource.site d site
      | throw (IO.userError s!"could not reconstruct {site.body.label}")
  let some initial := d.rules.find? (fun r => r.body.label == "Start")
    | throw (IO.userError "missing Start")
  let .determined uses ← IO.ofExcept (check d initial)
    | throw (IO.userError "missing type arguments")
  let images := uses.filterMap fun u =>
    if u.arguments.isEmpty then none else
    some (u.label, u.arguments.map (fun p => namedSort p.2))
  let nat : SurfaceSort := .con "Nat" []
  let expr : SurfaceSort := .con "Expr" []
  unless images = [("Pack",[.con "Pair" [nat,expr]]),("pr.mk",[nat,expr])] do
    throw (IO.userError "sort instances changed at import")
  let .error _ := ParametricAssembly.read deps.tail tree
    | throw (IO.userError "accepted an unresolved import")
  let .error _ := ParametricAssembly.read
    [("../module/KernelPrim.module",.typed base), ("SortParameters.module",.typed base)] tree
    | throw (IO.userError "accepted an import with the wrong nominal target")
  IO.println s!"{target.declarations.families.length} sort declarations, {d.constructors.length} constructors, {d.judgments.length} judgment, {d.rules.length} linked rules"

def explicitApplications : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let tree ← CheckJudgmentSources.readTree root "../../metta/gslt/examples/ExplicitSortArguments.module"
  checkEntry tree Examples.ExplicitSortArguments.module
  let c := (← IO.ofExcept (ParametricAssembly.read [] tree)).declarations
  unless c = (← IO.ofExcept Examples.ExplicitSortArguments.language) do
    throw (IO.userError "explicit instantiation changed between readers")
  let d := c.signature
  let a := SortExpr.param "A"
  let b := SortExpr.param "B"
  for r in d.rules do
    let label := r.body.label
    let uses := SortEvidence.polymorphic (← IO.ofExcept (SortEvidence.ruleGroups d r))
    let expected : SortEvidence.Groups ← match label with
      | "Failed" => pure [("res.isOk",[a]), ("res.no",[a])]
      | "Change" => pure [("res.outOrNo",[a,b]), ("res.no",[a]), ("res.no",[b])]
      | "Both" => pure [("res.isOk",[a]), ("res.no",[a]), ("res.isOk",[b]), ("res.no",[b])]
      | "Under" => pure [("hold",[a]), ("res.no",[a]), ("res.no",[a])]
      | "Again" => pure [("Seen",[.con "Res" [a]]),("res.no",[a]),
          ("Seen",[.con "Res" [b]]),("res.no",[b])]
      | _ => throw (IO.userError s!"unexpected rule {label}")
    unless uses = expected do throw (IO.userError s!"changed instance at {label}")
    let i :: rest := r.body.instances | throw (IO.userError "missing explicit occurrence")
    let .error _ := constraints d {r.body with instances := {i with arguments := []} :: rest}
      | throw (IO.userError s!"accepted a short argument list at {label}")
    let .error _ := constraints d {r.body with instances := {i with occurrence := 100} :: rest}
      | throw (IO.userError s!"accepted a nonexistent occurrence at {label}")
    let .residual _ ← IO.ofExcept
      (check d {r with body := {r.body with instances := []}})
      | throw (IO.userError s!"guessed a missing argument at {label}")
    if label = "Both" then
      let [first,second] := r.body.instances | throw (IO.userError "expected two type annotations")
      let bad := {second with occurrence := 0}
      let .inconsistent ← IO.ofExcept (check d {r with body :=
        {r.body with instances := [first,bad]}})
        | throw (IO.userError "accepted conflicting rigid arguments on the first application")
  let .error _ := ParametricDeclarations.withProviders c [("Seen",[])]
    | throw (IO.userError "external declaration shadowed a local judgment")
  let .error _ := ParametricDeclarations.withProviders c [("Other",[.con "Res" []])]
    | throw (IO.userError "external declaration used a malformed sort")
  IO.println s!"{d.rules.length} explicit instantiation examples"

def groundRules : IO Unit := do
  let l ← IO.ofExcept (Examples.GroundKernel.language.mapError reprStr)
  let r ← IO.ofExcept (TypedOccurrenceReader.read l [])
  let mut labels := []
  for i in List.finRange l.rewrites.length do
    let code ← IO.ofExcept (r.atRule i)
    let name := (l.rewrites.get i).name
    labels := name :: labels
    if name = "ApplyInstance" then
      let [.each [] (.base "DlGroundAtomData")
          (.call [] (.base "DlInference") (.base "DlInference"))] := code.formation.premises
        | throw (IO.userError "the Datalog member lost its local scope")
  unless labels.reverse = ["Membership","ApplyInstance"] do
    throw (IO.userError "the grounded Datalog rules changed")
  IO.println "Datalog membership and quantified application"

def collections : IO Unit := do
  for source in [Examples.CollectionIndependentMonoids.language,
      Examples.CollectionNamedSets.language,Examples.CollectionQuantifiedWorkflow.language,
      Examples.CollectionPetri.language] do
    let l ← IO.ofExcept (source.mapError reprStr)
    let rels ← IO.ofExcept
      ((Mettapedia.GSLT.LanguageDef.LanguageSortInference.inferLanguageSignatures l []).mapError reprStr)
    let r ← IO.ofExcept (TypedOccurrenceReader.read l rels)
    for i in List.finRange l.rewrites.length do
      let code ← IO.ofExcept ((r.atRule i).mapError fun msg => s!"{l.name} {(l.rewrites.get i).name} {msg}")
      unless code.source = l.rewrites.get i do throw (IO.userError "the statement changed")
    IO.println s!"{l.name} {l.rewrites.length} typed collection rules"

def inPlace : IO Unit := do
  let scopedCalls ← IO.ofExcept (Examples.ScopedPremiseReader.language.mapError reprStr)
  let written ← IO.ofExcept (Examples.Spellings.language.mapError reprStr)
  for (l,label,binder,expected) in
      [(scopedCalls,"ReadBody","Key",["body","next"]),(written,"Cong","Name",["S","T"])] do
    let reading ← IO.ofExcept (TypedOccurrenceReader.read l [])
    let mut found := false
    for i in List.finRange l.rewrites.length do
      if (l.rewrites.get i).name != label then continue
      found := true
      let code ← IO.ofExcept (reading.atRule i)
      for name in expected do
        let some (bs,_) := code.formation.locals.lookup name
          | throw (IO.userError s!"{label} lost {name}")
        unless bs = [.base binder] do
          throw (IO.userError s!"{label} read {name} in the wrong capture context")
      let [.call bs ..] := code.formation.premises
        | throw (IO.userError s!"{label} lost the in-place premise")
      unless bs = [.base binder] do throw (IO.userError s!"{label} used the wrong child context")
    unless found do throw (IO.userError s!"missing {label}")
    IO.println s!"{label} preserves {binder}"

#eval inPlace
#eval collections
#eval groundRules
#eval inspect
#eval explicitApplications
#eval richer
#eval imported

end CheckSortParameters
