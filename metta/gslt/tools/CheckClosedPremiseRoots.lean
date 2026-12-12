import Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot
import Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission
import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseControlInstallation
import Mettapedia.GSLT.Compilation.EvaluationPrivateRootCompletion
import Mettapedia.GSLT.Compilation.EvaluationLocalWordFrames
import Mettapedia.GSLT.Compilation.EvaluationNativeHistoryComparison
import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! Read the guarded table emitted by CeTTa, check the installed service and
produce ordered replay cases using the independent authored evaluator. -/
open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../examples/evaluation/PremiseValueRoots.module" as Guest

private def expectOk {α} : Except String α → IO α
  | .error msg => throw (IO.userError msg)
  | .ok x => pure x

mutual
private def ruleKey : Witness → Option Lean.Json
  | .rule i _ ps => do
    let children ← premiseKeys ps
    return Lean.Json.mkObj [("ordinal",Lean.toJson i),("children",Lean.toJson children)]
  | _ => none
private def premiseKeys : List Witness → Option (List Lean.Json)
  | [] => some []
  | .premiseStep child .. :: ps => return (← ruleKey child) :: (← premiseKeys ps)
  | _ => none
end

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

mutual
private def registers : Atom → Atom
  | .expression [.symbol "var",.grounded (.string x)] => .var ("name/" ++ x)
  | .expression [.symbol "var",.grounded (.int i)] => .var ("index/" ++ toString i)
  | .expression xs => .expression (registerList xs)
  | a => a
private def registerList : List Atom → List Atom
  | [] => []
  | a :: xs => registers a :: registerList xs
end

private def checkPrinted (packet : ClosedPremises.Wire.Packet) (program : String) : Except String Nat := do
  let ast ← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource program
  let directives := ast.filter fun a => match a with
    | .expression (.symbol key :: _) => key == "store" || key == "step"
    | _ => false
  let set := Atom.expression [.symbol "store",.symbol "set"]
  let every := Atom.expression [.symbol "step",.symbol "every"]
  unless directives.Perm [set,every] do throw "export changed the store or scheduler"
  let expected ← packet.service.mapM fun r => do
    let body ← LanguageDef.ModuleSource.LbnfDecode.items r.body
    return Compilation.EvaluationLocalWords.Frames.canonical (.expression (.symbol "rule" :: .symbol r.name :: registerList body))
  let actual := ast.filterMap fun a => match a with
    | .expression (.symbol "rule" :: .symbol n :: _) =>
      if n.startsWith "cek.raw." then some (Compilation.EvaluationLocalWords.Frames.canonical a) else none
    | _ => none
  unless actual.Perm expected do throw "printed read, absence or make clauses differ from the qualified service"
  return actual.length

private def exportedOutcome (text : String) : Except String Unit := do
  let forms ← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text
  let [.expression (.symbol "outcome" :: facts)] := forms.filter (fun a => match a with
      | .expression (.symbol "outcome" :: _) => true | _ => false)
    | throw "expected a single final store from the exported query"
  let form (n : String) (xs : List Atom) := Atom.expression (.symbol n :: xs)
  let t := Pattern.apply "Join" [.apply "OnlyL" [],.apply "OnlyR" []]
  let obj := Compilation.EvaluationLocalWords.Payload.publicObject
  let tuple := form "cell" [obj t,.symbol "nil"]
  let question := form "," [.grounded (.string "CekClosedMiss/Term"),tuple]
  let value := obj (.apply "CekDone_Term" [t])
  let final := form "after" [form "at" [.symbol "nil",form "tc" [.grounded (.string "CekState")],value]]
  let receipt := form "answer" [.symbol "query",question,tuple]
  unless facts.contains final && facts.contains receipt && facts.contains (form "cek-raw-closed" [obj t]) &&
      !(facts.contains (form "cek-raw-hit" [obj t])) && !(facts.contains (form "mustFails" [])) do
    throw "the exported final store differs on the guard, raw hit, value or must query"
  unless forms.any (fun a => match a with
      | .expression (.symbol "explored" :: fields) => fields.contains (form "finished" [.grounded (.bool true)])
      | _ => false) do throw "the native run left the query open"

private def serialRace (p : Compilation.EvaluationLocalWords.Program) (schemas : List ClosedPremises.Physical.Schema) : IO Unit := do
  let pick : ClosedPremises.Physical.Header := ⟨"Pick","Term",1⟩
  let lit : ClosedPremises.Physical.Header := ⟨"OnlyR","Term",0⟩
  let arg := Pattern.apply lit.label []
  let term := Pattern.apply pick.label [arg]
  let field := [("0",arg)]
  let path : List (ClosedPremises.Physical.Op × Match.Bindings) :=
    [(.request pick,field),(.expand pick,field),(.ready lit,[]),(.close,field),
     (.ready pick,field),(.close,[("0",term)]),(.miss pick,field)]
  let mut store := [ClosedPremises.Fact.ask term]
  for (op,b) in path do
    unless schemas.contains op.schema do throw (IO.userError "the serial counterexample needs an absent rule")
    let some next := op.schema.fireOne b store | throw (IO.userError "disabled occurrence in the serial path")
    store := next
  unless store.contains (.miss term) do throw (IO.userError "the serial path did not publish a miss")
  let outcomes := Compilation.EvaluationPremiseMachine.run (Compilation.EvaluationPremiseMachine.table p.presentation) term
  unless outcomes.map Prod.snd == [.apply "Result" [arg]] do throw (IO.userError "expected the authored Literal rule to succeed")
  IO.println s!"{path.length} one-rule firings from the request publish a false miss for Pick(OnlyR)"

private def rootKeys (receipts : List ClosedPremises.Reference.RootReceipt) :
    Except String (List (Option String × List String × Pattern)) :=
  receipts.mapM fun (label,children,value) => do
    let some keys := children.mapM ruleKey | throw "a child receipt has no source rule key"
    return (label,keys.map Lean.Json.compress,value)

private def rootMenuCheck {p packet} (installed : ClosedPremises.Installation.Installed p "Inspect" packet)
    (t : Pattern) : IO Nat := do
  let .apply head args := t | throw (IO.userError "the root query needs a constructor")
  let some header := installed.service.links.find? (fun row => row.label == head)
    | throw (IO.userError s!"{head}: expected a guarded root")
  let site ← expectOk (NativeRootFallback.site p "Inspect" header.label)
  let kont := Pattern.apply (EvaluationStructuralValues.NativeTable.layout.halt header.sort) []
  let code := ClosedPremises.Installation.combined p.presentation packet
  let env := ClosedPremises.Reference.provider p.presentation installed.service.links
  let state := Pattern.apply site.stage [t,kont]
  let receipts := fun lang =>
    (ClosedPremises.Reference.menu env lang state).map
      (ClosedPremises.Reference.namedReceipt lang (ClosedPremises.Reference.publicRootName header))
  let observed ← expectOk (rootKeys (receipts code))
  let expected ← expectOk (rootKeys (ClosedPremises.Reference.rootResults p header t kont))
  unless observed == expected do
    throw (IO.userError s!"{repr t}: the emitted root changed a rule name, child proof, return or occurrence order")
  let plan ← expectOk (ClosedPremises.Reference.Frames.readPlan p "Inspect" head)
  let privateReturns ← match EvaluationPrivateRootCalls.terminal plan installed.service.program (sourceHeight t) args with
    | .root first more =>
      pure ((first :: more).map (fun ans => ClosedPremises.Reference.placeRoot header.sort kont
        (ClosedPremises.Reference.namedReceipt p.presentation some ans)))
    | .value => pure [(none,[],.apply (EvaluationStructuralValues.NativeTable.layout.ret header.sort) [t,kont])]
    | _ => throw (IO.userError s!"{repr t}: the terminal private call did not reach a root or value")
  unless (← expectOk (rootKeys privateReturns)) == expected do
    throw (IO.userError s!"{repr t}: private returns changed the ordered root menu")
  let some (sort,fields) := ConstructorEquality.Wire.signature p.presentation head
    | throw (IO.userError s!"{head}: expected a constructor signature")
  let emitted := ClosedPremises.Installation.emitGuardedBlock installed.service.program site.stage sort head fields
  let model := {p.presentation with «rewrites» := p.presentation.rewrites ++ emitted}
  let fromModel ← expectOk (rootKeys (receipts model))
  unless fromModel == observed do
    throw (IO.userError s!"{repr t}: the source-derived block and the native block offer different receipts")
  return expected.length

private def serviceControls (p : Compilation.EvaluationLocalWords.Program) (text program : String)
    (cases : List Pattern) : IO Unit := do
  let packet ← expectOk (ClosedPremises.Wire.readText text)
  let printed ← expectOk (checkPrinted packet program)
  IO.println s!"read back {printed} service clauses from the executable Transform text"
  for (what,before,after_) in [("early read","(cek-raw-closed (ap \"Join\"","(cek-raw-ready (ap \"Join\""),
      ("different scheduler","(step every)","(step one)"),("missing join","(rule cek.raw.rule.7 ","(rule replaced ")] do
    let changed := program.replace before after_
    if changed == program || (checkPrinted packet changed).isOk then throw (IO.userError s!"failed to detect printed {what}")
  let checked := ClosedPremises.Installation.qualify p "Inspect" "Proofs"
  let installed ← expectOk (checked packet)
  let service := installed.service
  let rawRows := ClosedPremises.Installation.emitRawRows p.presentation
  unless rawRows == packet.table.rows.take rawRows.length do
    throw (IO.userError "source emission changed the native raw proof ordinals or their clauses")
  let model ← expectOk (ClosedPremises.Installation.ControlTable.emitPacket p "Inspect" "Proofs")
  unless (model.service.map ClosedPremises.Wire.NativeRule.body).Perm (packet.service.map ClosedPremises.Wire.NativeRule.body) do
    throw (IO.userError "the source-generated service differs from the native Transform clauses")
  let some wire := model.wire | throw (IO.userError "cannot write the generated packet")
  let recovered ← expectOk (ClosedPremises.Wire.read wire)
  let loadedModel ← expectOk (checked recovered)
  unless loadedModel.service.physical.Perm service.physical do
    throw (IO.userError "the qualified generated and native services have different schemas")
  IO.println s!"generated and re-read all {model.table.rows.length} machine rows and {model.service.length} closure-service clauses from the source"
  let menus ← cases.mapM (rootMenuCheck installed)
  unless (← cases.mapM (rootMenuCheck loadedModel)) == menus do
    throw (IO.userError "source-generated installation changed the number of ordered receipts")
  IO.println s!"matched {menus.length} emitted and private-call root menus and {menus.sum} ordered root receipts"
  serialRace p service.physical
  IO.println s!"qualified {service.program.arms.length} source rules, {service.links.length} guarded constructors and {service.physical.length} emitted service rules"
  let refuse := fun (what : String) (s : ClosedPremises.Wire.Packet) => do
    if (checked s).isOk then throw (IO.userError s!"accepted {what}")
    IO.println s!"  rejected {what}"
  refuse "missing close rule" {packet with service := packet.service.filter (fun r => r.name != "cek.raw.close")}
  refuse "missing shared-output join" {packet with service := packet.service.filter (fun r => r.name != "cek.raw.rule.7")}
  refuse "missing guarded constructor" {packet with guards := packet.guards.drop 1}
  refuse "duplicated physical rule" {packet with service := packet.service ++ packet.service.take 1}
  let first :: _ := rawRows | throw (IO.userError "expected at least one source rule in the prefix")
  let competing := {first with «name» := "UnscopedControl"}
  refuse "enclosing rule shares a raw guest head" {recovered with table := {recovered.table with rows := recovered.table.rows ++ [competing]}}
  let omitRow := fun key => {packet with table := {packet.table with rows := packet.table.rows.filter (fun r => r.name != key)}}
  let some accept := packet.table.rows.find? (fun row => row.name == "AcceptL")
    | throw (IO.userError "missing the emitted AcceptL rule")
  let some literal := packet.table.rows.find? (fun row => row.name == "Literal")
    | throw (IO.userError "missing the emitted Literal rule")
  let swapped := packet.table.rows.map fun row =>
    if row.name == accept.name then literal else if row.name == literal.name then accept else row
  refuse "opposite guarded wrapper order" {packet with table := {packet.table with rows := swapped}}
  refuse "missing raw proof ordinal" (omitRow "CekGuest/1")
  refuse "missing unguarded competitor" (omitRow "Literal")
  refuse "missing guarded fallback" (omitRow "Join/cekClosedMiss")
  let change := fun key f => {packet with table := {packet.table with rows := packet.table.rows.map (fun r => if r.name == key then f r else r)}}
  refuse "raw guest proof uses a different result" (change "CekGuest/1" (fun r => {r with right := .apply "Leaf" []}))
  refuse "wrong child declaration context" (change "CekGuest/7" (fun r => {r with typeContext := []}))
  refuse "private step claims an opaque guest name" (change "CekGuest/0" (fun r => {r with «name» := "First"}))
  refuse "successful root loses its child premises" (change "Agree" (fun r => {r with premises := []}))
  refuse "fallback bypasses closure" (change "Join/cekClosedMiss" (fun r => {r with premises := []}))
  refuse "fallback discards its continuation" (change "Join/cekClosedMiss" (fun r => {r with right := r.left}))
  let changes := [
    ("single firing instead of every","closed-step-table set every","closed-step-table set one"),
    ("bag instead of set","closed-step-table set every","closed-step-table bag every"),
    ("absence tested before closure","(cek-raw-closed (ap \"Join\"","(cek-raw-ready (ap \"Join\""),
    ("private guard at the wrong sort","\"CekClosedMiss/Term\"","\"CekClosedMiss/Other\""),
    ("sibling proofs use independent outputs","(cek-raw-answer (var \"z\") (var \"y\"))","(cek-raw-answer (var \"z\") (var \"zAnswer\"))"),
    ("positive result omits the hit marker","(cek-raw-hit (ap \"Leaf\" nil))","(cek-raw-ready (ap \"Leaf\" nil))")]
  for (what,before,after_) in changes do
    let changed := text.replace before after_
    if changed == text then throw (IO.userError s!"mutation did not change {what}")
    match ClosedPremises.Wire.readText changed with
    | .error _ => IO.println s!"  refused {what} in the packet reader"
    | .ok s => refuse what s

private def subjects : List Pattern := Id.run do
  let atom := fun h => Pattern.apply h []
  let one := fun h t => Pattern.apply h [t]
  let seeds := ["Leaf","OnlyL","OnlyR"].map atom ++ ["L","R"].map (fun h => one "Value" (atom h))
  let xs := seeds ++ seeds.map (one "Box") ++ [one "Box" (one "Box" (atom "Leaf"))]
  return xs.flatMap (fun x => xs.map (fun y => .apply "Join" [x,y])) ++
    xs.flatMap (fun x => ["Run","Nested","Pick"].map (fun h => one h x))

def main : List String → IO Unit
  | [file,emitted,storeFile,dest] => do
    let p ← expectOk (Compilation.EvaluationLocalWords.compileLocal Guest.library Guest.document "Inspect" (some "Proofs"))
    serviceControls p (← IO.FS.readFile file) (← IO.FS.readFile emitted) subjects
    let output ← IO.FS.readFile storeFile
    expectOk (exportedOutcome output)
    for (from_,to_) in [("(finished true)","(finished false)"),("(answer query","(discarded-query"),
        ("(cek-raw-closed (ap \"Join\"","(cek-raw-hit (ap \"Join\"")] do
      let altered := output.replace from_ to_
      if output == altered || (exportedOutcome altered).isOk then throw (IO.userError "incomplete or altered final store was accepted")
    let cases ← subjects.mapM fun t => do
      let result := Compilation.NativeRootFallback.Histories.sourceWith id p "Inspect" t 100
      unless result.status == .exhausted do throw (IO.userError s!"source budget exhausted on {repr t}")
      let answers ← result.answers.mapM fun (word,v) => do
        let some keys := word.mapM ruleKey | throw (IO.userError "unexpected source proof constructor")
        return Lean.Json.mkObj [("word",Lean.toJson keys),("value",Lean.toJson (toString (Compilation.EvaluationLocalWords.Payload.publicObject v)))]
      return Lean.Json.mkObj [("input",Lean.toJson (LanguageDef.ModuleSource.Printer.pattern [] t)),("answers",Lean.toJson answers)]
    IO.FS.writeFile dest (Lean.toJson cases).compress
    IO.println s!"{cases.length} closed source queries, with full nested proof keys"
  | _ => throw (IO.userError "expected the emitted packet, Transform program, native outcome and a destination for source receipts")
