import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.Tools.Formats.GSLT.SourceFiles
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.Compilation.Correctness.Families.ConeSupport
import Mettapedia.GSLT.Compilation.Correctness.Families.StepQuestions
import Mettapedia.GSLT.Compilation.Correctness.Families.ModalQuestions
import Mettapedia.GSLT.Compilation.Correctness.Families.IncomingSlots
import Mettapedia.GSLT.Compilation.Correctness.Families.VisitPrograms
import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionsModulo
import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer

/-! Check the grammar certificate and read family expressions at a chosen
index. Install every selected source with the providers elaborated from the
file. -/

set_option autoImplicit false

open Mettapedia.Tools.Formats.GSLT
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
private def diagrams : Atom → List Atom
  | a@(.expression [.symbol "diagram",_,_,_]) => [a]
  | .expression xs => (xs.map diagrams).flatten
  | _ => []

private def controls : IO Unit := do
  let a := "(stage \"M\" \"A\")"
  let b := "(stage \"M\" \"B\")"
  let link := s!"(arrow {a} (to {b} (interpret (sorts) (operators) (judgments))))"
  for (target,step,edit,yes) in [(b,0,0,true),(a,0,0,false),(b,2,0,false),(b,0,1,false)] do
    let raw := s!"(diagram (stages {a} {b}) (presented (arrows {link} {link}) " ++
      s!"(equations (parallel {a} {b} (word 0) (word 1)))) (cone {target} " ++
      s!"(proved (routes (word {step}) (word)) (proofs (edits) (edits (use {edit} (word) (word)))))))"
    let [d] ← IO.ofExcept (SourceFiles.parse raw) | throw (IO.userError raw)
    unless (FamilyReading.readSquare d).isOk == yes do throw (IO.userError raw)

private def reindexControls (reader : ModuleGrammar.Reader)
    (lookup : String → Option Doc) (q : FamilyReading.Inquiry) : IO Unit := do
  let .expression [.symbol "fixed",square] := q.listing | throw (IO.userError "expected a fixed diagram")
  let .expression [_,.expression [_,_,b,_,_],_,_] := square | throw (IO.userError "expected A–D")
  let stay := Atom.expression [.symbol "via"]
  -- The second leg is a genuine map B → B. The two images of Other
  -- can agree only after C → D. The client's terms never mention Other.
  for (body,agrees) in [("\"Spare\"()",true),("\"Seed\"()",false)] do
    let operator := Atom.expression [.grounded (.string "Other"),.grounded (.string body)]
    let change := Atom.expression [.symbol "interpret",.expression [.symbol "sorts"],
      .expression [.symbol "operators",operator],.expression [.symbol "judgments"]]
    let leg := Atom.expression [.symbol "via",.expression [.symbol "to",b,change]]
    let legs := Atom.expression [.symbol "legs",stay,leg,stay,stay]
    let altered := {q with listing := .expression [.symbol "fixed",
      .expression [.symbol "along",square,legs,square]]}
    let p ← IO.ofExcept (Problem.prepare reader lookup altered 56)
    match p.change with
    | .ok (some change) =>
      unless agrees do throw (IO.userError "an incompatible leg was accepted")
      unless change.admitted 56 do
        throw (IO.userError "a source or component interpretation lacks its local laws")
    | .error msg =>
      unless !agrees && msg == "change of index fails on a generating arrow" do
        throw (IO.userError msg)
    | _ => throw (IO.userError "the source diagram was discarded")

private def examples := ["examples/IndexedVisits.module","examples/TwoVisits.module",
  "examples/LinkedVisits.module","examples/PermissionRows.module","examples/StepOrPath.module",
  "examples/EffectiveGrowth.module","examples/FlatGrowth.module","tests/tcalc/family_conditions.module",
  "tests/tcalc/sparse_offers.module","examples/ComposedVisits.module",
  "tests/tcalc/observation_frames.module","tests/tcalc/argument_positions.module",
  "tests/tcalc/equivalent_routes.module","tests/tcalc/binding_equations.module"]

private def checkFile (root : System.FilePath) (reader : ModuleGrammar.Reader)
    (file : String) : IO Unit := do
  let (input,raw) ← SourceFiles.sourceFiles root (root / file)
  let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check reader input raw)
  let ds ← IO.ofExcept (FamilySyntax.read docs.main)
  unless !ds.isEmpty do throw (IO.userError s!"no family declarations in {file}")
  -- Round-trip the family syntax by itself, retaining the original theory
  -- tree (including judgment and inference declarations) for installation.
  let printed := "Module Print {\n" ++ "\n".intercalate (ds.flatMap Printer.family) ++ "\n}"
  let tree ← CheckJudgmentSources.readText root printed
  let (_,again) ← IO.ofExcept (ContextualInputs.Guided.check reader ⟨[],printed⟩ ⟨[],tree⟩)
  unless ds == (← IO.ofExcept (FamilySyntax.read again.main)) do
    throw (IO.userError "the family printer changed the declaration")
  let mut qs := #[]
  for d in ds do
    if file.endsWith "sparse_offers.module" && d.name == "Delayed" then
      -- This family has a supplier with no values. Inspect only the
      -- declarations each question uses, at its first populated index.
      let localDoc := fun path => if path == file then some (⟨input,p,[]⟩ : Doc) else none
      for row in d.rows do
        let .ask name _ _ := row | continue
        let loc ← IO.ofExcept (FamilyReading.Located.find reader localDoc file d.name name)
        let q ← IO.ofExcept (loc.inquiryAt 1)
        qs := qs.push (d.name,1,q)
      continue
    -- Sample a nonconstant table at two different sizes. The general
    -- successor construction is proved in Families.EffectiveArrows.
    let indices := if file.endsWith "sparse_offers.module" then [0]
      else if file.endsWith "EffectiveGrowth.module" then [0,5] else [0,1009]
    for rank in indices do
      let questions ← IO.ofExcept (FamilyReading.read file d.name rank docs.main)
      for q in questions do qs := qs.push (d.name,rank,q)
  let inquiries := qs.toList.map (·.2.2)
  let sites ← IO.ofExcept (FamilyReading.sources inquiries)
  let objects := FamilyReading.Objects.vocabulary inquiries sites
  let mut files : List (String × FamilyReading.Document) := [(file,⟨input,p,objects⟩)]
  for site in sites do
    if (files.lookup site.file).isNone then
      let (other,tree) ← SourceFiles.sourceFiles root (root / site.file)
      let (proof,_) ← IO.ofExcept (ContextualInputs.Guided.check reader other tree)
      files := (site.file,⟨other,proof,objects⟩) :: files
  let lookup := fun path => files.lookup path
  if file == "examples/EffectiveGrowth.module" then
    -- This recognizes the generator itself, under the names that the file
    -- gives it. The induction in Chain.compile applies to every index once
    -- this finite inspection succeeds.
    for d in ds do
      for row in d.rows do
        let .ask name _ _ := row | continue
        let p ← IO.ofExcept (FamilyReading.Posed.find reader lookup file d.name name)
        let some ν := FamilyReading.GrowingTable.recognize p.form.arrows |
          throw (IO.userError s!"{d.name}.{name} does not list the arrows of a growing table")
        discard <| IO.ofExcept (FamilyReading.GrowingTable.chain ν reader lookup file)
        IO.println s!"{d.name}.{name} selected the successor diagram of {ν.theory}, with {ν.relation} at {ν.sort}"
  let mut listed := 0
  let mut batches := 0
  let mut ruleCones := 0
  let mut rules := 0
  let mut individual := 0
  let mut modalities := 0
  let mut proposals := 0
  for (family,index,q) in qs do
    if index != 0 && !(file.endsWith "sparse_offers.module" && family == "Delayed") then continue
    let .expression (.symbol kind :: _) := q.listing | throw (IO.userError "missing listing")
    let .expression (.symbol mode :: _) := q.question | throw (IO.userError "missing question")
    if file.endsWith "observation_frames.module" then
      let src ← IO.ofExcept (Cospan.Request.find reader lookup file family q.name)
      let chosen ← IO.ofExcept (src.atRank {} 8)
      let jobs ← IO.ofExcept (chosen.images.visits src.asked)
      let shape := jobs.map fun
        | .statement _ => "statement"
        | .observation (.test .compatible _) => "compatible"
        | .observation (.test .declared _) => "declared"
        | .observation (.behavior ..) => "behavior"
        | .observation (.modal ..) => "modal"
        | .observation (.cover _ _ _ xs) => s!"cover {xs.length}"
      let expected := match q.name with
        | "mixed" => ["statement","declared","compatible","statement"]
        | "closed" => ["declared"]
        | "isolated" => ["compatible","statement"]
        | "sameBehavior" | "differentBehavior" => ["behavior"]
        | "modal" => ["modal"]
        | "closedRegion" => ["cover 2"]
        | "openRegion" => ["cover 1"]
        | _ => []
      unless shape == expected do
        throw (IO.userError s!"unexpected frame or call at {q.name}: {shape}")
      listed := listed + 1
      continue
    if file.endsWith "ComposedVisits.module" then
      let src ← IO.ofExcept (Cospan.Request.find reader lookup file family q.name)
      let atIndex := if q.name == "chosen" then 1 else 0
      let t ← IO.ofExcept (src.atRank {index := atIndex} (Nat.pair 4 4))
      let some batch := t.images.batch src.asked | throw (IO.userError s!"no batch for {q.name}")
      let expected := if q.name == "single" then 1 else 2
      let [actual] := t.tip.address.indices | throw (IO.userError "expected one stage index")
      unless actual == expected && batch.questions.length == 1 do
        throw (IO.userError s!"the selected stage changed for {q.name}")
      if q.name == "indirect" then
        -- A second representative that changes only Other cannot
        -- share the continuation, even on an endpoint that ignores Other.
        let .ok (.expression [.symbol "fixed",.expression [.symbol "then-map",first,last]]) :=
          src.listing.sample file 0 | throw (IO.userError "missing composite")
        let .expression [.symbol "supported",part,.expression [.symbol "legs",a,b],dst] :=
          last | throw (IO.userError "missing second support")
        let .expression [.symbol "via",.expression [.symbol "to",toSite,
            .expression [.symbol "interpret",ts,.expression [.symbol "operators",op],js]]] := b
          | throw (IO.userError "expected one operation image")
        let extra := Atom.expression [FamilyReading.text "Other",FamilyReading.text "\"Z\"()"]
        let changed := Atom.expression [.symbol "interpret",ts,.expression [.symbol "operators",op,extra],js]
        let via := Atom.expression [.symbol "via",.expression [.symbol "to",toSite,changed]]
        let second := Atom.expression [.symbol "supported",part,.expression [.symbol "legs",a,via],dst]
        let f ← IO.ofExcept (Cospan.parseMap reader lookup (Nat.pair 4 4) first)
        let g ← IO.ofExcept (Cospan.parseMap reader lookup (Nat.pair 4 4) second)
        unless !(f.join g (Nat.pair 4 4)).isOk do
          throw (IO.userError "two incompatible routes reached the common stage")
      listed := listed + 1
      continue
    if file.endsWith "sparse_offers.module" && (q.name == "across" || q.name == "triangle") then
      let src ← IO.ofExcept (Cospan.Request.find reader lookup file family q.name)
      let t ← IO.ofExcept (src.atRank {} (Nat.pair 4 4))
      let positions := if q.name == "across" then [0,2] else [0,1]
      unless t.domain.arrows.map Prod.fst == positions && t.tip.address.indices == [1] &&
          (t.images.batch src.asked).isSome do
        throw (IO.userError s!"the cone changed generator positions for {q.name}")
      listed := listed + 1
      continue
    if file.endsWith "sparse_offers.module" && family == "Delayed" then
      if q.name == "static" || q.name == "image" then
        let src ← IO.ofExcept (Cospan.Request.find reader lookup file family q.name)
        unless (src.atRank {} 8).isOk == (q.name == "static") && (src.atRank {index := 1} 8).isOk do
          throw (IO.userError "the first offer was assumed to exist")
      else
        let p ← IO.ofExcept (FamilyReading.Posed.find reader lookup file family q.name)
        let data ← IO.ofExcept p.presentationData
        match q.name with
        | "leg" =>
          unless (p.landings 0).isEmpty && (p.landings 1).length == 1 do
            throw (IO.userError "the missing leg affected its successor")
        | "advance" =>
          unless !(p.generator 0).isOk && (data.listing.check 1 4).isSome do
            throw (IO.userError "an arrow moved into a gap")
        | "agree" =>
          unless !(p.equation 0).isOk && (data.listing.check 0 4).isSome &&
              (data.listing.check 1 4).isSome && (data.laws (Nat.pair 1 (Nat.pair 1 4))).isSome do
            throw (IO.userError "a gap in the equations changed the arrows")
        | _ => throw (IO.userError s!"unexpected delayed offer {q.name}")
      listed := listed + 1
      continue
    if file.endsWith "sparse_offers.module" then
      -- The third generator keeps its written index. Its endpoints
      -- and interpretation must still pass the ordinary formation checks.
      let p ← IO.ofExcept (FamilyReading.Posed.find reader lookup file family q.name)
      let data ← IO.ofExcept p.presentationData
      match q.name with
      | "forward" =>
        unless !(p.row .listed 1).isOk && (data.listing.check 2 56).isSome do
          throw (IO.userError "the gap changed the following arrow")
      | "join" =>
        unless !(p.form.supply file 1).isOk && (p.landings 1).isEmpty &&
            (p.landings 2).length == 1 do
          throw (IO.userError "the later representative is unavailable")
      | "branch" =>
        unless (p.landings 1).length == 1 && (p.requestAt 1).isOk do
          throw (IO.userError "an unselected definition interfered with the source")
      | _ => throw (IO.userError s!"unexpected sparse listing {q.name}")
      listed := listed + 1
      continue
    if kind == "generated" && family == "Chain" && q.name == "togetherAtOne" then
      -- A hypothesis at the first stage and its conclusion at the
      -- second enter the same caller telescope as the path request.
      let p ← IO.ofExcept (FamilyReading.Posed.find reader lookup file family q.name)
      let input ← IO.ofExcept (p.requestOf .listed 0)
      let target ← IO.ofExcept (FamilyReading.Diagram.find reader lookup p.form.arrows file 48 input.receiving)
      let R := target.receiver
      unless R.callerSlots input do throw (IO.userError "the caller slots lost their stability")
      let k := Nat.pair 0 7
      let src ← IO.ofExcept (R.sources k input)
      let b := src.support
      let off := Nat.pair 0 k
      let some chosen := (if h : ∀ i, (b.offered i off).isEmpty = false then
        some (fun i => (b.offered i off).head (List.isEmpty_eq_false_iff.mp (h i))) else none)
        | throw (IO.userError "no interpretation at a source address")
      let E := b.entrance src.address chosen
      let ws ← IO.ofExcept (E.batch input.question)
      unless ws.length == 2 && b.size == 2 do throw (IO.userError "missing part of the shared request")
      listed := listed + 1
      continue
    if kind ∈ ["generated","representatives","refinements"] && mode ∈ ["between","together"] then
      let p ← IO.ofExcept (FamilyReading.Posed.find reader lookup file family q.name)
      -- Check the hypotheses of Accepted.paths, including the actual
      -- question, source arrows and proposed representatives. The empty
      -- cone word suffices for a singleton. The other rank admits the
      -- generator of the successor chain.
      -- The parallel pair needs routes [0] and [] and one use of
      -- the equation in the second triangle. The formation bound and
      -- the rank of the cone are independent.
      let ranks := if family == "Pair" && q.name == "meeting" then
          [Nat.pair (Nat.pair 0 7) 8]
        else [0,48]
      let some reading := ranks.findSome? (fun n => p.offer (Nat.pair 0 (Nat.pair 0 n)))
        | throw (IO.userError s!"no receiving component for {family}.{q.name}")
      let a := reading.selected
      unless a.problem.batch.onlyPaths && a.diagram.strict &&
          a.problem.asks.length == (TypedDiagram.questions q.question).length do
        throw (IO.userError s!"a path, its component or its strict interpretation changed at {family}.{q.name}")
      listed := listed + 1
    unless kind == "fixed" || kind == "refinements" do continue
    let authored ← IO.ofExcept (named reader lookup file family q.name index)
    -- The two-vertex examples have one generating route into the second
    -- vertex and the empty route at that vertex. The general construction
    -- searches words and proofs of path equality in Refinement.atRank.
    let ⟨selected,request⟩ ← (show IO (Σ b, Problem reader lookup b) from do
      if kind == "refinements" then
        let edits := if family == "Pair" && q.name == "meeting" then [[],[(0,[],[])]] else []
        let c ← IO.ofExcept (Refinement.tryAt reader lookup authored (1,[[0],[]],edits) 56)
        return ⟨c.fixed,c.problem⟩
      else return ⟨authored,← IO.ofExcept (Problem.prepare reader lookup authored 56)⟩)
    if kind == "refinements" then proposals := proposals + 1
    if mode == "modal-question" then
      let observation ← IO.ofExcept (request.readModal 56)
      let sign := observation.ask.sign
      if file.endsWith "IndexedVisits.module" then
        let negative := match sign with | .pos => false | .neg => true
        unless negative == (q.name == "negative") do
          throw (IO.userError s!"the polarity changed at {family}.{q.name}")
      modalities := modalities + 1
      continue
    if mode == "observe" then
      let step ← IO.ofExcept (request.readStep 56)
      let result := step.verdict 56
      if file == "examples/StepOrPath.module" || file == "examples/IndexedVisits.module" then
        let expected := q.name == "run"
        unless result == some expected do
          throw (IO.userError s!"{family}.{q.name} expected {expected}, got {repr result}")
      if file == "examples/StepOrPath.module" && q.name == "run" then
        let d := request.diagram
        let i := d.source.readings.input ⟨0,by omega⟩
        let some h := request.plan.maps[0]? | throw (IO.userError "missing rule map")
        let some action := FamilyReading.Receiving.atRank h i.program d.receiver.program 56
          | throw (IO.userError "ill-typed rule map")
        let proper := (List.finRange i.program.root.source.sites.length).filterMap fun j =>
          if FamilyReading.Receiving.singleAt action h 56 j then
            some (i.program.root.original j).statement.name
          else none
        unless proper == ["Complete"] do throw (IO.userError s!"expected only Complete, got {proper}")
      individual := individual + 1
      continue
    if file.endsWith "binding_equations.module" then
      -- The argument of Wrap is a binder group. The raw function
      -- variable does not reduce to the lambda in the rule Bodies.
      let good := q.name == "connected"
      unless request.verified 12 && !(request.diagram.commutesModulo 12) &&
          request.diagram.commutesModulo 12 .declared == good &&
          (request.readModulo 12 .declared).isOk == good do
        throw (IO.userError s!"incorrect comparison under a binder in {q.name}")
      listed := listed + 1
      continue
    if file.endsWith "equivalent_routes.module" then
      -- A = B closes the two operator images. The equation supplies
      -- neither a mark on B nor a law about the unused constructor.
      let literal := q.name == "first" || q.name == "second"
      let eligible := literal || ["path","meeting","joined"].contains q.name
      let k := 8
      unless request.verified k && request.diagram.commutesModulo k == (q.name != "unused") &&
          request.read.isOk == literal do
        throw (IO.userError s!"unexpected route or rule image at {q.name}")
      match request.readModulo k with
      | .ok batch =>
        unless eligible && batch.length == (if q.name == "joined" then 2 else 1) do
          throw (IO.userError s!"unexpected question at {q.name}")
        batches := batches + 1
      | .error msg =>
        if eligible then throw (IO.userError s!"{q.name} failed to read with equations, {msg}")
      listed := listed + 1
      continue
    if file.endsWith "argument_positions.module" then
      -- Both maps permute the two arguments and preserve the root rule.
      -- Only the first map moves the permission to the other slot.
      let moved := q.name == "moved"
      unless request.diagram.allLinks FamilyReading.Receiving.openAt 56 == moved &&
          request.verified 56 == moved do
        throw (IO.userError s!"incorrect position for {family}.{q.name}")
      if !moved then
        unless q.name == "stayed" do throw (IO.userError s!"unknown control {q.name}")
        let .error "the route lacks an image of a declaration" := request.read
          | throw (IO.userError "the incorrect argument order was accepted or refused for another reason")
        continue
    let batch ← IO.ofExcept request.read
    unless request.verified 56 do
      throw (IO.userError s!"unresolved declaration or permission at {family}.{q.name}")
    -- Rules can acquire their inputs at later stages. Check the
    -- hypotheses of Problem.compile_rules on the supplied examples.
    if request.composable batch && request.diagram.supportsRules 56 then
      ruleCones := ruleCones + 1
    else if examples.contains file then
      throw (IO.userError s!"no interpretation of the rules at the common stage of {family}.{q.name}")
    if file == "examples/TwoVisits.module" && q.name == "after" then
      reindexControls reader lookup selected
      -- Both candidates split Call. Only one also sends the unused
      -- constructor Other to Spare as required by the route to D.
      let s := request.plan.square
      let i := s.shape.graph.point ⟨0,by omega⟩
      let some u := TypedDiagram.route s.shape.index i (s.shape.graph.point s.tip) (s.words i)
        | throw (IO.userError "missing route from A to D")
      let [_,one,two,_] := request.plan.maps | throw (IO.userError "expected four arrows")
      if request.diagram.presents u one 56 || !request.diagram.presents u two 56 then
        throw (IO.userError "the two splits no longer differ on the unused constructor")
    unless batch.length == (TypedDiagram.questions q.question).length do
      throw (IO.userError s!"the number of questions changed at {family}.{q.name}")
    batches := batches + 1
    let d := request.diagram
    for k in List.finRange request.plan.square.shape.arrows.length do
      let g := request.plan.square.shape.arrows.get k
      let src := (d.source.readings.input g.source).program
      rules := rules + src.root.source.sites.length
  if file.endsWith "binding_equations.module" && listed != 2 then
    throw (IO.userError "the two binder cases were not both inspected")
  if file.endsWith "equivalent_routes.module" && (listed != 8 || batches != 5) then
    throw (IO.userError "the route comparisons changed")
  if file.endsWith "argument_positions.module" then
    unless (qs.toList.filter (·.2.1 == 0)).map (·.2.2.name) == ["moved","stayed"] &&
        batches == 1 && ruleCones == 1 do
      throw (IO.userError "the two argument orders no longer separate the rule cones")
  if file.endsWith "IndexedVisits.module" || file.endsWith "FlatGrowth.module" then
    let count := if file.endsWith "FlatGrowth.module" then 3 else 2
    unless modalities == 3 && proposals == count do
      throw (IO.userError s!"read {modalities} modal questions and {proposals} refinements in {file}")
  let mut providerRows := #[]
  for site in sites do
    let installed ← IO.ofExcept (FamilyReading.installSite reader lookup site)
    providerRows := providerRows.push (installed.rows.map Prod.fst)
  if file == "examples/PermissionRows.module" then
    let #[[a,a'],[b]] := providerRows | throw (IO.userError s!"wrong table sizes {providerRows.map List.length}")
    unless a == a' && a != b do throw (IO.userError "the provider rows lost their site or multiplicity")
  let shapes := (qs.toList.flatMap fun q => diagrams q.2.2.listing).eraseDups
  for shape in shapes do
    let ⟨_,plan⟩ ← IO.ofExcept (FamilyReading.Receiving.diagram reader lookup shape)
    if file == "examples/TwoVisits.module" && !plan.maps.isEmpty then
      unless plan.maps.map (·.actions.length) == [0,1,1,0] &&
          plan.maps.map (·.ops.map Prod.fst) == [[],[],["Other"],["Other"]] do
        throw (IO.userError "lost a rule image or the unused operator image")
  let legs := (qs.toList.filterMap fun q => match q.2.2.listing with
    | .expression [.symbol "fixed", a@(.expression (.symbol "along" :: _))] => some a
    | _ => none).eraseDups
  for change in legs do
    let _ ← IO.ofExcept (FamilyReading.Receiving.diagram reader lookup change)
  if file == "examples/TwoVisits.module" && legs.length != 1 then
    throw (IO.userError "expected the change of index")
  if (file == "examples/EffectiveGrowth.module" && listed != 10) ||
      (file == "examples/IndexedVisits.module" && listed != 5) ||
      (file.endsWith "sparse_offers.module" && listed != 10) ||
      (file.endsWith "ComposedVisits.module" && listed != 7) ||
      (file.endsWith "observation_frames.module" && listed != 8) then
    throw (IO.userError s!"missing family requests in {file}")
  IO.println s!"{file} installed {sites.length} selections and checked {listed} listed requests, {shapes.length} distinct cones, {batches} positive batches, {ruleCones} rule cones, {individual} step questions, {modalities} modal questions, {proposals} refinements and {rules} rule images"

def main (files : List String) : IO Unit := do
  controls
  let some base ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let some reader := ContextualLexer.reader | throw (IO.userError "missing module grammar")
  let root ← IO.FS.realPath base
  for f in (if files.isEmpty then examples else files) do
    checkFile root reader f
