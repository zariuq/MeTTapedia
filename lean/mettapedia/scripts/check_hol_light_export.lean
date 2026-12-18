module

public import Mettapedia.Languages.HOLLight.SourceProfile
public import Mettapedia.Languages.HOLLight.ExportGraph
public import Mettapedia.Languages.MM0.Translation.FirstOrderPrinting

public section

open Mettapedia.Languages
open Lean Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.DefinitionAdapters

private def initial : ExportCodec.State :=
  { received := ExportReplay.empty ContextControls.coreContext
    symbols := ⟨[("fun", TypeOp.function), ("bool", TypeOp.bool)], [("=", Const.equality)]⟩ }

private def checkedSummary (state : ExportCodec.State) (events : Nat) : Json :=
  let dependencies := state.received.registered.cache.foldl
    (fun dependencies fact => dependencies ∪ fact.axioms) (∅ : Finset Sequent)
  Json.mkObj [("status", .str "Checked"), ("events", toJson events),
    ("theorems", toJson state.received.registered.cache.size),
    ("retainedReceipts", toJson state.received.registered.receipts.size),
    ("sourceNodes", toJson (state.received.receipts.foldl
      (fun n event => n + event.sourceIds.length) 0)),
    ("sourcePremiseOccurrences", toJson (state.received.receipts.foldl
      (fun n event => n + event.premiseOccurrences) 0)),
    ("objectAxioms", toJson dependencies.card)]

private def rootReadouts (state : ExportCodec.State) (path : String) : IO (Option Json) := do
  let input ← IO.FS.Handle.mk path .read
  let mut names : List String := []
  let mut readouts : Array Json := #[]
  while true do
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.toString.isEmpty then continue
    let some json := (Json.parse line).toOption | return none
    let some name := (ExportCodec.field? json "name").bind ExportCodec.string? | return none
    let some id := (ExportCodec.field? json "id").bind ExportCodec.natural? | return none
    if name ∈ names then return none
    let some index := state.received.addresses[id]? | return none
    let some fact := state.received.registered.cache[index]? | return none
    if let some claimJson := ExportCodec.field? json "theorem" then
      let some (claim, _) := ExportCodec.sequent? state.symbols claimJson | return none
      if (ExportReplay.root? state.received id claim).isNone then return none
    names := name :: names
    readouts := readouts.push (Json.mkObj [("name", toJson name), ("sourceId", toJson id),
      ("cacheIndex", toJson index), ("hypotheses", toJson fact.sequent.hyp.card),
      ("objectAxioms", toJson fact.axioms.card)])
  if readouts.isEmpty then return none
  return some (.arr readouts)

/-- Emit the original checked receipt history through the fixed-theory graph
bridge and the existing shared MM0 compiler/printer. -/
private def writeMm0Files (state : ExportCodec.State) (readouts : Json)
    (directory : String) : IO (Option Json) := do
  let some roots := ExportCodec.array? readouts | return none
  IO.eprintln "MM0: lowering admitted registered receipts"
  let some lowered := ExportGraph.lower? state.received | return none
  let sourceAxioms := ExportGraph.axioms state.received.registered.receipts.toList
  let definition := FirstOrder.validatedHolCalculus sourceAxioms
  let firstOrder := FirstOrder.holCalculus_firstOrder_axioms sourceAxioms
  IO.eprintln "MM0: assembling the fixed finite presentation"
  let presentation := MM0.Translation.CalculusSimulation.presentation definition.1 firstOrder
  IO.eprintln s!"MM0: presentation has {presentation.syntaxSignature.names.length} constructors and {presentation.rules.length} rules"
  let nodes := lowered.nodes.toList
  IO.eprintln "MM0: translating original graph nodes through A3"
  let openProofs := FirstOrder.graphLemmas (definition := definition) rfl [] nodes
  IO.eprintln "MM0: compiling chronological shared proofs"
  let mut savedEntries : Array (MM0.Kernel.Preterm × MM0.Kernel.ProofWitness) := #[]
  for entry in openProofs do
    IO.eprintln s!"MM0: compiling shared node {savedEntries.size}"
    let compiled : MM0.Kernel.Preterm × MM0.Kernel.ProofWitness :=
      (MM0.Translation.CalculusSimulation.holdsTerm entry.1,
        (MM0.Translation.FirstOrderCertificates.compile? presentation
          (MM0.Translation.CalculusSimulation.encodeOpen entry.2)).getD (.hyp 0))
    savedEntries := savedEntries.push compiled
  let saved := savedEntries.toList
  IO.FS.createDirAll directory
  let mut artifacts : Array Json := #[]
  for root in roots do
    let some name := (ExportCodec.field? root "name").bind ExportCodec.string? | return none
    let some id := (ExportCodec.field? root "sourceId").bind ExportCodec.natural? | return none
    let some index := state.received.addresses.get? id | return none
    let some original := state.received.registered.cache[index]? | return none
    let some (claim, graph) := ExportGraph.root? state.received lowered id original.sequent | return none
    if !(ProofSystem.checker (ExportGraph.finitePolicy sourceAxioms)).check claim graph then return none
    let rendered := FirstOrder.render claim
    let sourceCertificate : MM0.Translation.CalculusSimulation.LemmaCertificate :=
      (openProofs, .premise index)
    if !(MM0.Translation.CalculusSimulation.lemmaChecker
        (definition := definition) firstOrder).check rendered sourceCertificate then return none
    let certificate : MM0.Translation.CalculusSimulation.SavedCertificate :=
      (saved, MM0.Translation.CalculusSimulation.compileOpen
        (definition := definition) firstOrder (.premise index))
    if !(MM0.Translation.CalculusSimulation.savedChecker
        (definition := definition) firstOrder).check rendered certificate then return none
    IO.eprintln s!"MM0: printing checked root {name}"
    let label := "hol_root_" ++ toString artifacts.size
    let declaration : MM0.Kernel.TheoremDecl :=
      ⟨[], [], MM0.Translation.CalculusSimulation.holdsTerm rendered.1⟩
    IO.eprintln "MM0: printing specification"
    let some specification := MM0.Translation.FirstOrderPrinting.specification?
      presentation label [] declaration | return none
    IO.eprintln s!"MM0: specification printed ({specification.toUTF8.size} bytes)"
    IO.FS.writeFile (System.FilePath.mk directory / (label ++ ".mm0")) specification
    IO.eprintln "MM0: checking and printing MMU"
    let some mmu := MM0.Translation.FirstOrderPrinting.savedMmu?
      presentation label [] declaration certificate | return none
    IO.eprintln s!"MM0: MMU printed ({mmu.toUTF8.size} bytes)"
    IO.FS.writeFile (System.FilePath.mk directory / (label ++ ".mmu")) mmu
    IO.eprintln "MM0: checking and printing MM1"
    let some mm1 := MM0.Translation.FirstOrderPrinting.savedMm1?
      presentation label [] declaration certificate | return none
    IO.eprintln s!"MM0: MM1 printed ({mm1.toUTF8.size} bytes)"
    IO.FS.writeFile (System.FilePath.mk directory / (label ++ ".mm1")) mm1
    artifacts := artifacts.push (Json.mkObj [("name", toJson name), ("sourceId", toJson id),
      ("label", toJson label), ("graphNodes", toJson nodes.length),
      ("savedProofs", toJson saved.length), ("definitionAndObjectAxioms", toJson sourceAxioms.length),
      ("rootAxiomDependencies", toJson claim.axioms.card),
      ("specificationBytes", toJson specification.toUTF8.size),
      ("mmuBytes", toJson mmu.toUTF8.size), ("mm1Bytes", toJson mm1.toUTF8.size)])
  let commitments := (ExportGraph.commitments state.received.registered.receipts.toList).map fun entry =>
    Json.mkObj [("kind", toJson (match entry.kind with
        | .sourceAxiom => "source-axiom" | .constantDefinition => "constant-definition"
        | .typeDefinition => "type-definition")),
      ("sourceOrigin", toJson entry.origin.1), ("sourceId", toJson entry.origin.2),
      ("outputOrdinal", toJson entry.outputOrdinal)]
  let result := Json.mkObj [("status", toJson "CheckedMM0SavedProofs"),
    ("roots", .arr artifacts), ("commitments", toJson commitments)]
  IO.FS.writeFile (System.FilePath.mk directory / "manifest.json") (result.pretty ++ "\n")
  return some result

private def replay (policy : AxiomPolicy) [DecidablePred policy]
    (basis : ExportCodec.State) (path : String) (roots : Option String := none)
    (mm0Directory : Option String := none) : IO UInt32 := do
    let input ← IO.FS.Handle.mk path .read
    let mut state := basis
    let mut count := 0
    while true do
      let line ← input.getLine
      if line.isEmpty then break
      if line.trimAscii.toString.isEmpty then continue
      let json ← match Json.parse line with
        | .error error =>
          IO.eprintln s!"invalid JSON at event {count}: {error}"
          return 1
        | .ok json => pure json
      match ExportCodec.receive? policy state json with
      | none =>
        let sourceId := (ExportCodec.field? json "id").bind ExportCodec.natural?
        IO.eprintln s!"refused event {count}, source address {sourceId}"
        return 1
      | some next =>
        state := next
        count := count + 1
    if let some path := roots then
      match ← rootReadouts state path with
      | none =>
        IO.eprintln "refused requested roots or root conclusions"
        return 1
      | some readouts =>
        IO.println (Json.mkObj [("checkedRoots", readouts)]).compress
        if let some directory := mm0Directory then
          match ← writeMm0Files state readouts directory with
          | none =>
            IO.eprintln "refused fixed-theory graph translation, shared proof compilation or MM0 emission"
            return 1
          | some result => IO.println result.compress
    IO.println (checkedSummary state count).compress
    return 0

private def options : List String → Option (Option String × Option String × Option String)
  | [] => some (none, none, none)
  | "--theory" :: path :: rest => do
      let (theory, roots, mm0) ← options rest
      if theory.isSome then none else some (some path, roots, mm0)
  | "--roots" :: path :: rest => do
      let (theory, roots, mm0) ← options rest
      if roots.isSome then none else some (theory, some path, mm0)
  | "--mm0" :: path :: rest => do
      let (theory, roots, mm0) ← options rest
      if mm0.isSome then none else some (theory, roots, some path)
  | _ => none

def main (args : List String) : IO UInt32 := do
  let path :: flags := args | do
    IO.eprintln "usage: check_hol_light_export events.jsonl [--theory theory.json] [--roots roots.jsonl] [--mm0 directory]"
    return 2
  let some (theory, roots, mm0) := options flags | do
    IO.eprintln "invalid receiver arguments"
    return 2
  if mm0.isSome && roots.isNone then
    IO.eprintln "MM0 emission requires explicitly selected roots"
    return 2
  match theory with
  | none => replay emptyAxiomPolicy initial path roots mm0
  | some theoryPath =>
    let document ← match Json.parse (← IO.FS.readFile theoryPath) with
      | .error error =>
        IO.eprintln s!"invalid theory JSON: {error}"
        return 1
      | .ok document => pure document
    match SourceProfile.load? SourceProfile.primitiveBasis document with
    | none =>
      IO.eprintln "refused selected theory declarations or commitments"
      return 1
    | some profile => replay profile.policy profile.initial path roots mm0
