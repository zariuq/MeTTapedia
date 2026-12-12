import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameMust
import Mettapedia.GSLT.Compilation.EvaluationGuardedSourceTyping
import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameAgreement
import Mettapedia.GSLT.Compilation.EvaluationGuardedEmittedRoot
import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseControlInstallation
import Mettapedia.GSLT.Compilation.EvaluationGroundRunReceipt
import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
import Mettapedia.GSLT.Control.EvaluationFrontierWork
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! Check the printed graph-building program, its native terminal store and
work cutoff, and the reported finite or cyclic path against the source. -/
open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.ClosedPremises Reference
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../examples/evaluation/PremiseValueRoots.module" as Guest
#module_tree "../examples/evaluation/GuardedFrames.module" as FramedGuest
open private readTerm from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseWire

private def expectOk {α} : Except String α → IO α
  | .error msg => throw (IO.userError msg)
  | .ok x => pure x

private def rejectsSortChange (l : LanguageDef) (label : String) (mutate : RewriteRule → RewriteRule) : IO Unit :=
  let rows := l.rewrites.map fun rule => if rule.name == label then mutate rule else rule
  match SourceTyping.check {l with «rewrites» := rows} with
  | .error msg =>
    if msg == s!"{label}: a raw rule has a term outside its constructor sort" then pure ()
    else throw (IO.userError msg)
  | .ok _ => throw (IO.userError s!"{label}: the source checker accepted a sort change")

private def atoms (text : String) := Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text

private def form (tag : String) (fields : List Atom) := Atom.expression (.symbol tag :: fields)

private def path (g : Graph) (a : Atom) : Except String (List Pattern) := do
  let .expression items := a | throw "expected a path of physical states"
  items.mapM fun atom => do
    let .grounded (.string text) := atom | throw "expected a printed physical state"
    let [t] := g.states.filter (fun t => LanguageDef.ModuleSource.Printer.pattern [] t == text)
      | throw s!"unrecognized or ambiguous physical state {text}"
    return t

open Mettapedia.GSLT.InevitableObservation (Inevitable)
open EvaluationMachineLowering (load)
open Mettapedia.Machines.Refocusing (Configuration)
open EvaluationStructuralValues

private def frameInventory (p : EvaluationLocalWords.Program) (mode : String) (packet : Wire.Packet) : Except String Nat := do
  let some generated := Frames.emitAuthoredFrames p mode | throw "cannot resolve the authored frame inventory"
  let names := generated.map RewriteRule.name
  let actual := packet.table.rows.filter (fun r => names.contains r.name)
  unless actual.Perm generated do throw "the native frame rows differ from the source-generated inventory"
  let l := Installation.combined p.presentation packet
  for g in p.presentation.terms do
    let some ports := Frames.readPorts p mode g | throw s!"cannot read the ports of {g.label}"
    unless ports.isEmpty || (Physical.entry NativeTable.layout l g ports && Physical.resumes NativeTable.layout l g 0 ports) do
      throw s!"{g.label}: a native entry or return has a competing rule or the wrong layout"
  return generated.length

private def ordinaryMenus {p mode packet} (s : Installation.Installed p mode packet) : IO Unit := do
  let env := provider p.presentation s.service.links
  let l := Installation.combined p.presentation packet
  let n := NativeTable.layout
  let kont := Pattern.apply (n.halt "Item") []
  let summary := fun (r : RootReceipt) => (r.1,r.2.1.isEmpty,r.2.2)
  for head in ["Choose","Stuck"] do
    let t := Pattern.apply head []
    let observed := (menu env l (.apply (n.eval "Item") [t,kont])).map (namedReceipt l some)
    let expected := rootOccurrences p "Item" t kont
    unless observed.map summary == expected.map summary do
      throw (IO.userError s!"{head}: the ordinary root differs in order, results or blocking")
    if head == "Choose" then
      unless (observed.map Prod.fst) == [some "ChooseValue",some "ChooseLoop"] do
        throw (IO.userError "expected both ordinary root occurrences in declaration order")
    else unless observed.isEmpty do
      throw (IO.userError "an ordinary dead end acquired an implicit return")
  IO.println "  preserved ordinary branching and the empty root menu"

private def wins (p : EvaluationLocalWords.Program) (mode : String) (input : Pattern) (goal : Goal) :=
  Inevitable (Frames.sourceStep p mode) (Frames.sourceGoal goal) (Configuration.load input)

private def reply {p mode sort packet input g} (c : Checked p mode sort packet input g) (goal : Goal)
    (agreement : Frames.CheckedFrames c) (visits : Frames.LocalVisits p mode)
    (roots : Frames.RootsPreserve p) :
    Atom → Except String (Σ status : String,
      PLift ((if status = "yes" then wins p mode input goal else ¬ wins p mode input goal) ∧
        ∀ w, Relation.ReflTransGen (Frames.graphStep g) g.start w →
          ∃ state, Frames.readState p mode sort w = .ok state ∧ Frames.TypedState p mode sort state ∧
            state.Ready p mode))
  | .expression [.symbol "tcalc:must",.symbol "yes"] =>
    if yes : c.result goal = .yes then
      .ok ⟨"yes",⟨by simpa [wins] using (agreement.authored_must goal).mp yes,
        fun _ run => agreement.reachable_ready visits roots run⟩⟩
    else .error "native claimed universal success on a losing graph"
  | .expression [.symbol "tcalc:must",.symbol "no",.expression [.symbol "terminal",shown]] => do
    let start :: tail ← path g shown | throw "empty terminal path"
    let some ⟨z,walk⟩ := (g.follow (goal.hit sort) start tail).attach
      | throw "disabled move or premature value on the terminal path"
    if ok : start = g.start ∧ goal.hit sort z = false ∧ g.next z = ∅ then
      have no := c.terminal_replay goal (ok.1 ▸ walk) ok.2.1 ok.2.2
      have fails : ¬ wins p mode input goal :=
        fun h => no ((c.result_exact goal).mp ((agreement.authored_must goal).mpr h))
      return ⟨"terminal",⟨by simpa using fails,fun _ run => agreement.reachable_ready visits roots run⟩⟩
    else throw "the terminal receipt does not avoid the goal"
  | .expression [.symbol "tcalc:must",.symbol "no",.expression [.symbol "cycle",shown,around]] => do
    let start :: tail ← path g shown | throw "empty cycle prefix"
    let pivot :: step :: rest ← path g around | throw "the cycle must take at least one move"
    if ok : start = g.start ∧ g.follow (goal.hit sort) start tail = some pivot ∧
        g.follow (goal.hit sort) pivot (step :: rest) = some pivot then
      have no := c.cycle_replay goal (ok.1 ▸ ok.2.1) ok.2.2
      have fails : ¬ wins p mode input goal :=
        fun h => no ((c.result_exact goal).mp ((agreement.authored_must goal).mpr h))
      return ⟨"cycle",⟨by simpa using fails,fun _ run => agreement.reachable_ready visits roots run⟩⟩
    else throw "the lasso does not replay while avoiding the goal"
  | _ => throw "unexpected native must answer"

private def exercise (specification : Atom) : IO Unit := do
  let .expression [.symbol "case",.grounded (.string label),.grounded (.string tree),.grounded (.string mode),
      src,target,.grounded (.string packetFile),.grounded (.string programFile),
      .grounded (.string storeFile),.grounded (.string replyFile),.symbol expected] := specification
    | throw (IO.userError "malformed guarded observer case")
  let s ← expectOk (readTerm src)
  let goal ← expectOk (match target with
    | .symbol "any-value" => .ok Goal.anyValue
    | .expression [.symbol "value",a] => Goal.exactValue <$> readTerm a
    | _ => .error "expected a value observation")
  let p ← expectOk (if tree = "Framed" then
    EvaluationLocalWords.compileLocal FramedGuest.library FramedGuest.document mode (some tree)
    else EvaluationLocalWords.compileLocal Guest.library Guest.document mode (some tree))
  let visits ← if ok : Frames.checkVisits p mode = true then
    pure (PLift.up (Frames.checkVisits_iff.mp ok))
  else throw (IO.userError s!"{label}: source visits were outside the guarded frame class")
  let typedRoots ← expectOk (SourceTyping.check p.presentation)
  let packet ← expectOk (Wire.readText (← IO.FS.readFile packetFile))
  let installed ← expectOk (Installation.qualify p mode tree packet)
  if label == "right-first" || label == "left-first" then
    let count ← expectOk (frameInventory p mode packet)
    IO.println s!"  matched {count} emitted entry and resume rows for {mode}"
    if label == "right-first" then
      let reversed ← expectOk (EvaluationLocalWords.compileLocal FramedGuest.library FramedGuest.document "LeftFirst" (some tree))
      if (frameInventory reversed "LeftFirst" packet).isOk then
        throw (IO.userError "the frame inventory accepted the opposite visits")
      let some focus := packet.table.rows.find? (fun row => row.name == "Pair/cekFocus")
        | throw (IO.userError "the framed fixture did not emit Pair/cekFocus")
      let extra := {focus with «name» := "extraFocus"}
      let forged := {packet with table := {packet.table with rows := packet.table.rows ++ [extra]}}
      if (frameInventory p mode forged).isOk then
        throw (IO.userError "a competing frame entry passed the table check")
      IO.println "  rejected opposite visits and an additional matching entry"
      ordinaryMenus installed
  let program ← expectOk (GroundRules.readText (← IO.FS.readFile programFile))
  unless program.checked do throw (IO.userError s!"{label}: native program is outside the ground schema class")
  let output ← expectOk (atoms (← IO.FS.readFile storeFile))
  let meter ← expectOk (GroundRules.readMeter output program.budget)
  unless program.checkMeter meter do
    let expected := program.meter
    throw (IO.userError s!"{label}: native ({meter.work}, {meter.states}, {meter.outcome.map List.length}) and reference ({expected.work}, {expected.states}, {expected.outcome.map List.length}) differ")
  if expected = "altered" then
    let some facts := meter.outcome | throw (IO.userError "the mutated program must finish")
    let g ← expectOk (readGraph facts "CekState")
    if (check p mode "Term" packet installed s g).isOk then throw (IO.userError "missing physical fallback passed the reference check")
    IO.println s!"{label}: rejected a completed run with its guarded return removed"
  else
    let [answer] ← expectOk (atoms (← IO.FS.readFile replyFile)) | throw (IO.userError "expected one native must reply")
    let (observed,states) ← match meter.outcome with
      | none =>
        unless answer == form "tcalc:must" [.symbol "pending"] do throw (IO.userError "work cutoff did not stay pending")
        pure ("pending",0)
      | some facts => do
        let g ← expectOk (readGraph facts "CekState")
        let cert ← expectOk (check p mode "Term" packet installed s g)
        let generated ← expectOk (Installation.ControlTable.emitPacket p mode tree)
        let generatedInstallation ← expectOk (Installation.qualify p mode tree generated)
        let generatedCert ← expectOk (check p mode "Term" generated generatedInstallation s g)
        let agreement ← expectOk (Frames.qualify cert)
        let generatedAgreement ← expectOk (Frames.qualify generatedCert)
        if label == "right-first" then
          let interleaved ← expectOk (EvaluationLocalWords.compileLocal FramedGuest.library FramedGuest.document
            "RootBeforeFields" (some tree))
          if Frames.checkVisits interleaved "RootBeforeFields" ||
            (Installation.ControlTable.emitPacket interleaved "RootBeforeFields" tree).isOk then
            throw (IO.userError "the guarded frame class accepted a root attempt before a visit")
          IO.println "  classified a root attempt before a visit outside the guarded frame class"
          rejectsSortChange p.presentation "AlphaProof" fun rule => {rule with right := .apply "Result" [.apply "One" []]}
          rejectsSortChange p.presentation "LiftProof" fun rule => {rule with premises := rule.premises.map fun
            | .congruence input target => .congruence input (.apply "Result" [target])
            | other => other}
          IO.println "  rejected both a sort-changing rule result and a sort-changing premise target"
          let opposite ← expectOk (EvaluationLocalWords.compileLocal FramedGuest.library FramedGuest.document "LeftFirst" (some tree))
          if (Frames.readVertex opposite "LeftFirst" "Term" g g.start).isOk then
            throw (IO.userError "the right-first graph accepted the opposite opening field")
          IO.println "  rejected an opposite order with the same final value"
          let malformed := g.states.findSome? fun
            | .apply state [term,.apply frame [_sibling,outer]] =>
              if frame == NativeTable.layout.frame "Pair" 0 then
                some (.apply state [term,.apply frame [.apply "Result" [.apply "One" []],outer]])
              else none
            | _ => none
          let some saved := malformed | throw (IO.userError "expected the emitted Pair continuation")
          match Frames.readState p mode "Term" saved with
          | .error "Pair: saved operands do not fit their original fields" =>
            IO.println "  rejected a Term in an Item field of the emitted continuation"
          | _ => throw (IO.userError "the saved operand was not checked at its declared sort")
        let ⟨observed,_⟩ ← expectOk (reply cert goal agreement visits.down typedRoots.roots answer)
        let ⟨generatedReply,_⟩ ← expectOk (reply generatedCert goal generatedAgreement visits.down typedRoots.roots answer)
        unless generatedReply == observed do
          throw (IO.userError s!"{label}: source-generated table changed the must reply")
        IO.println s!"  matched native graph and reply with {generated.table.rows.length} source-generated machine rows"
        pure (observed,g.states.length)
    unless observed == expected do throw (IO.userError s!"{label}: expected {expected}, saw {observed}")
    IO.println s!"{label}: {observed}, {meter.work} work, {states} checked graph states"

open Control.AuthoredEvaluation (AnswerDemand)
open Control.FairOccurrenceEnumeration (layer)

private def occurrenceRows (p : EvaluationLocalWords.Program) (frontier : List Pattern) : Except String (List Atom) := do
  let code := EvaluationLocalWords.Payload.publicObject
  let origin := fun t => code (load NativeTable.layout "Term" t)
  let hits ← frontier.flatMapM fun t =>
    match Control.LocalStrategy.inspect p.interface "Watch" t (p.interface.word "Watch" t) with
    | .root first rest => (first :: rest).mapM fun (e,v) =>
      match e with
      | .rule i _ [] => pure (form "occ-edge" [.grounded (.int (.ofNat i)),.symbol "LNil",origin t,origin v])
      | _ => throw "expected a direct authored contraction in this frontier"
    | .value => pure [form "occ-value" [origin t,code t]]
    | .stuck => pure []
    | _ => throw "expected a complete authored root frontier"
  return hits

private def exerciseFrontiers (tables queries : List Atom) : IO Unit := do
  let p ← expectOk (EvaluationLocalWords.compileLocal Guest.library Guest.document "Watch" (some "Cycles"))
  let start := Pattern.apply "Begin" []
  let next := authoredNext p.interface "Watch"
  let report := authoredReport p.interface "Watch"
  let code := EvaluationLocalWords.Payload.publicObject
  let measured ← tables.zipIdx.mapM fun (files,i) => do
    let .expression [.grounded (.string codeFile),.grounded (.string storeFile)] := files
      | throw (IO.userError "expected the emitted rule file and native result")
    let frontier := layer next i [start]
    let prog ← expectOk (GroundRules.readText (← IO.FS.readFile codeFile))
    let native ← expectOk (GroundRules.readMeter (← expectOk (atoms (← IO.FS.readFile storeFile))) prog.budget)
    unless prog.checked && prog.checkMeter native do throw (IO.userError s!"physical computation of frontier {i} differs")
    let some rows := native.outcome | throw (IO.userError s!"frontier {i} did not settle")
    let seeds := frontier.map (fun x => form "need" [code (load NativeTable.layout "Term" x)])
    unless prog.initial.Perm seeds do throw (IO.userError "frontier origins differ from the authored prefix")
    let expected ← expectOk (occurrenceRows p frontier)
    let visible := rows.filter fun a => match a with
      | .expression (.symbol "occ-edge" :: _) | .expression (.symbol "occ-value" :: _) => true
      | _ => false
    unless visible.Perm expected.eraseDups do throw (IO.userError "the physical frontier changed a guest rule ordinal, target or value")
    return (frontier,native.work)
  unless (layer next tables.length [start]).isEmpty do throw (IO.userError "expected the complete three-frontier fixture")
  let cost := fun xs => (measured.find? (fun row => row.1 == xs)).map Prod.snd
  unless (AnswerDemand.required next cost tables.length [start]).isSome do throw (IO.userError "a frontier has no checked cost")
  let word := fun xs => xs.foldr (fun a tail => form "LCons" [code a,tail]) (.symbol "LNil")
  for query in queries do
    let .expression [.grounded (.int (.ofNat breadth)),.grounded (.int (.ofNat work)),demand,actual] := query
      | throw (IO.userError "expected one bounded answer observation")
    let count ← expectOk (match demand with
      | .symbol "all" => .ok AnswerDemand.all
      | .symbol "first" => .ok AnswerDemand.first
      | .expression [.symbol "take",.grounded (.int (.ofNat n))] => .ok (.take n)
      | _ => .error "invalid answer demand")
    let result := AnswerDemand.runWithWork next report cost work breadth [start] count
    let status := match result.status with
      | .satisfied => "satisfied"
      | .exhausted => "exhausted"
      | .pending => "pending"
    unless actual == form "tcalc:answers" [word result.answers,.symbol status] do
      throw (IO.userError s!"answers at {breadth} frontiers and {work} work differ from the authored prefix")
  IO.println s!"three occurrence frontiers at work {measured.map Prod.snd}. {queries.length} paired breadth and work observations agree"


def main : List String → IO Unit
  | [file] => do
    let cases ← expectOk (atoms (← IO.FS.readFile file))
    for example_ in cases do
      match example_ with
      | .expression [.symbol "frontiers",.expression tables,.expression queries] => exerciseFrontiers tables queries
      | _ => exercise example_
  | _ => throw (IO.userError "expected the generated observer cases")
