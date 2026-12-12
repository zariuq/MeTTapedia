import Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPortCoverage

/-! Replay the compiled palette fixture at its recorded slice boundaries. -/

set_option autoImplicit false

open TCalcSpec (Term)
open TCalcSpec.Notation (Sx readSx)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls (Request Judgment)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedReturnReplay
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts (Receipt FreshChecks)
open Mettapedia.GSLT.Compilation.Hosting.EngineStep
open AuthoredGrounding (Observation ObservedPremise Witness)
open AuthoredPaper (Paper Capture)

private def atom (name : String) : Term := .app name []
private def args (terms : List Term) : Term := .app "arguments" terms
private def symbol (name : String) : Term := args [atom name]

private structure Theory where
  paper : Paper
  capture : Capture paper

private def fixture (text : String) : Except String Theory := do
  let installed ← AuthoredPortCoverage.install text
  let paper := installed.val
  let some capture := paper.capture [.app "read-nested-colour" [atom "First", atom "Key1"],
    .app "read-nested-colour" [atom "Key1", atom "Blue"]] | throw "invalid colour provider ports"
  return ⟨paper, capture⟩

private def charge : Work
  | _, .enter _ | _, .cite .. => 1
  | _, .push (_, mode, _) => if mode = 17 ∨ mode = 18 then 1 else 0
  | _, _ => 0

private def nat : Sx → Option Nat
  | .atom n => n.toNat?
  | _ => none

private def term (sx : Sx) : Option Term := readSx [] [] sx

private def assumption : Sx → Option (Nat × Judgment)
  | .list "fact" [family, mode, input, output] => do
    return (← nat family, ← nat mode, ← term input, ← term output)
  | _ => none

private def request (paper : Paper) : Sx → Option Request
  | .list "request" [.atom key, input, .list "scope" facts] => do
    let mode ← match key.toNat? with
      | some mode => if mode < paper.modeCount then some mode else none
      | none => paper.hostIndex key
    return (← facts.mapM assumption, mode, ← term input)
  | _ => none

private structure SelectedClause where
  index : Nat
  written : Array Nat

private structure Frame where
  request : Request
  entry : Option Nat
  clause : Option SelectedClause := none
  observed : List ObservedPremise := []

private structure Window where
  allowance : Nat
  paid : Nat
  endAt : Nat

private structure Proof where
  root : Request
  frames : List Frame
  moves : Array (Option Move)
  windows : Array Window := #[]
  usedEarlier : Nat
  evidence : Array Receipt := #[]
  witnesses : Array Witness := #[]
  succeeded : Option (Term × Nat) := none

private def Proof.start (root : Request) (usedEarlier : Nat) : Proof :=
  {root, frames := [{request := root, entry := some 0}], moves := #[none], usedEarlier}

private def Proof.call (proof : Proof) (q : Request) : Proof :=
  {proof with frames := {request := q, entry := none} :: proof.frames, moves := proof.moves.push (some (.push q))}

private def Proof.enter (proof : Proof) : Option Proof := do
  let ⟨q, none, none, []⟩ :: tail := proof.frames | none
  let frame : Frame := {request := q, entry := some proof.moves.size}
  return {proof with frames := frame :: tail, moves := proof.moves.push none}

private def Proof.selectClause (paper : Paper) (proof : Proof) (label : String) : Option Proof := do
  let ⟨q, some entry, _, _⟩ :: tail := proof.frames | none
  let index ← paper.clauseIndex q.2.1 label
  let written ← paper.premisePositions index
  -- The gate can skip head tests and guards before an abandoned call.
  if proof.moves.size != entry + 1 then none else
    let frame : Frame := {request := q, entry := some entry, clause := some ⟨index, written⟩}
    return {proof with frames := frame :: tail}

private def Proof.openPremise (proof : Proof) (written prepared : Nat) : Option Proof := do
  let frame :: tail := proof.frames | none
  let clause ← frame.clause
  if clause.written[prepared]? != some written then none else
    return {proof with frames := {frame with observed := ⟨prepared, []⟩ :: frame.observed} :: tail}

private def Proof.observe (proof : Proof) (event : Observation) : Option Proof := do
  let parent :: tail := proof.frames | none
  let first :: earlier := parent.observed | none
  let observed := {first with replies := event :: first.replies} :: earlier
  return {proof with frames := {parent with observed} :: tail}

private def Proof.close (proof : Proof) (value : Option Term) (work : Option Nat) :
    Option Proof := do
  let ⟨q, some slot, selected, groups⟩ :: tail := proof.frames | none
  if tail.isEmpty != work.isSome then none else
    match value, work with
    | none, none => some {proof with frames := tail}
    | none, some _ => none
    | some result, _ => do
      let clause ← selected
      let observations := groups.reverse.map fun group => {group with replies := group.replies.reverse}
      let ticket := Ticket.mk (.inr proof.witnesses.size) result
      let moves := (proof.moves.set! slot (some (.enter ticket))).push (some (.yield result))
      let settled :=
        {proof with frames := tail, moves, witnesses := proof.witnesses.push ⟨.clause clause.index, observations⟩}
      match work with
      | none =>
        ({settled with moves := moves.push (some (.pop result))}).observe (.reply (q.2.1, q.2.2, result))
      | some paid => some {settled with succeeded := some (result, paid)}

private def Proof.leaf (proof : Proof) (isAssumption : Bool) (q : Request) (value : Term) : Option Proof := do
  let judgment : Judgment := (q.2.1, q.2.2, value)
  let proof ← proof.observe (.reply judgment)
  let mut evidence := proof.evidence
  let mut witnesses := proof.witnesses
  let mut moves := proof.moves.push (some (.push q))
  if isAssumption then
    let address := evidence.findIdx? fun r => r.request = q ∧ r.judgment.2.2 = value
    let index := address.getD evidence.size
    if address.isNone then do
      let some (family, _) := q.1.find? (fun (_, fact) => fact = judgment) | none
      evidence := evidence.push ⟨.inl family, q.1, judgment, [], [], [], []⟩
    moves := moves.push (some (.cite index q value))
  else
    moves := (moves.push (some (.enter ⟨.inr witnesses.size, value⟩))).push (some (.yield value))
    witnesses := witnesses.push ⟨.host, []⟩
  return {proof with evidence, witnesses, moves := moves.push (some (.pop value))}

private def Proof.cut (proof : Proof) (allowance spent depth : Nat) : Option Proof := do
  if depth != proof.frames.length - 1 ∨ spent < proof.usedEarlier then none else
    let window : Window :=
      ⟨allowance - proof.usedEarlier, spent - proof.usedEarlier, proof.moves.size⟩
    return {proof with windows := proof.windows.push window, usedEarlier := 0}

private def Proof.check (theory : Theory) (proof : Proof) (delivered : Term) : Option (Nat × Nat) := do
  let some (result, activated) := proof.succeeded | none
  if result != delivered then none else
    let tape ← proof.moves.mapM id
    let mut start := 0
    let mut slices : List Slice := []
    for window in proof.windows do
      let moves := (tape.extract start window.endAt).toList
      slices := ⟨window.allowance, window.paid, moves⟩ :: slices
      start := window.endAt
    if start != tape.size then none else
      let plan := AuthoredGrounding.plan theory.paper.signature theory.paper.clauses
        theory.capture.facts proof.witnesses
      let paid ← ScopedReturnReplay.check plan (FreshChecks.empty plan) proof.evidence.toList charge
        slices.reverse proof.root delivered
      if paid = activated then some (proof.root.2.1, paid) else none

private structure Trial where
  proof : Option Proof := none
  within : Option Nat := none
  total : Nat := 0
  deepest : Nat := 0
  done : Bool := false
  result : Option (Nat × Nat × Nat) := none

private def Trial.edit (trial : Trial) (edit : Proof → Option Proof) : Option Trial := do
  let proof ← trial.proof
  return {trial with proof := some (← edit proof)}

private def Trial.event (theory : Theory) (allowance : Nat) (trial : Trial) : Sx → Option Trial
  | .list "offer" [] =>
    if trial.within.isNone && !trial.done then some {trial with within := some 0} else none
  | .list "work" [] => do
    let within ← trial.within
    return {trial with within := some (within + 1)}
  | .list "activation" [q] => do
    let spent ← trial.within
    if spent = 0 then none else
      some {trial with proof := some (Proof.start (← request theory.paper q) (spent - 1))}
  | .list "call" [q] => do
    let q ← request theory.paper q
    trial.edit fun p => some (p.call q)
  | .list "entry" [] => trial.edit Proof.enter
  | .list "clause" [.atom label] =>
    trial.edit fun p => p.selectClause theory.paper label
  | .list "premise" [written, prepared] => do
    let written ← nat written
    let prepared ← nat prepared
    trial.edit fun p => p.openPremise written prepared
  | .list "return" [v] => do
    let value ← if let .atom "refused" := v then some none else some <$> term v
    trial.edit fun p => p.close value none
  | .list "empty" [] =>
    trial.edit fun p => ({p with moves := p.moves.push (some .test)}).observe .empty
  | .list kind [q, output] =>
    if kind = "assumption" ∨ kind = "host" then do
      let request ← request theory.paper q
      let value ← term output
      trial.edit fun p => p.leaf (kind == "assumption") request value
    else if kind = "publish" then do
      let value ← term q
      let paid ← nat output
      trial.edit fun p => p.close (some value) (some paid)
    else if kind = "delivery" then do
      let delivered ← term q
      let observed ← nat output
      if !trial.done ∨ trial.within.isSome ∨ trial.result.isSome ∨ observed != trial.total then none else
        let (mode, paid) ← Proof.check theory (← trial.proof) delivered
        return {trial with result := some (mode, paid, observed)}
    else none
  | .list "slice" [used, frames, .atom status] => do
    let spent ← nat used
    let depth ← nat frames
    let within ← trial.within
    let done := status == "done"
    if within != spent ∨ allowance < spent ∨
        (!done ∧ (status != "pending" ∨ spent != allowance)) then none else
      let proof ← trial.proof.mapM fun p => p.cut allowance spent depth
      return { trial with
        proof
        within := none
        total := trial.total + spent
        deepest := max depth trial.deepest
        done }
  | _ => none

private def verifyTrial (theory : Theory) (sx : Sx) : Except String (Nat × Nat × Nat × Nat) := do
  let .list "trial" (.atom quantum :: events) := sx | throw "expected a retained trial"
  let some allowance := quantum.toNat? | throw "invalid work allowance"
  let mut state : Trial := {}
  for (event, index) in events.zipIdx do
    let some after := state.event theory allowance event
      | throw s!"allowance {allowance}, rejected event {index + 1}"
    state := after
  let some (mode, paid, observed) := state.result | throw "trace ends before a checked delivery"
  if mode = 20 && allowance = 1 && state.deepest < 5 then throw "missing deep suspension"
  return (allowance, mode, paid, observed)

private def replaceFirst (change : Sx → Option Sx) : List Sx → List Sx
  | [] => []
  | first :: later =>
    match change first with
    | some moved => moved :: later
    | none => first :: replaceFirst change later

private def moveEntryPastCut : List Sx → List Sx
  | .list "entry" [] :: .list "clause" clause :: .list "premise" port ::
      .list "slice" fields :: .list "offer" [] :: later =>
    .list "slice" fields :: .list "offer" [] :: .list "entry" [] ::
      .list "clause" clause :: .list "premise" port :: later
  | first :: later => first :: moveEntryPastCut later
  | [] => []

private def changeOutsidePort (written prepared : String) : List Sx → List Sx
  | .list "clause" [.atom "outside-colour"] :: .list "premise" [.atom "1", .atom "1"] :: later =>
    .list "clause" [.atom "outside-colour"] :: .list "premise" [.atom written, .atom prepared] :: later
  | first :: later => first :: changeOutsidePort written prepared later
  | [] => []

private def scheduledControls : Sx → List (String × Sx)
  | .list "trial" (.atom quantum :: events) =>
    [("substituted clause", .list "trial" (.atom quantum :: replaceFirst (fun
        | .list "clause" [.atom "outside-colour"] => some (.list "clause" [.atom "outside-refused"])
        | _ => none) events)),
     ("duplicate prepared premise position", .list "trial" (.atom quantum :: changeOutsidePort "1" "2" events)),
     ("altered written premise position", .list "trial" (.atom quantum :: changeOutsidePort "0" "1" events))]
  | _ => []

private def controls (sx : Sx) : List (String × Sx) :=
  match sx with
  | .list "trial" (.atom quantum :: events) =>
    let changed (edit : Sx → Option Sx) : Sx := .list "trial" (.atom quantum :: replaceFirst edit events)
    [("different scoped request", changed fun
        | .list "assumption" [.list "request" [mode, input, .list "scope" (_ :: _) ], output] =>
          some (.list "assumption" [.list "request" [mode, input, .list "scope" []], output])
        | _ => none),
     ("wrong host result", changed fun
        | .list "host" [q, _] => some (.list "host" [q, .list "arguments" [.atom "Red"]])
        | _ => none),
     ("changed paid work", changed fun
        | .list "slice" [.atom "1", frames, status] => some (.list "slice" [.atom "0", frames, status])
        | _ => none),
     ("return fed to the wrong parent", changed fun
        | .list "return" [.list "arguments" _] => some (.list "return" [.list "arguments" []])
        | _ => none),
     ("same total with an entry in the wrong slice", .list "trial" (.atom quantum :: moveEntryPastCut events))]
  | _ => []

private def contextOrder : Bool :=
  let plan := AuthoredGrounding.plan ⟨#[], 0, #[]⟩ #[] [] #[]
  let first : Judgment := (6, symbol "A", symbol "First")
  let second : Judgment := (6, symbol "B", symbol "Second")
  let written := [(0, first), (0, second)]
  let stored := written.reverse
  let evidence : List Receipt := [⟨.inl 0, stored, first, [], [], [], []⟩]
  let slice : Slice := ⟨1, 1, [.cite 0 (stored, 6, symbol "A") (symbol "First")]⟩
  let checked context := ScopedReturnReplay.check plan (FreshChecks.empty plan) evidence charge
    [slice] (context, 6, symbol "A") (symbol "First")
  checked written == some 1 && checked [(0, first)] == none

private def readerControls : Option Unit := do
  let installed ← (AuthoredPortCoverage.install
    "(mode any (in $a $b)) (infer independent --- (any $_ $_))
     (mode keep (in $v) (out $v)) (infer identity --- (keep $v $v))
     (signature (carrier spine pair end) (carrier args vector) (carrier set set))
     (mode member (in $x))
     (mode collection (in $x $xs))
     (infer locals (each $x $xs (member $x) :carrier pair) --- (collection $x $xs))
     (mode vector-members (in $xs))
     (infer vector (each $x $xs (member $x) :carrier vector) --- (vector-members $xs))
     (mode set-members (in $xs))
     (infer canonical (each $x $xs (member $x) :carrier set) --- (set-members $xs))
     (mode empty (in $x))
     (mode call-empty (in $x))
     (infer named (empty $x) --- (call-empty $x))").toOption
  let paper := installed.val
  let check index observed mode input output :=
    (AuthoredGrounding.plan paper.signature paper.clauses [] #[⟨.clause index, observed⟩]
      0 ([], mode, input) output).isSome
  let one index replies mode := check index [⟨0, replies⟩] mode
  let identity : Term := .lam (.bvar 0)
  let members := .app "pair" [atom "A", .app "pair" [atom "A", .app "pair" [atom "B", atom "end"]]]
  let a := Observation.reply (2, symbol "A", args [])
  let b := Observation.reply (2, symbol "B", args [])
  if !(check 0 [] 0 (args [atom "A", atom "B"]) (args [])) then none else
    if !(check 1 [] 1 (args [identity]) (args [identity])) ||
        check 1 [] 1 (args [.bvar 0]) (args [.bvar 0]) then none else
      let input := args [atom "outer", members]
      let vector := args [.app "vector" [atom "B", atom "A", atom "B"]]
      let set := args [.app "set" [atom "B", atom "A", atom "B"]]
      let noMembers := args [atom "outer", atom "end"]
      if one 2 [a, a, b] 3 input (args []) && !(one 2 [a, b] 3 input (args [])) &&
          one 2 [] 3 noMembers (args []) && !(check 2 [] 3 noMembers (args [])) &&
          one 3 [b, a, b] 4 vector (args []) && !(one 3 [a, b] 4 vector (args [])) &&
          one 4 [a, b] 5 set (args []) && !(one 4 [b, a, b] 5 set (args [])) &&
          one 5 [.reply (6, symbol "A", args [])] 7 (symbol "A") (args []) then some () else none

def main (argv : List String) : IO Unit := do
  let [sourcePath, tracePath, variantPath, variantTracePath, scheduledPath, scheduledTracePath] := argv
    | throw (IO.userError "expected the three paper programs and their return reports")
  let source ← IO.FS.readFile sourcePath
  let theory ← IO.ofExcept (fixture source)
  let #[.admit save, .step replaceInputs replace, .step mergeInputs merge] := theory.paper.commands
    | throw (IO.userError "the three declared commands were lost")
  unless save.name == "save" && replace.name == "replace" && replaceInputs.length == 2 &&
      merge.name == "merge" && mergeInputs.length == 3 &&
      !(theory.paper.written.any fun rule => ["save", "replace", "merge"].contains rule.name) do
    throw (IO.userError "a command trigger or rule was misclassified")
  if let .ok _ := AuthoredPortCoverage.install (source ++ "\n(admit-step missing $x)") then
    throw (IO.userError "accepted an admission command without a source rule")
  if let .ok _ := AuthoredPortCoverage.install (source ++ "\n(admit-step merge $x)") then
    throw (IO.userError "accepted a second trigger for the same source rule")
  if let .ok _ := AuthoredPortCoverage.install (source ++ "\n(admit-step here $x)") then
    throw (IO.userError "a command trigger took over a judgment")
  let trace ← IO.FS.readFile tracePath
  let some (.list "retained-returns" trials) := TCalcSpec.Text.parseText trace
    | throw (IO.userError "invalid retained returns report")
  let verified ← IO.ofExcept (trials.mapM (verifyTrial theory))
  unless verified = [(1, 19, 9, 13), (1, 20, 45, 53), (2, 19, 9, 13), (2, 20, 45, 53),
      (7, 19, 9, 13), (7, 20, 45, 53)] do
    throw (IO.userError s!"unexpected proof or work: {verified}")
  for (label, altered) in trials.head?.toList.flatMap controls do
    if let .ok _ := verifyTrial theory altered then throw (IO.userError s!"accepted {label}")
  let some (.list "retained-returns" (altered :: _)) := TCalcSpec.Text.parseText (trace.replace "Blue" "Red")
    | throw (IO.userError "could not construct the altered palette")
  if let .ok _ := verifyTrial theory altered then throw (IO.userError "accepted a consistently altered palette")
  unless contextOrder do throw (IO.userError "context permutation or extra assumption check failed")
  let renamed ← IO.ofExcept (fixture (source.replace "$marker" "$observed_marker"))
  unless (← IO.ofExcept (trials.mapM (verifyTrial renamed))) = verified do
    throw (IO.userError "changing a rule variable's spelling changed its proof")
  let changed := source.replace "(with (Local $x First) (local-key $x $key))"
    "(with (Local $x Second) (local-key $x $key))"
  unless changed != source do throw (IO.userError "could not construct the changed assumption")
  let changedTheory ← IO.ofExcept (fixture changed)
  if let .ok _ := verifyTrial changedTheory trials[0]! then
    throw (IO.userError "accepted the original trace against the changed assumption")
  let variantSource ← IO.FS.readFile variantPath
  let variant ← IO.ofExcept (fixture variantSource)
  let some (.list "retained-returns" revised) := TCalcSpec.Text.parseText (← IO.FS.readFile variantTracePath)
    | throw (IO.userError "invalid revised return report")
  unless (← IO.ofExcept (revised.mapM (verifyTrial variant))) = verified do
    throw (IO.userError "the revised member request changed the result or work")
  if let .ok _ := verifyTrial variant trials[1]! then
    throw (IO.userError "accepted the original trace against the revised rule")
  if let .ok _ := verifyTrial theory revised[1]! then
    throw (IO.userError "accepted the revised trace against the original rule")
  let scheduledSource ← IO.FS.readFile scheduledPath
  let scheduled ← IO.ofExcept (fixture scheduledSource)
  let scheduledTrace ← IO.FS.readFile scheduledTracePath
  let some (.list "retained-returns" rescheduled) := TCalcSpec.Text.parseText scheduledTrace
    | throw (IO.userError "invalid rescheduled return report")
  unless (scheduledTrace.splitOn "(clause outside-colour)\n(premise 1 1)\n(premise 1 2)\n(premise 2 4)").length > 1 &&
      (scheduledTrace.splitOn "(clause outside-refused)").length > 1 do
    throw (IO.userError "fixture did not exercise the reordered premise and refused clause")
  unless (← IO.ofExcept (rescheduled.mapM (verifyTrial scheduled))) = verified do
    throw (IO.userError "the reordered program changed the result or work")
  let wrongEquality ← IO.ofExcept (fixture (scheduledSource.replace "(= $key Key1)" "(= $key Red)"))
  if let .ok _ := verifyTrial wrongEquality rescheduled[1]! then
    throw (IO.userError "replayed a return after its affirmative equality guard was changed")
  for (label, altered) in rescheduled.head?.toList.flatMap scheduledControls do
    if let .ok _ := verifyTrial scheduled altered then throw (IO.userError s!"accepted {label}")
  unless (theory.paper.capture [.app "nested-palette" [atom "A", atom "Key1", atom "Blue"]]).isNone do
    throw (IO.userError "an inferred result was admitted as a host fact")
  unless readerControls.isSome do
    throw (IO.userError "paper grounding failed the wildcard, binder, or repeated-member control")
  IO.println "Eighteen native runs replayed against their authored rules at the actual work cuts."
  IO.println "The revised program achieved the same results and work, and the proof traces could not be swapped."
  IO.println "A changed assumption and six altered receipts were rejected. Renamed variables and permuted contexts passed."
  IO.println "Wildcards, closed binders, lexical shadowing, all three carriers, and declared operator names passed."
  IO.println "Interleaved equality and disequality guards passed. A changed equality, a substituted clause and altered positions were refused."
  IO.println "Installed the inferences in the combined program and recovered all three command clauses with their triggers."

#print axioms Mettapedia.GSLT.Compilation.Hosting.EngineStep.AuthoredPaper.checked_from_text
