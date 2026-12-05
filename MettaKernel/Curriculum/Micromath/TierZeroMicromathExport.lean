import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames

/-! Executable Tier-0 Micromath cross-check and round-trip runner.
Run with `lake env lean --run TierZeroMicromathExport.lean trace <script_file>`
or `lake env lean --run TierZeroMicromathExport.lean raw-controls`.

Drives four Lean execution paths in lockstep on every command:
  1. `InstructionSemantics.step`
  2. Tier-0 Scoped DAG (`stepBackend .dag`)
  3. Tier-0 Specialized Flat machine (`stepBackend .flat`)
  4. Tier-0 Cited Frames (`stepBackend .frames`)
and on `CHECK_ROUNDTRIP <slot> <uncached:0|1>` verifies whole-graph `Scoped.checkGraph`,
whole-program `Flat.machine`, `fromDAG?`, `fromFlat?`, optional `toFrames?`/`fromFrames?`,
and `toInstructions?`, emitting the recompiled instruction stream for C kernel replay.
-/

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.Scoped
open Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

structure RunnerState where
  stepIdx : Nat
  sem : InstructionSemantics.State
  dag : SlotState
  flat : SlotState
  frames : SlotState

def RunnerState.init : RunnerState where
  stepIdx := 0
  sem := InstructionSemantics.initial
  dag := SlotState.initial
  flat := SlotState.initial
  frames := SlotState.initial

def parseNat! (tok : String) : IO Nat :=
  match tok.toNat? with
  | some n => pure n
  | none => throw (IO.userError s!"expected natural number, got '{tok}'")

def formatClaim (c : Claim) : String :=
  s!"{c.out} {c.f} {c.x} {c.y}"

def formatInstruction : Instruction → String
  | .opaque => "OPAQUE"
  | .define f x y dest => s!"DEF {f} {x} {y} {dest}"
  | .infer (.proj1 x y) dest => s!"PROJ1 {x} {y} {dest}"
  | .infer (.proj2 x y) dest => s!"PROJ2 {x} {y} {dest}"
  | .infer (.refl a) dest => s!"REFL {a} {dest}"
  | .infer (.subst1 m u v x) dest => s!"SUB1 {m} {u} {v} {x} {dest}"
  | .infer (.subst2 m u v x) dest => s!"SUB2 {m} {u} {v} {x} {dest}"

def checkStatesAgree (st : RunnerState) (slot : Option Nat) (what : String) : IO Unit := do
  let fSem := st.sem.frontier
  let fDag := st.dag.frontier
  let fFlat := st.flat.frontier
  let fFrames := st.frames.frontier
  if fSem != fDag || fSem != fFlat || fSem != fFrames then
    throw (IO.userError s!"DIVERGENCE frontier at step {st.stepIdx} ({what}): sem={fSem} dag={fDag} flat={fFlat} frames={fFrames}")
  if st.dag.history != st.flat.history || st.dag.history != st.frames.history then
    throw (IO.userError s!"DIVERGENCE history at step {st.stepIdx} ({what})")
  if st.dag.cache != st.flat.cache || st.dag.cache != st.frames.cache then
    throw (IO.userError s!"DIVERGENCE cache at step {st.stepIdx} ({what})")
  if let some s := slot then
    let cSem := st.sem.slot s
    let cDag := st.dag.slot s
    let cFlat := st.flat.slot s
    let cFrames := st.frames.slot s
    if cSem != cDag || cSem != cFlat || cSem != cFrames then
      throw (IO.userError s!"DIVERGENCE slot {s} at step {st.stepIdx} ({what}): sem={repr cSem} dag={repr cDag} flat={repr cFlat} frames={repr cFrames}")

def execStep (st : RunnerState) (op : Instruction) (dest : Option Nat) (what : String) : IO RunnerState := do
  let rSem := InstructionSemantics.step st.sem op
  let rDag := stepBackend .dag st.dag op
  let rFlat := stepBackend .flat st.flat op
  let rFrames := stepBackend .frames st.frames op
  match rSem, rDag, rFlat, rFrames with
  | some sSem, some sDag, some sFlat, some sFrames =>
    let st' : RunnerState := ⟨st.stepIdx, sSem, sDag, sFlat, sFrames⟩
    checkStatesAgree st' dest what
    match dest with
    | none =>
      IO.println s!"STEP {st.stepIdx} ACC {st'.sem.frontier} - - - - -"
    | some d =>
      IO.println s!"STEP {st.stepIdx} ACC {st'.sem.frontier} {d} {formatClaim (st'.sem.slot d)}"
    return { st' with stepIdx := st.stepIdx + 1 }
  | none, none, none, none =>
    checkStatesAgree st dest what
    match dest with
    | none =>
      IO.println s!"STEP {st.stepIdx} REF {st.sem.frontier} - - - - -"
    | some d =>
      IO.println s!"STEP {st.stepIdx} REF {st.sem.frontier} {d} {formatClaim (st.sem.slot d)}"
    return { st with stepIdx := st.stepIdx + 1 }
  | _, _, _, _ =>
    throw (IO.userError s!"DIVERGENCE verdict at step {st.stepIdx} ({what}): sem={rSem.isSome} dag={rDag.isSome} flat={rFlat.isSome} frames={rFrames.isSome}")

def receiptEq (a b : Receipt) : Bool :=
  a.conclusion == b.conclusion && a.witness == b.witness &&
    a.parents == b.parents && a.origin == b.origin

def certEq (a b : Certificate) : Bool :=
  a.2 == b.2 && a.1.length == b.1.length &&
    (a.1.zip b.1).all (fun (x, y) => receiptEq x y)

def checkRoundTrip (st : RunnerState) (slot : Nat) (checkUncached : Bool) : IO Unit := do
  checkStatesAgree st (some slot) "CHECK_ROUNDTRIP"
  let H := st.dag.history
  let cert : Certificate := (st.dag.journal.toList, st.dag.slotAddr slot)
  let claim := st.dag.slot slot
  let T := theory H []
  let g := graph H [] cert.1
  let keys := Flat.keysOf T g
  let tape := Flat.emit T 0 g
  let rows := Flat.install T keys
  let okCert := checkCertificate H [] claim cert
  let okDag := checkGraph [] g (.node cert.2) (closed H [] claim)
  let okFlat := check (P := Flat.machine rows) [] (Flat.code rows tape) (.node cert.2) (closed H [] claim)
  if !okCert || !okDag || !okFlat then
    throw (IO.userError s!"ROUNDTRIP whole-graph check failed for slot {slot}: cert={okCert} dag={okDag} flat={okFlat}")
  let some dagCert := fromDAG? H [] g (cert.1.map (·.origin)) (.node cert.2) claim
    | throw (IO.userError s!"fromDAG? refused for slot {slot}")
  let some flatCert := fromFlat? H [] keys tape (cert.1.map (·.origin)) (.node cert.2) claim
    | throw (IO.userError s!"fromFlat? refused for slot {slot}")
  if !certEq dagCert cert || !certEq flatCert cert then
    throw (IO.userError s!"fromDAG?/fromFlat? mismatch for slot {slot}")
  let citedCmds := citedCommandCount cert.1
  let mut uncachedLen : String := "-"
  if checkUncached then
    let some cs := toFrames? H [] cert claim
      | throw (IO.userError s!"toFrames? refused for slot {slot}")
    if Frames.exec (T := T) [] [[closed H [] claim]] cs != some [] then
      throw (IO.userError s!"Frames.exec refused uncached tape for slot {slot}")
    let some fCert := fromFrames? H [] cs (fun i => ("frame", i)) claim
      | throw (IO.userError s!"fromFrames? refused for slot {slot}")
    let some (fOps, fDest) := toInstructions? H fCert
      | throw (IO.userError s!"toInstructions? refused frame-reified cert for slot {slot}")
    match fOps.foldlM InstructionSemantics.step InstructionSemantics.initial with
    | none => throw (IO.userError s!"frame-reified instructions refused for slot {slot}")
    | some fs =>
      if fs.frontier != H.frontier || fs.slot fDest != claim then
        throw (IO.userError s!"frame-reified instructions wrong result for slot {slot}")
    uncachedLen := toString cs.length
  let some (ops, destSlot) := toInstructions? H cert
    | throw (IO.userError s!"toInstructions? refused for slot {slot}")
  match ops.foldlM InstructionSemantics.step InstructionSemantics.initial with
  | none => throw (IO.userError s!"recompiled instructions refused for slot {slot}")
  | some rs =>
    if rs.frontier != H.frontier || rs.slot destSlot != claim then
      throw (IO.userError s!"recompiled instructions mismatch for slot {slot}")
  IO.println s!"ROUNDTRIP_OK slot={slot} frontier={H.frontier} claim=({claim.out},{claim.f},{claim.x},{claim.y}) dag_nodes={cert.1.length} flat_rows={tape.length} flat_keys={keys.length} cited_cmds={citedCmds} uncached_cmds={uncachedLen} recompiled_ops={ops.length} recompiled_dest={destSlot}"
  IO.println s!"RECOMPILED_BEGIN {destSlot} {H.frontier} {formatClaim claim}"
  for op in ops do
    IO.println (formatInstruction op)
  IO.println "RECOMPILED_END"

def runTrace (path : String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  let mut st := RunnerState.init
  IO.println s!"RESET {st.sem.frontier}"
  for rawLine in content.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    let parts := (line.splitOn " ").filter (fun s => !s.isEmpty)
    match parts with
    | ["RESET"] =>
      st := RunnerState.init
      IO.println s!"RESET {st.sem.frontier}"
    | ["OPAQUE"] =>
      st ← execStep st .opaque none "OPAQUE"
    | ["DEF", fs, xs, ys, ds] =>
      let f ← parseNat! fs; let x ← parseNat! xs; let y ← parseNat! ys; let d ← parseNat! ds
      st ← execStep st (.define f x y d) (some d) "DEF"
    | ["PROJ1", xs, ys, ds] =>
      let x ← parseNat! xs; let y ← parseNat! ys; let d ← parseNat! ds
      st ← execStep st (.infer (.proj1 x y) d) (some d) "PROJ1"
    | ["PROJ2", xs, ys, ds] =>
      let x ← parseNat! xs; let y ← parseNat! ys; let d ← parseNat! ds
      st ← execStep st (.infer (.proj2 x y) d) (some d) "PROJ2"
    | ["REFL", as_, ds] =>
      let a ← parseNat! as_; let d ← parseNat! ds
      st ← execStep st (.infer (.refl a) d) (some d) "REFL"
    | ["SUB1", ms, us, vs, xs, ds] =>
      let m ← parseNat! ms; let u ← parseNat! us; let v ← parseNat! vs; let x ← parseNat! xs; let d ← parseNat! ds
      st ← execStep st (.infer (.subst1 m u v x) d) (some d) "SUB1"
    | ["SUB2", ms, us, vs, xs, ds] =>
      let m ← parseNat! ms; let u ← parseNat! us; let v ← parseNat! vs; let x ← parseNat! xs; let d ← parseNat! ds
      st ← execStep st (.infer (.subst2 m u v x) d) (some d) "SUB2"
    | "SNAPSHOT" :: slotToks =>
      checkStatesAgree st none "SNAPSHOT"
      let mut out := s!"SNAP {st.sem.frontier}"
      for tok in slotToks do
        let s ← parseNat! tok
        checkStatesAgree st (some s) "SNAPSHOT"
        let c := st.sem.slot s
        out := out ++ s!" {s}:({c.out},{c.f},{c.x},{c.y})"
      IO.println out
    | ["CHECK_ROUNDTRIP", slotTok, uncachedTok] =>
      let s ← parseNat! slotTok
      let u ← parseNat! uncachedTok
      checkRoundTrip st s (u != 0)
    | _ =>
      throw (IO.userError s!"unknown or malformed command: '{line}'")
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["trace", path] => runTrace path
  | _ => throw (IO.userError "usage: TierZeroMicromathExport.lean trace <script_file>")
