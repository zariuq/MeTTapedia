import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementRegroup
import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSignals
import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameTransfer
import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameChanged
import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentObservation

/-!
Project the checked SplitPanels histories to native witness syntax.
This fixture uses a single object sort, an explicit outer editor, a
local binder and ordered applications with step, freshness and query
premises. Unsupported shapes cause the test to fail. The separate
receiving reader checks the actual proof strings in a fresh process.
-/

open Lean (Json toJson)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
open Derived Derived.Ordered Derived.Frames
open Derived.Prefixes Independent
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (closeNames)

namespace CheckProofSchedules

def form (head : String) (args : List String) : String :=
  "(" ++ String.intercalate " " (head :: args) ++ ")"

def quoted (name : String) := (toJson name).compress

mutual
def showTerm : Pattern → Option String
  | .bvar i => some ("^" ++ toString i)
  | .apply op xs => (showTerms xs).map (form (quoted op))
  | .lambda none body => (showTerm body).map (fun b => form "lam" [b])
  | .lambda (some "editor") body => (showTerm body).map (fun b => form "editor." [b])
  | _ => none

def showTerms : List Pattern → Option (List String)
  | [] => some []
  | x :: xs => return (← showTerm x) :: (← showTerms xs)
end

def scope (n : ℕ) (s : String) : String :=
  let ty := form "sorts" (List.replicate n (quoted "T"))
  form "scope" [ty,(fun a => form "lam" [a])^[n] s]

def declaration (stage : Stage) (i : ℕ) : Option String := do
  let rule ← stage.definition.rewrites[i]?
  return quoted rule.name

/-- At a declared context rule Body, native witnesses use a path into
the body. The argument is the caller's actual proof, including sites
and compatible reply rows. -/
def render (stage : Stage) (environment : Pattern → Pattern) (depth : ℕ) :
    ℕ → Call → List ℕ → Pattern → Option String
  | 0,_,_,_ => none
  | fuel+1,c,position,whole => do
    let some (i,panels) := Native.panels .rows stage.provider stage.definition c | none
    let name ← declaration stage i
    let conditions ← panels.mapM fun row => do
      match row with
      | [.step child] =>
        let dst := environment child.finish
        let hit ← render stage environment depth fuel child [] dst
        return scope depth (form "step" [quoted "T",← showTerm (environment child.start),
          ← showTerm dst,hit])
      | [.fresh _ _ _ _] => return form "fresh-proof" []
      | [.query _ label _ _ [reply]] =>
        let [v] := reply.tuple | none
        return form "fact" [quoted label,form "sorts" [quoted "T"],form "tuple" [← showTerm (environment v)]]
      | _ => none
    let suffix := if conditions.isEmpty then [] else [form "premises" conditions]
    return form "witness" [form "rewrite"
      ([name,form "at" (position.map toString),← showTerm whole] ++ suffix)]

def claim (stage : Stage) (e : Structural.Event) : Option String := do
  guard (e.enter = 0 ∧ e.leave = 0 ∧ e.start = e.before ∧ e.after = e.finish)
  let c := Call.mk 0 e.focus.first e.focus.proof e.focus.last
  let some (position,[[.step body]]) := Native.panels .rows stage.provider stage.definition c | none
  guard ((← declaration stage position) = quoted "Body")
  let [opening] := e.focus.openings | none
  let address := e.place.flatMap Origin.indices ++ [0,0]
  let w ← render stage (closeNames body.depth opening) (body.depth + opening.length)
    (RuleObservations.positions e.focus.proof).length body address e.finish
  return form "prove" [quoted "T",← showTerm e.start,"~>",← showTerm e.finish,w]

def schedule (item : Origin.Request × Online.Output (A := Editorial.earlier)
    (B := Editorial.later) Panel.translate Editorial.job) : Option Json := do
  let (k,b) := item
  let events := Live.word b.val
  let commands ← events.mapM (claim Editorial.later)
  let proof := form "prove" [quoted "T",← showTerm (Panel.translate Editorial.job.val.start),"~>*",
    ← showTerm (Panel.translate Editorial.job.val.finish),form "witness" commands]
  let phases ← (Independent.Split.proposed (Origin.inner Editorial.job).val)[k.choice]?
  return Json.mkObj [("choice",toJson k.choice),("order",toJson k.order),
    ("visits",toJson (events.map fun e => RuleObservations.positions e.focus.proof)),
    ("openings",toJson (events.map fun e => e.focus.openings)),
    ("positions",toJson (phases.map fun d => d.positions 3 4)),("proof",toJson proof)]

def expansion : ℕ → Option (History Trials.L)
  | 0 => some (Trials.h 0)
  | n+1 => do
    let p ← expansion n
    RetryTrial.retryReader.run p (List.replicate (Live.word p.block.val).length (1 : ℕ))

def shifts (n : ℕ) : Except String Json := do
  let some q := expansion n | throw "failed to expand the retry"
  let count := (Live.word q.block.val).length
  unless count == 2^n && same q (Trials.h (RetryTrial.longest n)) do
    throw "unexpected retry history"
  return toJson count

section
open Ordered.ConvertedJobs (old new)
open Native.Copying.Converting (Packet selectionEq receiptEq)
local instance : DecidableEq Shop.S.Site := selectionEq old.entry.installation.receiver
local instance : DecidableEq Shop.T.Site := selectionEq new.entry.installation.receiver
local instance : DecidableEq (TypedConversion.Tree Shop.S.Site) := receiptEq

def probe (evidence : Bool) (directory : Structural.Event → List Shop.offer) (i : ℕ) : Bool :=
  let now := Shop.read directory
  let hit := if evidence then Independent.Reader.retained now Shop.input (i,Shop.ticket)
    else Independent.Reader.forget now Shop.input i
  match hit with
  | none => false
  | some b => same ⟨_,_,b⟩ Shop.result

def compare := [Shop.menuOf,Shop.changed,Shop.withdrawn].map fun directory =>
  [false,true].map fun evidence => (List.range 5).filter (probe evidence directory)
end

namespace Observations

open Derived.Movement
open Native.Copying.Converting (Proof)
open Ordered.ConvertedJobs (middleProof longer)

def edge (x y : Pattern) : Proof → Option (List String)
  | .infer .refl [] => do
    guard (x = y)
    return []
  | .infer (.edge [] a b (.raw i .forward [] [] [])) [.infer .nil []] => do
    guard (a = x ∧ b = y)
    let law ← Shop.target.definition.equations[i]?
    let [name,"0"] := law.name.splitOn "@" | none
    return [form "forward" [quoted name,form "at" [],← showTerm y]]
  | .infer .symm [p] => do
    let [body] ← edge y x p | none
    return [form "symmetry" [← showTerm y,body]]
  | _ => none

def equality : Movement.Command → Option String
  | .convert x y p => do
    return form "prove" [quoted "T",← showTerm x,"=",← showTerm y,form "witness" (← edge x y p)]
  | _ => none

def shape : Movement.Equality.Shape → String
  | .leaf => "leaf"
  | .cut l r => form "cut" [shape l,shape r]

def display (h : Movement.Columns.Packet) : Option String := do
  return form "prove" [quoted "T",← showTerm h.start,"~>*",← showTerm h.finish,
    form "witness" (← h.commands.mapM equality)]

def answers (title : String) (p : Proof) : Option Json := do
  let some q := Movement.Join.program.result Movement.Join.request [.explain p] | none
  let h := Movement.Columns.issue q
  let [.equality group] := h.groups | none
  let (some [],used) := Movement.Join.run (Movement.Check.nodes p) p | none
  guard (Movement.Columns.confirm Movement.Join.program Movement.Join.request [.explain p] h)
  let short := Movement.Check.status (Movement.Join.run (used-1) p).1
  guard (short = .pending)
  return Json.mkObj [("case",toJson title),("proof",toJson (← display h)),("shape",toJson (shape group)),
    ("nodes",toJson used),("level",toJson p.depth),("leaves",toJson (Movement.Equality.Shape.requests h.commands))]

def observations : Option Json := do
  let keys := [("left",Movement.Join.left),("right",Movement.Join.right),("extra",longer)] ++
    (List.range 5).map (fun i => ("walk-" ++ toString i,Movement.Join.loop i))
  let rows ← keys.mapM (fun (t,p) => answers t p)
  guard (!(Movement.Join.program.result Movement.Join.request [.erase]).isSome)
  for p in [Proof.refl,Proof.raw 0 Ordered.ConvertedJobs.pending Ordered.ConvertedJobs.resume,
      middleProof.reverse] do
    guard (!(Movement.Join.program.result Movement.Join.request [.explain p]).isSome)
  guard (!Movement.Columns.confirm Movement.Join.program Movement.Join.request
    [.explain Movement.Join.left] Movement.Join.second)
  let some concealed := Movement.File.program.result Movement.File.request [Movement.File.key] | none
  guard (Movement.Columns.confirm Movement.File.program Movement.File.request
    [Movement.File.key] Movement.File.missing)
  let roster := [Movement.Signal.normal,Movement.Signal.permissive]
  let checks := roster.map (Movement.Cycle.safe Movement.Signal.reader)
  guard (checks = [true,false])
  let .rule atSite _ children := Shop.input.val.focus.proof | none
  return Json.mkObj [("equations",toJson rows),("sourceIndex",toJson atSite),
    ("sourceArity",toJson children.length),("hidden",toJson (← display (Movement.Columns.issue concealed))),
    ("file",toJson Ordered.ConvertedJobs.text),("progress",toJson checks)]

end Observations

def readings : IO Unit := do
  let some additional := Observations.observations
    | throw (IO.userError "cannot render a checked conversion or omission")
  let some submitted := claim Editorial.earlier Editorial.job.val
    | throw (IO.userError "cannot render the source proof")
  let some rows := Editorial.output.mapM schedule
    | throw (IO.userError "cannot render a receiving proof")
  unless rows.length = 12 do throw (IO.userError "receipt count changed")
  let growth ← IO.ofExcept ((List.range 7).mapM shifts)
  let changes := compare
  unless changes == [[[0,2],[0]],[[0,1],[1]],[[0],[]]] do
    throw (IO.userError s!"unexpected receipt choices {toJson changes}")
  let panel := Json.mkObj [("source",toJson submitted),("issued",toJson rows),("movement",additional),
    ("module",toJson Editorial.text),("parent",toJson Ordered.Split.text),
    ("catalogues",toJson changes),("lengths",toJson growth)]
  if let some path ← IO.getEnv "TRANSFORM_SCHEDULES" then
    IO.FS.writeFile path (panel.compress ++ "\n")
  IO.println s!"{rows.length} receipts, proof lengths {toJson growth}"

#eval readings

end CheckProofSchedules
