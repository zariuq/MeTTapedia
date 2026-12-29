module

public import Mettapedia.Machines.IterBehavior
meta import Mettapedia.Machines.IterBehavior

/-!
# Closed one-step examples for comparing the executable controller

Print one JSON array per case. Tags are fixed constructors. The first
four entries describe a request and its three layers. The fifth is the result
of the proved step function. The last lists all undecorated successors. Run this
module with Lean and pass its output to the native comparison script.
With the argument `handoffs`, print complete tool exchanges instead.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.IterController

namespace IterOracle

def arr (items : List String) : String := "[" ++ String.intercalate "," items ++ "]"
def node (tag : String) (children : List String := []) : String :=
  arr (("\"" ++ tag ++ "\"") :: children)

def bit (b : Bool) := node (if b then "On" else "Off")
def phase (post : Bool) := node (if post then "Auto" else "Focus")
def visit (maintenance : Bool) := node (if maintenance then "Maintenance" else "Ordinary")
def provider (anthropic : Bool) := node (if anthropic then "Anthropic" else "Other")
def source : Source → String
  | .job => node "Job"
  | .mail => node "Mail"
def op : Operation → String
  | .model => node "Model"
  | .tool => node "Tool"
  | .turn => node "Turn"
def verdict : Verdict → String
  | .returned => node "Returned"
  | .fault => node "Fault"
  | .uncertain => node "Uncertain"
def signal : Signal → String
  | .user => node "User"
  | .notice => node "Notice"
  | .quiet => node "Quiet"
def direction : Direction → String
  | .direct => node "Direct"
  | .select => node "Select"
  | .continue => node "Continue"
  | .explore => node "Explore"
def reply : Reply → String
  | .calls => node "Calls"
  | .empty => node "Empty"
  | .length => node "Length"
  | .failed => node "Failed"
def reaction : Reaction → String
  | .dispatch => node "Dispatch"
  | .retry => node "Retry"
  | .shorter => node "Shorter"
  | .recover => node "Recover"
def instruction : Instruction → String
  | .poll s n p => node "Poll" [signal s, bit n, phase p]
  | .fold ok => node "Fold" [bit ok]
  | .response r => node "Response" [reply r]
  | .finish n f => node "Finish" [bit n, bit f]
  | .issue o => node "Issue" [op o]
  | .report o v => node "Report" [op o, verdict v]
  | .complete m a f => node "Complete" [visit m, provider a, bit f]
  | .inspect b => node "Inspect" [source b]
def answer : Answer → String
  | .prepare d p c => node "Prepare" [direction d, phase p, node (if c then "Reset" else "Advance")]
  | .install => node "Install"
  | .keep => node "Keep"
  | .handle r => node "Handle" [reaction r]
  | .boundary rest n z => node "Boundary" [node (if rest then "Rest" else "Fast"), bit n, bit z]
  | .issued o => node "Issued" [op o]
  | .closed o v => node "Closed" [op o, verdict v]
  | .publish report tally => node "Publish" [bit report, bit tally]
  | .replay => node "Replay"
  | .offer b => node "Offer" [source b]
  | .retire b => node "Retire" [source b]
  | .defer b => node "Defer" [source b]
def grants : List Grant → String
  | [] => node "Refuse"
  | .spend o :: xs => node "Allow" [op o, grants xs]
  | .ack b :: xs => node "Ack" [source b, grants xs]
def purse : List Operation → String
  | [] => node "None"
  | o :: xs => node "Credit" [op o, purse xs]
def mark (m : Mark) (rest : String) : String :=
  match m with
  | .sent o => node "Sent" [op o, rest]
  | .result o v => node "Result" [op o, verdict v, rest]
  | .booked v p => node "Booked" [visit v, provider p, rest]
  | .edited b => node "Edited" [bit b, rest]
  | .pending b => node "Open" [source b, rest]
  | .offered b => node "Offered" [source b, rest]
  | .settled b => node "Settled" [source b, rest]
  | .unknown b => node "Unknown" [source b, rest]
def history (xs : List Mark) := xs.foldr mark (node "Nil")
def row (i : Instruction) (s : Layers) : String :=
  let expected := match step i s with
    | none => node "Refused"
    | some (r, t) => node "Transition" [answer r, grants t.grants, purse t.funds, history t.history]
  arr [instruction i, grants s.grants, purse s.funds, history s.history, expected, arr ((choices i).map answer)]

def sources : List Source := [.job, .mail]
def ops : List Operation := [.model, .tool, .turn]
def verdicts : List Verdict := [.returned, .fault, .uncertain]
def bits := [false, true]
def simple : List Instruction :=
  ([Signal.user, .quiet, .notice].flatMap fun s =>
    bits.flatMap fun n => bits.map fun p => Instruction.poll s n p) ++
  bits.map Instruction.fold ++
  [Reply.calls, .empty, .length, .failed].map Instruction.response ++
  (bits.flatMap fun n => bits.map fun f => Instruction.finish n f) ++
  (bits.flatMap fun m => bits.flatMap fun a => bits.map fun f => Instruction.complete m a f)

def heads : List (List Mark) :=
  [[], [.sent .model]] ++
  sources.flatMap fun b => [[.pending b], [.offered b], [.settled b], [.unknown b]]

/-- Run every control combination and exercise both empty and nonempty tails.
A mismatched head cannot borrow a matching capability or credit underneath. -/
def cases (carry : Layers) : List String := Id.run do
  let mut result := simple.map fun i => row i carry
  for gs in [[]] ++ (ops.map fun o => [Grant.spend o]) ++ (sources.map fun b => [Grant.ack b]) do
    for fs in [[]] ++ (ops.map fun o => [o]) do
      let state : Layers := ⟨gs ++ carry.grants, fs ++ carry.funds, carry.history⟩
      for o in ops do result := row (.issue o) state :: result
      for b in sources do
        for hs in heads do
          result := row (.inspect b) {state with history := hs ++ state.history} :: result
  let reports : List (List Mark) := [[], [.edited false]] ++
    (ops.flatMap fun o => [.sent o] :: verdicts.map fun v => [.result o v])
  for o in ops do
    for v in verdicts do
      for hs in reports do
        result := row (.report o v) {carry with history := hs ++ carry.history} :: result
  return result.reverse

/-- Model a decoded object and the capability held for its proposed tool.
Closures stay in the calculus. Only the arguments and final observations
are exchanged with the comparison script. -/
def handoffs : IO Unit := do
  for (nop, prior) in bits.flatMap (fun n => bits.map (n, ·)) do
    for v in verdicts do
      for credit in [[], [.tool], [.tool, .tool], [.model], [.tool, .turn, .model]] do
        for keys in [[], [.spend .model], [.ack .job], [.spend .tool], [.spend .tool, .ack .mail]] do
          for past in [[], [.edited true], [.result .tool .returned, .booked true false],
                       [.sent .model, .result .turn .fault]] do
            let s : Layers := ⟨keys, credit, past⟩
            let fresh := bit (prior || nop)
            let expected := match Suspension.issueAndWait .tool id s id v with
              | none => if keys.head? = some (.spend .tool) then node "Refused" else node "UnknownTool" [fresh]
              | some (outcome, t) => node "Granted" [fresh, verdict outcome, purse t.funds, history t.history]
            IO.println (arr [bit nop, bit prior, verdict v, grants keys, purse credit, history past, expected])

end IterOracle

def main (args : List String) : IO Unit := do
  if args == ["handoffs"] then return ← IterOracle.handoffs
  let tail : Layers := ⟨[.spend .tool, .ack .mail], [.model, .tool], [.edited false, .booked true false]⟩
  for row in IterOracle.cases {} ++ IterOracle.cases tail do
    IO.println row
