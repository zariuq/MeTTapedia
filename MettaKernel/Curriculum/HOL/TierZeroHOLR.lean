import Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceReplay

/-! Strict, streamed HOLR occurrence replay. The semantic kernel checks
each original operation; the selected Tier-0 evaluator controls admission
of its occurrence program. The counters and readout are produced by an
independent invocation for each backend. -/

open Mettapedia.Logic.TierZero.Scoped.HOLLightOccurrenceReplay

@[extern "hol_tier0_eqw"]
def holOccurrenceWordEqual (a b : UInt64) : Bool := a == b

private def wordGuard : WordGuard :=
  ⟨holOccurrenceWordEqual,by intro a b; simp [holOccurrenceWordEqual]⟩

@[extern "hol_tier0_run"]
opaque holOccurrenceRun (input program readout : @& String) (writing : Bool)
    (maxDepth : UInt32) (gate : @& Gate) : IO Unit

def main (args : List String) : IO Unit := do
  let (mode,input,program,output,maxDepth) ← match args with
    | [m,i,p,o] => pure (m,i,p,o,0)
    | [m,i,p,o,d] => do
      let some n := d.toNat? | throw (IO.userError "expected a numeric HOL term height")
      unless n < 2^32 do throw (IO.userError "HOL term height exceeds uint32")
      pure (m,i,p,o,n.toUInt32)
    | _ => throw (IO.userError "expected compile|dag|flat|frames INPUT.holr PROGRAM OUTPUT [HOL_DEPTH]")
  let backend : Mode ← match mode with
    | "compile" | "dag" => pure Mode.dag
    | "flat" => pure Mode.flat
    | "frames" => pure Mode.frames
    | _ => throw (IO.userError "unknown presentation")
  letI : DecidableEq UInt64 := wordGuard.decWordEq
  holOccurrenceRun input program output (mode == "compile") maxDepth (wireGate backend)
