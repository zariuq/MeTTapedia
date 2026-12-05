import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningControls

/-! Run actual contextual transfers, with independently proposed scope
tickets, and test which later substitutions the resulting atoms allow. -/
namespace ScopedActivationCheck
open Lean
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ScopedOpening ScopedOpening.Controls
local instance : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)
structure AllocationCase where
  word : List Nat
  reserve : List Nat
  offers : List Nat
  issued : List Nat
  complete : Bool
  deriving FromJson
structure Swap where
  word : List Nat
  swaps : List Nat
  target : Option (List Nat)
  deriving FromJson
structure Esc where
  word : List Nat
  scopes : List Nat
  independent : Bool
  deriving FromJson
structure Probe where
  parts : List String
  ok : Bool
  deriving FromJson
structure Suite where
  format : String
  fixture : String
  runs : List AllocationCase
  swaps : List Swap
  exports : List Esc
  probes : List Probe
  deriving FromJson

def opText {s : E.Srt} : E.Op s → String
  | .inl .pair => "pair"
  | .inl .lam => "lam"
  | .inl .constant => "constant"
  | .inr (.mk (.inr c)) => s!"caller{c}"
  | .inr (.mk (.inl ⟨n,.matcher⟩)) => s!"match{n}"
  | .inr (.mk (.inl ⟨n,.output⟩)) => s!"export{n}"
mutual
def showTerm {Γ : Ctx E} {s : E.Srt} : Term E Γ s → String
  | .var v => s!"^{CommonABT.index v}"
  | .op k xs => "(" ++ opText k ++ showArgs xs ++ ")"
def showArgs {Γ : Ctx E} {ar : List (MetaArity E)} : Args E ar Γ → String
  | .nil => ""
  | .cons x xs => " " ++ showTerm x ++ showArgs xs
end

def demand (b : Bool) (why : String) : IO Unit := unless b do throw (IO.userError why)
def checkAllocation (z : AllocationCase) : IO Unit := do
  let mut m := start z.reserve
  let mut outA := blank
  let mut outB := blank
  let mut ok := true
  for (i,n) in z.word.zip z.offers do
    let some after := Activation.next program held (fun _ _ => n) m i | ok := false; break
    let some (_,scopeId,e) := after.log.head? | throw (IO.userError "missing original event")
    demand (showTerm (e.answer (Activation.key scopeId Slot.matcher)) == showTerm input) "wrong capture"
    demand (e.demandReads.map (·.1.1) == [(0,srcPath)]) "wrong demand read"
    demand (e.writerReads.map (·.1.1) == (if i=3 then [(0,dest 0)] else [])) "wrong writer read"
    if i=3 then
      let some (_key,some val) := e.writerReads.head? | throw (IO.userError "writer lost observed part")
      demand (showTerm val.2 == showTerm outA) "writer saw a stale sibling"
    if i=0 then outA := input else outB := if i=1 then result 6 else input
    demand ((after.roots 0).map showTerm == some (showTerm (pack input outA outB))) "wrong current root"
    m := after
  demand (ok == z.complete && m.log.reverse.map (·.2.1) == z.issued && z.word.length == z.offers.length)
    s!"allocation or stop mismatch: {z.word} → {m.log.reverse.map (·.2.1)}"
  demand (m.reserved == (z.reserve++z.issued).toFinset) "wrong retained scope set"

def mark (s : String) : IO Mark := match s with
  | "left" => pure .left | "right" => pure .right | "caller" => pure .caller
  | _ => throw (IO.userError s!"bad mark {s}")
def knownPart (x y c : Mark) : Term E scope () := lam (pair (pair (marker x) (marker y)) (marker c))

def checkEsc (z : Esc) (probes : List Probe) : IO Unit := do
  demand (z.word.Perm [0,1] && z.scopes.length == 2) "bad export case"
  let mut r := initial
  for (e,n) in z.word.zip z.scopes do
    let some out := escaping r e n | throw (IO.userError "original export refused")
    r := out
  let names := z.word.zip z.scopes
  let some a := names.lookup 0 | throw (IO.userError "missing a")
  let some b := names.lookup 1 | throw (IO.userError "missing b")
  demand (showTerm r == showTerm (pack input (result a) (result b))) "wrong exported aliases"
  let h := later a b
  let possible := showTerm (h (Activation.key a Slot.output)) == showTerm (marker (Γ:=[]) .left) &&
    showTerm (h (Activation.key b Slot.output)) == showTerm (marker (Γ:=[]) .right)
  demand (possible == z.independent) "wrong future binding"
  if possible then
    let out := instantiate h r
    for p in probes do
      let [l,ll,c,rr,rr',cc] ← p.parts.mapM mark | throw (IO.userError "expected six marks")
      let expected := pack (instantiate h input) (knownPart l ll c) (knownPart rr rr' cc)
      demand ((showTerm out == showTerm expected) == p.ok) "crossed, split or captured name"

def check (s : Suite) : IO Unit := do
  demand (s.format == "scoped-activation-v1" && s.fixture == "duplicated-argument-under-lambda-v1") "wrong specimen"
  for r in s.runs do checkAllocation r
  let view := Activation.project program (start [])
  for z in s.swaps do
    let got := PrefixExchange.liveCertificate (Activation.readStep program) (Activation.certify program) view z.word z.swaps
    demand (got == z.target) s!"incorrect swap verdict for {z.word}"
  for z in s.exports do checkEsc z s.probes
  demand ((ScopedTransfers.Live.attempt roots (sniffer 0)).isSome &&
          (ScopedTransfers.Live.attempt roots (sniffer 1)).isNone) "raw-name writer was hidden"
  IO.println s!"{s.runs.length} allocation histories, {s.swaps.length} swap certificates, {s.exports.length} export histories; checked whole roots, future probes and raw-name writer refusal."

end ScopedActivationCheck
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scoped-activation.json")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  ScopedActivationCheck.check (← IO.ofExcept (Lean.fromJson? json))
