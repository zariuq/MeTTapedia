import Lean.Data.Json
import Mettapedia.Languages.MeTTa.Relay.NaturalReceipts

/-! The receiver supplies the rule inventory. Only goal and proof
data cross the wire; the input cannot add an inference rule. -/

open Mettapedia.GSLT.LanguageDef InferenceCettaWire
open Mettapedia.Languages.MeTTa.Relay.NaturalReceipts

private def wire : Nat → Lean.Json → Option CettaTerm
  | 0,_ => none
  | _+1,.str s => some (.string s)
  | _+1,.num n => .natural <$> (Lean.Json.num n).getNat?.toOption
  | k+1,.arr a => do
    let .str tag :: args := a.toList | none
    if args.isEmpty then return .symbol tag
    return .application tag (← args.mapM (wire k))
  | _,_ => none

private def replay (line : String) : Option Bool := do
  let .arr packet ← (Lean.Json.parse line).toOption | none
  let [g,p] := packet.toList | none
  let claim ← decodePattern (← wire line.utf8ByteSize g)
  let proof ← decodeRawProof (← wire line.utf8ByteSize p)
  return certify claim proof

def main : IO Unit := do
  let input ← IO.getStdin
  IO.println (InferencePresentationWire.renderDefinition definition)
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println <| match replay line with
      | some true => "Accepted"
      | some false => "Rejected"
      | none => "Malformed"
