import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineInventory
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLag
import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineIntermediate

/-!
Run the two-box example on every subset of the six permissions.
Compute the actual accepted replies and the choices of the compiled
controller. Compare them with the direct two-by-two calculation.
Set ONLINE_READINGS to write the readings as JSON.
-/

open Lean (Json toJson)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
open TwoBoxes

namespace CheckOnlineChoices

def row (mask : ℕ) : Except String Json := do
  let t := selectedTable mask
  let (selector,visits) := Backward.prepare identity t
  let keep := retained t
  let result := selector.map chosen
  let family := verify identity t
  let full := preservesAll identity t
  let bit := mask.testBit
  let needBody := bit 2 || bit 5
  let needPort := bit 3 || bit 4
  let body := bit 0 && (!needBody || bit 2) && (!needPort || bit 4)
  let port := bit 1 && (!needBody || bit 5) && (!needPort || bit 3)
  let intact := (!(bit 2 || bit 4) || bit 0) && (!(bit 3 || bit 5) || bit 1)
  let wanted := (List.range 6).filter fun i =>
    bit i && if i == 0 || i == 2 || i == 4 then body else port
  let chosenBits := result.getD []
  let present := (bit 0 || bit 1, needBody, needPort)
  let output := (chosenBits.contains 0 || chosenBits.contains 1,
    chosenBits.contains 2 || chosenBits.contains 5, chosenBits.contains 3 || chosenBits.contains 4)
  let serves := mask == 0 || body || port
  unless intact == family && selector.isSome == serves &&
      decideTable identity t == serves && full == (wanted.length == t.length) &&
      (keep.mergeSort (· ≤ ·)) == wanted &&
      (chosenBits.all keep.contains) && (!serves || output == present) &&
      visits ≤ (t.length + 1) * (t.length * (t.length + 1)) do
    throw s!"mismatch at permission mask {mask}"
  return Json.mkObj [
    ("mask",toJson mask),("recorded",toJson family),("all",toJson full),
    ("selected",toJson result),("retained",toJson keep),("visits",toJson visits)]

def read : IO Unit := do
  let rows ← IO.ofExcept ((List.range 64).mapM row)
  let encoded := (toJson rows).compress
  if let some path ← IO.getEnv "ONLINE_READINGS" then
    IO.FS.writeFile path (encoded ++ "\n")
  let viewer := include_str "../artifacts/transform-online-20261220/choices.html"
  let [_,tail] := viewer.splitOn "<script type=\"application/json\" id=\"readings\">"
    | throw (IO.userError "the inventory must occur once")
  unless (tail.splitOn "</script>").head? == some encoded do
    throw (IO.userError "the displayed table does not match the compiled controllers")
  IO.println s!"{rows.length} subsets verified against independent branch conditions."
  for mask in [15,31,63] do
    IO.println (← IO.ofExcept (row mask)).compress

#eval read

end CheckOnlineChoices
