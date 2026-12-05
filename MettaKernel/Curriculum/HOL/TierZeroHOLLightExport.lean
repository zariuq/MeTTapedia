import Mettapedia.Logic.TierZero.Adequacy.HOLLightTransportControls

/-! Export the example P |- P for native HOL Light replay.
Run with `--run TierZeroHOLLightExport.lean dag|flat|frames OUTPUT.holr`.
-/
open Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
open Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport.Controls

unsafe def main (args : List String) : IO UInt32 := do
  let [kind,file] := args | throw (IO.userError "expected dag|flat|frames OUTPUT.holr")
  let cert? ← match kind with
    | "dag" => pure dagCertificate?
    | "flat" => pure flatCertificate?
    | "frames" => pure frameCertificate?
    | _ => throw (IO.userError "unknown presentation")
  let some cert := cert? | throw (IO.userError "Tier-0 certificate refused")
  let fusion := "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"
  match portableHOLR hol assumption cert fusion (some "tier0.assumption") with
  | .error msg => throw (IO.userError msg)
  | .ok bytes =>
    IO.FS.writeBinFile file bytes
    IO.println s!"{kind}: {cert.1.length} receipts, root {cert.2}, {bytes.size} bytes"
    return 0
