import Mettapedia.Validation.Lean.ConLechePreludeGateCore

/-!
# The compiled `Init.Prelude` gate

`conLechePreludeGate [--ext] [--no-arith] [--no-defer] [--defer A,B] [--fuels 16,32,64] [--no-cache]
[--no-conleche] [--quiet] [--climb A,B --climb-fuels 96,128 [--climb-limit-ms N]] [--stop-after A]
[--probe A,B --probe-fuels 16,32]` runs the gate of `ConLechePreludeGateCore` compiled: without the
extensions by default, with them under `--ext`; on the fuels given (by default 16, 32 and 64 without
the extensions, and 64, 96, 128 and 192 with them); with arithmetic on literals (the operations
`Check.arithAdmit` admits) unless `--no-arith`; refusing the groups of `Config.defer` unchecked
unless `--no-defer`, or the groups `--defer` names instead; by the cached search
(`Check.checkDeclC`, which decides exactly as `Check.checkDecl`) unless `--no-cache`; with a line
`done k name verdict ms` for every group unless `--quiet`; and con-leche's verified check of the
admitted stream unless `--no-conleche`. Under `--climb`, the named groups the ladder refuses climb
the ladder `--climb-fuels`, with a line for each rung; under `--probe`, the named groups' values are
checked at each fuel of `--probe-fuels`, with the statistics of the cache; `--stop-after` ends the
run after a group. The exit code is `1` when con-leche refuses the stream, `2` on a bad argument.
-/

open Mettapedia.Validation.Lean.ConLechePreludeGate

/-- The configuration the arguments ask for, or the argument that is not understood. -/
def parseArgs : List String → Config → Except String Config
  | [], cfg => .ok cfg
  | "--ext" :: rest, cfg => parseArgs rest { cfg with ext := true }
  | "--no-conleche" :: rest, cfg => parseArgs rest { cfg with conleche := false }
  | "--no-arith" :: rest, cfg => parseArgs rest { cfg with arith := false }
  | "--no-defer" :: rest, cfg => parseArgs rest { cfg with defer := [] }
  | "--defer" :: ns :: rest, cfg =>
    parseArgs rest { cfg with defer := (ns.splitOn ",").map String.toName }
  | "--cache" :: rest, cfg => parseArgs rest { cfg with cache := true }
  | "--no-cache" :: rest, cfg => parseArgs rest { cfg with cache := false }
  | "--climb" :: ns :: rest, cfg =>
    parseArgs rest { cfg with climb := (ns.splitOn ",").map String.toName }
  | "--climb-fuels" :: fs :: rest, cfg =>
    let parsed := (fs.splitOn ",").map String.toNat?
    if parsed.all Option.isSome && !parsed.isEmpty then
      parseArgs rest { cfg with climbFuels := parsed.filterMap id }
    else .error s!"--climb-fuels {fs}"
  | "--climb-limit-ms" :: n :: rest, cfg =>
    match n.toNat? with
    | some m => parseArgs rest { cfg with climbLimitMs := m }
    | none => .error s!"--climb-limit-ms {n}"
  | "--stop-after" :: n :: rest, cfg => parseArgs rest { cfg with stopAfter := some n.toName }
  | "--probe" :: ns :: rest, cfg =>
    parseArgs rest { cfg with probe := (ns.splitOn ",").map String.toName }
  | "--probe-fuels" :: fs :: rest, cfg =>
    let parsed := (fs.splitOn ",").map String.toNat?
    if parsed.all Option.isSome && !parsed.isEmpty then
      parseArgs rest { cfg with probeFuels := parsed.filterMap id }
    else .error s!"--probe-fuels {fs}"
  | "--quiet" :: rest, cfg => parseArgs rest { cfg with perGroup := false }
  | "--fuels" :: fs :: rest, cfg =>
    let parsed := (fs.splitOn ",").map String.toNat?
    if parsed.all Option.isSome && !parsed.isEmpty then
      parseArgs rest { cfg with fuels := parsed.filterMap id }
    else .error s!"--fuels {fs}"
  | a :: _, _ => .error a

def main (args : List String) : IO UInt32 := do
  let explicitFuels := args.contains "--fuels"
  match parseArgs args { perGroup := true } with
  | .error a =>
    IO.eprintln s!"conLechePreludeGate: argument not understood: {a}"
    return 2
  | .ok cfg =>
    let cfg := if cfg.ext && !explicitFuels then { cfg with fuels := [64, 96, 128, 192] } else cfg
    Lean.initSearchPath (← Lean.findSysroot)
    let out ← IO.getStdout
    gate cfg fun line => do out.putStrLn line; out.flush
