import Lean.Data.Json
import Mettapedia.Logic.TierZero.Adequacy.MicromathGrantSlice

/-! Native snapshot and proof exchange for Micromath. The receiver opens one
presentation and a separately authenticated native input. Origins identify
snapshot slots and native command occurrences, including positions separated
by opaque allocations. The native slot assignment is an execution schedule. -/

open Lean Mettapedia.Languages.Micromath Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.Scoped
open Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

namespace MicromathExchange

abbrev Result := Except String

private def insist (p : Bool) (message : String) : Result Unit :=
  unless p do throw message

private def u64 (s : String) : Result Nat := do
  let some n := s.toNat? | throw s!"invalid natural {s}"
  insist (n < 2^64) "unsigned operand exceeds 64 bits"
  return n

private def decimal (s : String) : Result (String × Array Nat) := do
  let tokens := (s.splitOn " ").filter (· != "")
  let (tag :: args) := tokens | throw "empty instruction"
  return (tag, (← args.mapM u64).toArray)

structure Snapshot where
  frontier : Nat
  truth : Nat
  falsity : Nat
  challenge : Nat
  slots : Array Claim

inductive Op where
  | opaque (expected : Nat)
  | define (expected f x y dest : Nat)
  | infer (instruction : Inference) (dest : Nat)

private def parseOp (line : String) : Result Op := do
  match ← decimal line with
  | ("OPAQUE", #[n]) => return .opaque n
  | ("DEF", #[n,f,x,y,d]) => return .define n f x y d
  | ("PROJ1", #[x,y,d]) => return .infer (.proj1 x y) d
  | ("PROJ2", #[x,y,d]) => return .infer (.proj2 x y) d
  | ("REFL", #[a,d]) => return .infer (.refl a) d
  | ("SUB1", #[i,j,k,l,d]) => return .infer (.subst1 i j k l) d
  | ("SUB2", #[i,j,k,l,d]) => return .infer (.subst2 i j k l) d
  | _ => throw "unknown or malformed native instruction"

private def parseSource (s : String) : Result (Snapshot × Array Op) := do
  let lines := ((s.splitOn "\n").map (·.trimAscii.toString)).filter (· != "")
  let (header :: rest) := lines | throw "missing native header"
  let ("SNAP", #[frontier,count,truth,falsity,challenge]) ← decimal header | throw "malformed native header"
  insist (frontier ≥ 1 && count < rest.length) "invalid frontier or truncated slot table"
  let mut slots := #[]
  let mut ops := #[]
  let mut ended := false
  for l in rest do
    insist (!ended) "trailing data after END"
    if slots.size < count then
      let ("SLOT", #[i,o,f,x,y]) ← decimal l | throw "malformed snapshot slot"
      insist (i == slots.size) "snapshot slot out of order"
      slots := slots.push ⟨o,f,x,y⟩
    else if l == "END" then ended := true
    else ops := ops.push (← parseOp l)
  insist ended "missing END"
  return (⟨frontier,truth,falsity,challenge,slots⟩,ops)

private def claimJ (c : Claim) : Json := toJson #[c.out,c.f,c.x,c.y]
private def witnessJ : RuleRequest → Json
  | .assumption c => .arr #["assume",claimJ c]
  | .proj1 x y => .arr #["proj1",toJson x,toJson y]
  | .proj2 x y => .arr #["proj2",toJson x,toJson y]
  | .refl a => .arr #["refl",toJson a]
  | .sub1 a b c d => .arr #["sub1",claimJ a,claimJ b,claimJ c,claimJ d]
  | .sub2 a b c d => .arr #["sub2",claimJ a,claimJ b,claimJ c,claimJ d]
  | .definition i => .arr #["def",toJson i]

private def claimOf (j : Json) : Result Claim := do
  let #[o,f,x,y] ← j.getArr? | throw "expected four words in claim"
  return ⟨← o.getNat?, ← f.getNat?, ← x.getNat?, ← y.getNat?⟩

private def witnessOf (j : Json) : Result RuleRequest := do
  match ← j.getArr? with
  | #[.str "assume", c] => return .assumption (← claimOf c)
  | #[.str "proj1",x,y] => return .proj1 (← x.getNat?) (← y.getNat?)
  | #[.str "proj2",x,y] => return .proj2 (← x.getNat?) (← y.getNat?)
  | #[.str "refl",a] => return .refl (← a.getNat?)
  | #[.str "def",i] => return .definition (← i.getNat?)
  | #[.str "sub1",a,b,c,d] => return .sub1 (← claimOf a) (← claimOf b) (← claimOf c) (← claimOf d)
  | #[.str "sub2",a,b,c,d] => return .sub2 (← claimOf a) (← claimOf b) (← claimOf c) (← claimOf d)
  | _ => throw "malformed rule witness"

private def originJ (o : Origin) : Json := .arr #[toJson o.1,toJson o.2]
private def originOf (j : Json) : Result Origin := do
  let #[kind,i] ← j.getArr? | throw "malformed origin"
  return (← kind.getStr?, ← i.getNat?)

private def snapshotJ (s : Snapshot) : Json :=
  .arr #[toJson s.frontier,toJson s.truth,toJson s.falsity,toJson s.challenge,.arr (s.slots.map claimJ)]

inductive Placement where
  | allocate (n : Nat)
  | declare (dest n f x y : Nat)
  | save (dest : Nat) (reads : List Nat)

private def placementJ : Placement → Json
  | .allocate n => .arr #["alloc",toJson n]
  | .declare d n f x y => .arr #["declare",toJson d,toJson n,toJson f,toJson x,toJson y]
  | .save d is => .arr #["save",toJson d,toJson is]

structure Source where
  snapshot : Snapshot
  declarations : Array DeclOp
  layout : Array Placement
  receipts : Array Receipt
  root : Nat
  claim : Claim
  frontier : Nat

private def source (s : Snapshot) (ops : Array Op) : Result Source := do
  let zero := projectionFirst 0 0
  let mut cache := #[zero]
  let mut rows : Array Receipt := #[⟨zero,.proj1 0 0,[],("micromath.init",0)⟩]
  let mut slots : Std.HashMap Nat Nat := {}
  for c in s.slots do
    let i := cache.size - 1
    slots := slots.insert i cache.size
    cache := cache.push c
    rows := rows.push ⟨c,.assumption c,[],("micromath.snapshot",i)⟩
  let mut frontier := s.frontier
  let mut decls := #[]
  let mut layout := #[]
  let mut root : Option Nat := none
  for op in ops do
    let i := layout.size
    let mut dest := 0
    let mut entry : Option Receipt := none
    match op with
    | .opaque expected =>
      insist (expected == frontier+1) s!"wrong fresh symbol at command {i}"
      frontier := expected
      decls := decls.push .opaque
      layout := layout.push (.allocate expected)
    | .define expected f x y d =>
      insist (expected == frontier+1 && f ≤ frontier && x ≤ frontier && y ≤ frontier) s!"invalid definition at command {i}"
      entry := some ⟨definition frontier f x y, .definition (frontier-1), [], ("micromath.define",i)⟩
      decls := decls.push (.define f x y)
      frontier := expected
      layout := layout.push (.declare d expected f x y)
      dest := d
    | .infer instr d =>
      let view : SlotState := ⟨[],cache,rows,fun j => slots.getD j 0⟩
      let some r := mkInferReceipt view instr | throw s!"invalid inference at command {i}"
      let reads := match instr with
        | .subst1 a b c e | .subst2 a b c e => [a,b,c,e]
        | _ => []
      entry := some {r with origin := ("micromath.step",i)}
      layout := layout.push (.save d reads)
      dest := d
    if let some r := entry then
      root := some rows.size
      slots := slots.insert dest rows.size
      rows := rows.push r
      cache := cache.push r.conclusion
  let some address := root | throw "no established theorem in proof"
  let some claim := cache[address]? | throw "unavailable proof root"
  return ⟨s,decls,layout,rows,address,claim,frontier⟩

private def frameJ : Frames.Command (RuleRequest × Claim) → Json
  | .ret => .arr #["ret"]
  | .enter (.citation i) => .arr #["cite",toJson i]
  | .enter (.inference (.applyRule (w,c))) => .arr #["enter",witnessJ w,claimJ c]
  | .enter (.inference (.localAt _)) => .null

private def artifact (s : Source) (mode : Backend) : Json :=
  let general := [("version",toJson 1),("root",toJson s.root),("claim",claimJ s.claim),
    ("snapshot",snapshotJ s.snapshot),("schedule",.arr (s.layout.map placementJ))]
  let route := match mode with
    | .dag => [("presentation",.str "dag"),("nodes",.arr (s.receipts.map fun r =>
        .arr #[originJ r.origin,witnessJ r.witness,claimJ r.conclusion,toJson r.parents]))]
    | .flat => [("presentation",.str "flat"),("keys",.arr (s.receipts.map fun r => .arr #[witnessJ r.witness,claimJ r.conclusion])),
        ("code",.arr ((s.receipts.zipIdx).map fun (r,i) => .arr #[originJ r.origin,toJson i,toJson r.parents]))]
    | .frames => [("presentation",.str "frames"),("blocks",.arr (s.receipts.map fun r =>
        .arr #[originJ r.origin,toJson ((frameCall r).map frameJ)]))]
  Json.mkObj (general ++ route)

private def frameOf (j : Json) : Result (Frames.Command (RuleRequest × Claim)) := do
  match ← j.getArr? with
  | #[.str "ret"] => return .ret
  | #[.str "cite",n] => return .enter (.citation (← n.getNat?))
  | #[.str "enter",w,c] => return .enter (.inference (.applyRule (← witnessOf w,← claimOf c)))
  | _ => throw "malformed frame command"

private def readArtifact (s : Source) (j : Json) : Result (Backend × Array Receipt) := do
  insist ((← j.getObjValAs? Nat "version") == 1) "wrong format version"
  insist ((← j.getObjVal? "snapshot") == snapshotJ s.snapshot) "snapshot authority mismatch"
  insist ((← j.getObjVal? "schedule") == Json.arr (s.layout.map placementJ)) "native occurrence schedule mismatch"
  insist ((← j.getObjValAs? Nat "root") == s.root && (← claimOf (← j.getObjVal? "claim")) == s.claim) "incorrect root"
  let tag ← j.getObjValAs? String "presentation"
  let (mode, body) ← match tag with
    | "dag" => pure (Backend.dag, "nodes")
    | "flat" => pure (Backend.flat, "code")
    | "frames" => pure (Backend.frames, "blocks")
    | _ => throw "unknown presentation"
  let expectedFields := if mode == .flat then 8 else 7
  insist ((← j.getObj?).size == expectedFields) "unexpected artifact fields"
  let items ← j.getObjValAs? (Array Json) body
  insist (items.size == s.receipts.size) "incomplete or extended journal"
  let mut keys := #[]
  if mode == .flat then
    keys ← j.getObjValAs? (Array Json) "keys"
    insist (keys.size == items.size) "incomplete or extended installation"
  let mut rows := #[]
  for item in items do
    let pos := rows.size
    let r : Receipt ← match mode with
      | .dag => do
        let #[o,w,c,children] ← item.getArr? | throw "malformed graph node"
        pure ⟨← claimOf c,← witnessOf w,← fromJson? children,← originOf o⟩
      | .flat => do
        let #[o,address,children] ← item.getArr? | throw "malformed flat instruction"
        let idx ← address.getNat?
        insist (idx == pos) "unlicensed flat key position"
        let #[w,c] ← keys[idx]!.getArr? | throw "malformed installed key"
        pure ⟨← claimOf c,← witnessOf w,← fromJson? children,← originOf o⟩
      | .frames => do
        let #[o,t] ← item.getArr? | throw "malformed frame block"
        let tape ← (← t.getArr?).mapM frameOf
        let some r := Cited.readBlock? (← originOf o,tape.toList) | throw "unbalanced or unordered frame block"
        pure r
    let some expected := s.receipts[pos]? | throw "unknown source row"
    insist (r.origin == expected.origin && r.parents == expected.parents && r.conclusion == expected.conclusion &&
      r.witness == expected.witness) s!"native proof occurrence differs at row {pos}"
    rows := rows.push r
  return (mode,rows)

private def returnWire (s : Source) (rows : Array Receipt) : Result String := do
  let snap := s.snapshot
  let mut wire := #[s!"SNAP {snap.frontier} {snap.slots.size} {snap.truth} {snap.falsity} {snap.challenge}"]
  let mut slots : Std.HashMap Nat Nat := {}
  for i in [:snap.slots.size] do
    let some c := snap.slots[i]? | throw "unknown snapshot slot"
    slots := slots.insert i (i+1)
    wire := wire.push s!"SLOT {i} {c.out} {c.f} {c.x} {c.y}"
  let mut atRow := snap.slots.size+1
  let mut frontier := snap.frontier
  for placement in s.layout do
    match placement with
    | .allocate expected =>
      insist (expected == frontier+1) "wrong allocation on return"
      frontier := expected
      wire := wire.push s!"OPAQUE {expected}"
    | .declare d .. =>
      let some r := rows[atRow]? | throw "missing definition"
      let .definition k := r.witness | throw "expected a definition witness"
      let c := r.conclusion
      insist (k+2 == frontier+1 && k+2 == c.out) "wrong returned fresh symbol"
      frontier := c.out
      wire := wire.push s!"DEF {c.out} {c.f} {c.x} {c.y} {d}"
      slots := slots.insert d atRow
      atRow := atRow+1
    | .save d is =>
      let some r := rows[atRow]? | throw "missing inference"
      insist ((is.map fun i => slots.getD i 0) == r.parents) "source slot does not name this occurrence"
      let line ← match r.witness,is with
        | .proj1 x y, [] => pure s!"PROJ1 {x} {y} {d}"
        | .proj2 x y, [] => pure s!"PROJ2 {x} {y} {d}"
        | .refl a, [] => pure s!"REFL {a} {d}"
        | .sub1 .., [m,u,v,x] => pure s!"SUB1 {m} {u} {v} {x} {d}"
        | .sub2 .., [m,u,v,x] => pure s!"SUB2 {m} {u} {v} {x} {d}"
        | _,_ => throw "returned inference or native arity differs"
      wire := wire.push line
      slots := slots.insert d atRow
      atRow := atRow+1
  insist (atRow == rows.size && frontier == s.frontier) "incomplete native return"
  return String.intercalate "\n" (wire.push "END").toList ++ "\n"

private def loadNative (path : System.FilePath) : IO Source := do
  let (s,ops) ← IO.ofExcept (parseSource (← IO.FS.readFile path))
  IO.ofExcept (source s ops)

private def receive (s : Source) (file : System.FilePath) : IO (Backend × Array Receipt) := do
  let document ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let (b,rows) ← IO.ofExcept (readArtifact s document)
  unless Indexed.check (s.snapshot.frontier-1) s.declarations s.snapshot.slots.toList b s.claim (rows.toList,s.root) do
    throw (IO.userError "Tier-0 refused the submitted proof")
  return (b,rows)

private def checkSupport (path report : String) : IO Unit := do
  let s ← loadNative path
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile report))
  let base := s.snapshot.frontier - 1
  let input : Certificate := (s.receipts.toList, s.root)
  let some compact := GrantSlice.IndexedSlice.receive base s.declarations s.snapshot.slots input s.claim
    | throw (IO.userError "slice failed")
  let support := GrantSlice.grantsOf compact.1
  let grants := support.map Prod.fst
  let declared := GrantSlice.IndexedSlice.signatureMaskSuffix base s.declarations compact.1
  let defs := s.declarations.toList.zipIdx.filterMap fun (op,i) => match op with
    | .define .. => if base+i ∈ declared then some (base+i+2) else none
    | _ => none
  let cmds := compact.1.filterMap fun r =>
    if r.origin.1 == "micromath.step" || r.origin.1 == "micromath.define" then some r.origin.2 else none
  let usedDefault := compact.1.any fun r => r.origin.1 == "micromath.init"
  unless grants == (← IO.ofExcept (report.getObjValAs? (List Nat) "snapshot_slots")) &&
    defs == (← IO.ofExcept (report.getObjValAs? (List Nat) "definitions")) &&
    cmds == (← IO.ofExcept (report.getObjValAs? (List Nat) "command_occurrences")) &&
    usedDefault == (← IO.ofExcept (report.getObjValAs? Bool "uses_unset")) do
    throw (IO.userError "support disagrees")
  let lhs := support.map Prod.snd
  let reduced := GrantSlice.IndexedSlice.redactSuffix base s.declarations declared
  unless Indexed.check base reduced lhs .dag s.claim compact do
    throw (IO.userError "reduced theory declined")
  IO.println s!"{path}: compressed rows={compact.1.length}, snapshot grants={grants.length}, cited definitions={defs.length}, source commands={cmds.length}, default={usedDefault}, reduced root checked"

def cli (args : List String) : IO Unit := do
  match args with
  | ["support",native,manifest] => checkSupport native manifest
  | ["emit",native,out] =>
    let source ← loadNative native
    let directory := System.FilePath.mk out
    IO.FS.createDirAll directory
    for (mode,name) in [(Backend.dag,"dag"),(.flat,"flat"),(.frames,"frames")] do
      IO.FS.writeFile (directory / (name ++ ".json")) ((artifact source mode).compress ++ "\n")
    IO.println s!"emitted rows={source.receipts.size} commands={source.layout.size} root={source.root}"
  | ["receive",native,file,out] =>
    let source ← loadNative native
    let (b,rows) ← receive source file
    let returned ← IO.ofExcept (returnWire source rows)
    IO.FS.writeFile out returned
    IO.println s!"received {repr b} rows={rows.size} root={source.root} frontier={source.frontier}"
  | ["transport",native,file,target,out] =>
    let source ← loadNative native
    let (old,rows) ← receive source file
    let mode : Backend ← match target with
      | "dag" => pure .dag | "flat" => pure .flat | "frames" => pure .frames
      | _ => throw (IO.userError "unknown target presentation")
    IO.FS.writeFile out ((artifact {source with receipts := rows} mode).compress ++ "\n")
    IO.println s!"transported {repr old} to {target} rows={rows.size} root={source.root}"
  | _ => throw (IO.userError "expected emit SOURCE OUTDIR, receive SOURCE ARTIFACT RETURNED, transport SOURCE INPUT TARGET OUTPUT, or support SOURCE MANIFEST")

end MicromathExchange

def main (args : List String) : IO Unit := MicromathExchange.cli args
