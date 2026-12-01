import Lean
open Lean

/-- Normalize recorded upstream Lean 4.33.1 -> 4.36.0 constant renames. -/
def normConst (n : Name) : Name :=
  let s := n.toString
  match s with
  | "CategoryTheory.CategoryOfElements.π" => `CategoryTheory.Functor.Elements.π
  | "CategoryTheory.CategoryOfElements.map" => `CategoryTheory.NatTrans.mapElements
  | "CategoryTheory.CategoryOfElements" => `CategoryTheory.Functor.Elements
  | "Set.setOf" => `Set.ofPred
  | "stdSimplex" => `Convexity.StdSimplex
  | "Tropical" => `MinTropical
  | _ =>
    if s.startsWith "Tropical." then
      ("MinTropical." ++ (s.drop 9)).toName
    else if (s.splitOn "Tropical").length > 1 && (s.splitOn "MinTropical").length == 1 && !s.startsWith "Mettapedia." then
      (s.replace "Tropical" "MinTropical").toName
    else n

private def mix1 (a b : UInt64) : UInt64 :=
  let x := (a ^^^ b) * (0x100000001b3 : UInt64)
  x ^^^ (x >>> 32)

private def mix2 (a b : UInt64) : UInt64 :=
  let x := (a + b * (0x9e3779b97f4a7c15 : UInt64)) ^^^ (a >>> 27)
  (x * (0xbf58476d1ce4e5b9 : UInt64)) ^^^ (x >>> 31)

private def combine (p : UInt64 × UInt64) (tag : UInt64) : UInt64 × UInt64 :=
  (mix1 p.1 tag, mix2 p.2 (tag + (0x9e3779b97f4a7c15 : UInt64)))

private def combinePair (p q : UInt64 × UInt64) : UInt64 × UInt64 :=
  (mix1 p.1 q.1, mix2 p.2 q.2)

private def hashString128 (s : String) : UInt64 × UInt64 :=
  s.toUTF8.foldl (fun acc b => combine acc b.toUInt64) (0xcbf29ce484222325, 0x84222325cbf29ce4)

/-- DAG-memoized, binder-name-insensitive 128-bit canonical fingerprint of a kernel `Expr`. -/
partial def hashExpr (normalize : Bool) (e : Expr) : StateM (Std.HashMap Expr (UInt64 × UInt64)) (UInt64 × UInt64) := do
  let e := e.consumeMData
  if let some h := (← get).get? e then
    return h
  let h ← match e with
    | .bvar i => pure (combine (1, 1) i.toUInt64)
    | .fvar id => pure (combinePair (2, 2) (hashString128 id.name.toString))
    | .mvar id => pure (combinePair (3, 3) (hashString128 id.name.toString))
    | .sort u => pure (combinePair (4, 4) (hashString128 (toString u)))
    | .const c us =>
      let c' := if normalize then normConst c else c
      let mut acc := combinePair (5, 5) (hashString128 c'.toString)
      for u in us do
        acc := combinePair acc (hashString128 (toString u))
      pure acc
    | .app f a =>
      let hf ← hashExpr normalize f
      let ha ← hashExpr normalize a
      pure (combinePair (combinePair (6, 6) hf) ha)
    | .lam _ d b _ =>
      let hd ← hashExpr normalize d
      let hb ← hashExpr normalize b
      pure (combinePair (combinePair (7, 7) hd) hb)
    | .forallE _ d b _ =>
      let hd ← hashExpr normalize d
      let hb ← hashExpr normalize b
      pure (combinePair (combinePair (8, 8) hd) hb)
    | .letE _ t v b _ =>
      let ht ← hashExpr normalize t
      let hv ← hashExpr normalize v
      let hb ← hashExpr normalize b
      pure (combinePair (combinePair (combinePair (9, 9) ht) hv) hb)
    | .lit (.natVal n) => pure (combinePair (10, 10) (hashString128 (toString n)))
    | .lit (.strVal s) => pure (combinePair (11, 11) (hashString128 s))
    | .mdata _ inner => hashExpr normalize inner
    | .proj s i inner =>
      let s' := if normalize then normConst s else s
      let hi ← hashExpr normalize inner
      pure (combinePair (combine (combinePair (12, 12) (hashString128 s'.toString)) i.toUInt64) hi)
  modify fun m => m.insert e h
  return h

/-- Depth-bounded human-readable type summary for mismatch diagnostics. -/
partial def shortExpr (depth : Nat) : Expr → String
  | e =>
    if depth == 0 then "…"
    else
      match e.consumeMData with
      | .bvar i => s!"#{i}"
      | .fvar id => id.name.toString
      | .mvar id => s!"?{id.name}"
      | .sort u => s!"Sort({u})"
      | .const c _ => (normConst c).toString
      | .app f a => s!"({shortExpr (depth - 1) f} {shortExpr (depth - 1) a})"
      | .lam _ d b _ => s!"(λ:{shortExpr (depth - 1) d}. {shortExpr (depth - 1) b})"
      | .forallE _ d b _ => s!"(∀:{shortExpr (depth - 1) d}. {shortExpr (depth - 1) b})"
      | .letE _ t _ b _ => s!"(let:{shortExpr (depth - 1) t} in {shortExpr (depth - 1) b})"
      | .lit (.natVal n) => toString n
      | .lit (.strVal s) => reprStr s
      | .mdata _ inner => shortExpr depth inner
      | .proj s i inner => s!"({normConst s}.{i} {shortExpr (depth - 1) inner})"

def fmtHex (p : UInt64 × UInt64) : String :=
  s!"{p.1}:{p.2}"

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "usage: dump_decls.lean <Mod1> [Mod2 ...]"
    IO.Process.exit 2
  initSearchPath (← findSysroot)
  let mods := args.toArray.map fun s => ({ module := s.toName } : Import)
  let env ← importModules mods {} (trustLevel := 1024)
  for modStr in args do
    let modName := modStr.toName
    match env.getModuleIdx? modName with
    | none => IO.println s!"MISSING_MODULE\t{modStr}"
    | some idx =>
      let names := env.header.moduleData[idx.toNat]!.constNames
      for n in names do
        if n.isInternalDetail then continue
        let s := n.toString
        if (s.splitOn "._proof_").length > 1 || (s.splitOn ".match_").length > 1 || (s.splitOn ".eq_").length > 1 then continue
        match env.find? n with
        | none => pure ()
        | some ci =>
          let kind := match ci with
            | .axiomInfo _ => "axiom"
            | .defnInfo _ => "def"
            | .thmInfo _ => "thm"
            | .opaqueInfo _ => "opaque"
            | .quotInfo _ => "quot"
            | .inductInfo _ => "induct"
            | .ctorInfo _ => "ctor"
            | .recInfo _ => "rec"
          let lvls := ",".intercalate (ci.levelParams.map toString)
          let (rawH, _) := (hashExpr false ci.type).run {}
          let (normH, _) := (hashExpr true ci.type).run {}
          let preview := shortExpr 5 ci.type
          IO.println s!"{modStr}\t{kind}\t{n}\t{lvls}\t{fmtHex rawH}\t{fmtHex normH}\t{preview}"
