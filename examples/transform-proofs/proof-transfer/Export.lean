-- Emit the original expression DAG, including binder types, universe instances and argument order.
namespace CurriculumTransfer
open Lean
structure Table where
  nodes : Std.HashMap Expr Nat := {}
  localDecls : Std.HashSet Name := {}
abbrev Emit := StateT Table CoreM

def levelWire : Level → Json
  | .zero => toJson "0"
  | .succ l => Json.arr #[toJson "succ", levelWire l]
  | .max a b => Json.arr #[toJson "max", levelWire a, levelWire b]
  | .imax a b => Json.arr #[toJson "imax", levelWire a, levelWire b]
  | .param n => Json.arr #[toJson "parameter", toJson n.toString]
  | .mvar _ => toJson "unsolved"

partial def wire (term : Expr) : Emit Nat := do
  let e := term.consumeMData
  if let some i := (← get).nodes[e]? then return i
  let value ← match e with
    | .sort u => pure <| Json.arr #[toJson "sort", levelWire u]
    | .const n us => do
      modify fun st => { st with localDecls := st.localDecls.insert n }
      pure <| Json.arr #[toJson "constant", toJson n.toString, Json.arr (us.map levelWire).toArray]
    | .bvar i => pure <| Json.arr #[toJson "variable", toJson i]
    | .lit (.natVal n) => pure <| Json.arr #[toJson "natural", toJson n]
    | .lit (.strVal s) => pure <| Json.arr #[toJson "string", toJson s]
    | .app f x => return ← store e (.arr #[toJson "app", toJson (← wire f), toJson (← wire x)])
    | .forallE _ d b _ => return ← store e (.arr #[toJson "pi", toJson (← wire d), toJson (← wire b)])
    | .lam _ d b _ => return ← store e (.arr #[toJson "lambda", toJson (← wire d), toJson (← wire b)])
    | .letE _ d v b _ => return ← store e (.arr #[toJson "let",toJson (← wire d),toJson (← wire v),toJson (← wire b)])
    | .proj n i x => return ← store e (.arr #[toJson "projection",toJson n.toString,toJson i,toJson (← wire x)])
    | _ => throwError "non-closed expression in environment export"
  store e value
where
  store (e : Expr) (value : Json) : Emit Nat := do
    let i := (← get).nodes.size
    modify fun st => {st with nodes := st.nodes.insert e i}
    IO.println ("XFER " ++ (Json.arr #[toJson "node", toJson i, value]).compress)
    return i

def entry (tag : String) (n : Name) : Emit Unit := do
  let info ← getConstInfo n
  let t ← wire info.type
  match info.value? true with
  | some v =>
    let b ← wire v
    IO.println ("XFER " ++ (Json.arr #[toJson tag, toJson n.toString, toJson t, toJson b, toJson (info.levelParams.map Name.toString)]).compress)
  | none => throwError "declaration has no proof or definition body: {n}"

def dump (ns : List Name) : CoreM Unit := do
  let _ ← (do
    for n in ns do entry "entry" n
    let mut seen : Std.HashSet Name := {}
    repeat
      let env ← getEnv
      let fresh := ((← get).localDecls.toList.filter fun n =>
        env.getModuleIdxFor? n == none && !ns.contains n && !seen.contains n)
      if fresh.isEmpty then break
      for n in fresh do
        seen := seen.insert n
        match env.find? n with
        | some (.inductInfo v) =>
          let ctors ← v.ctors.mapM fun c => do
            let i ← getConstInfo c
            return Json.arr #[toJson c.toString,toJson (← wire i.type)]
          let fields := (getStructureInfo? env n).map (fun i => i.fieldNames.map Name.toString)
          let a ← wire v.type
          IO.println ("XFER " ++ (Json.arr #[toJson "family",toJson n.toString,toJson a,toJson v.numParams,toJson v.numIndices,Json.arr ctors.toArray,toJson fields]).compress)
        | some v =>
          if (v.value? true).isSome then entry "helper" n
        | none => pure ()
    : Emit Unit).run {}
  pure ()
end CurriculumTransfer
