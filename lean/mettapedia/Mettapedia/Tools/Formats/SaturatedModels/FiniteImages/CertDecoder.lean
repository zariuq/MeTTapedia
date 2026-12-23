module

public import Lean.Data.Json
public import Mettapedia.Logic.SaturatedModels.FiniteImages.CertChecker

/-!
# Standalone Lean JSON Decoder & Verified Bridge for `finite_image_cert_v1` (L2, §5)

Lives strictly in `Tools.Formats.SaturatedModels.FiniteImages` (L2) — NEVER imported by
`Logic.SaturatedModels.FiniteImages` (L1).

Decodes raw `finite_image_cert_v1` JSON strictly (fail-closed on type confusion such as
string-vs-int, missing fields, duplicate table cells, malformed arities, or out-of-range
indices), maps directly into the pure-theory `FiniteImageCert`, and invokes
`checkFiniteImageCert` — establishing the executable decoder-to-judgment bridge
(`decodeAndVerifyCertText_sound`) to `checkFiniteImageCert_sound`.
For a receiving problem use `verifyForTask`, not the self-contained reader.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.SaturatedModels.FiniteImages

open Lean
open Mettapedia.Logic.SaturatedModels.FiniteImages

def expectNatStrict (j : Json) (label : String) : Except String ℕ :=
  match j with
  | .num n =>
      if n.exponent == 0 && n.mantissa >= 0 then
        .ok n.mantissa.toNat
      else
        .error s!"{label}: non-natural number {j}"
  | _ => .error s!"{label}: expected strict natural integer, got {j}"

def expectStrStrict (j : Json) (label : String) : Except String String :=
  match j with
  | .str s => .ok s
  | _ => .error s!"{label}: expected string, got {j}"

def expectArrStrict (j : Json) (label : String) : Except String (Array Json) :=
  match j with
  | .arr xs => .ok xs
  | _ => .error s!"{label}: expected array, got {j}"

def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k |>.mapError (fun _ => s!"missing field '{k}'")

def indexOf? (xs : List String) (s : String) : Option ℕ :=
  let rec go : List String → ℕ → Option ℕ
    | [], _ => none
    | h :: t, i => if h == s then some i else go t (i + 1)
  go xs 0

/-- Decode a JSON AST `["V", name]`, `["C", name]`, or `["F", fn, [args...]]` into `FTerm`,
    strictly tracking variable indices and validating every constant/function symbol. -/
partial def decodeFTerm
    (constNames : List String) (funcNames : List String)
    (varMap : List String) (j : Json) : Except String (FTerm × List String) := do
  let arr ← expectArrStrict j "ast"
  if arr.size < 2 then throw s!"malformed AST node: {j}"
  let tag ← expectStrStrict arr[0]! "ast.tag"
  if tag == "V" then
    if arr.size != 2 then throw s!"malformed var AST: {j}"
    let vname ← expectStrStrict arr[1]! "ast.var"
    match indexOf? varMap vname with
    | some idx => return (.var idx, varMap)
    | none => return (.var varMap.length, varMap ++ [vname])
  else if tag == "C" then
    if arr.size != 2 then throw s!"malformed const AST: {j}"
    let cname ← expectStrStrict arr[1]! "ast.const"
    match indexOf? constNames cname with
    | some idx => return (.const idx, varMap)
    | none => throw s!"unknown constant '{cname}'"
  else if tag == "F" then
    if arr.size != 3 then throw s!"malformed app AST: {j}"
    let fname ← expectStrStrict arr[1]! "ast.func"
    let fidx ← match indexOf? funcNames fname with
      | some idx => pure idx
      | none => throw s!"unknown function '{fname}'"
    let rawArgs ← expectArrStrict arr[2]! "ast.args"
    let mut vm := varMap
    let mut outArgs : List FTerm := []
    for a in rawArgs do
      let (at', vm') ← decodeFTerm constNames funcNames vm a
      vm := vm'
      outArgs := outArgs ++ [at']
    return (.app fidx outArgs, vm)
  else
    throw s!"unknown AST tag '{tag}'"

def decodeEqPair
    (constNames : List String) (funcNames : List String) (j : Json) :
    Except String (FTerm × FTerm) := do
  let arr ← expectArrStrict j "eq"
  if arr.size != 2 then throw s!"equation pair must have length 2"
  let (l, vm1) ← decodeFTerm constNames funcNames [] arr[0]!
  let (r, _) ← decodeFTerm constNames funcNames vm1 arr[1]!
  return (l, r)

def decodeDagNode
    (constNames : List String) (funcNames : List String) (j : Json) :
    Except String FDagNode := do
  let jelem ← getField j "elem"
  let elem ← expectNatStrict jelem "dag.elem"
  let jkind ← getField j "kind"
  let kind ← expectStrStrict jkind "dag.kind"
  let jsym ← getField j "sym"
  let sym ← expectStrStrict jsym "dag.sym"
  let jargs ← getField j "args"
  let rawArgs ← expectArrStrict jargs "dag.args"
  if kind == "const" then
    if !rawArgs.isEmpty then throw s!"const DAG node has non-empty args"
    match indexOf? constNames sym with
    | some cidx => return .const elem cidx
    | none => throw s!"unknown DAG constant '{sym}'"
  else if kind == "app" then
    let fidx ← match indexOf? funcNames sym with
      | some i => pure i
      | none => throw s!"unknown DAG function '{sym}'"
    let mut args : List ℕ := []
    for a in rawArgs do
      let v ← expectNatStrict a "dag.arg"
      args := args ++ [v]
    return .app elem fidx args
  else
    throw s!"unknown DAG node kind '{kind}'"

def jsonObjectNames (j : Json) : Except String (List String) :=
  match j with
  | .obj kv => .ok (kv.toList.map Prod.fst)
  | _ => .error "expected object"

/-- Decode a raw `finite_image_cert_v1` JSON object strictly into `FiniteImageCert`.
    Rejects non-matching schema, integer/string coercion, duplicate table cells,
    incomplete tables, and unknown symbols fail-closed. -/
def decodeFiniteImageCertJson (j : Json) : Except String FiniteImageCert := do
  let jschema ← getField j "schema"
  let schema ← expectStrStrict jschema "schema"
  if schema != "finite_image_cert_v1" then
    throw s!"unsupported schema '{schema}'"
  let jk ← getField j "carrier_size"
  let k ← expectNatStrict jk "carrier_size"
  if k == 0 then throw "carrier_size must be >= 1"

  let alpha ← getField j "alphabet"
  let sig ← getField alpha "signature"
  let jconsts ← getField sig "constants"
  let rawConsts ← expectArrStrict jconsts "signature.constants"
  let mut constNames : List String := []
  for jc in rawConsts do
    let cn ← expectStrStrict jc "constant_name"
    if constNames.contains cn then throw s!"duplicate constant '{cn}'"
    constNames := constNames ++ [cn]

  let rawFuncsObj ← getField sig "functions"
  let funcPairs ← match (rawFuncsObj : Json) with
    | Json.obj kvs => pure (kvs.toList.mergeSort (fun a b => a.1 ≤ b.1))
    | _ => throw "signature.functions must be a JSON object"
  let mut funcNames : List String := []
  let mut funcArities : List ℕ := []
  for (fn, jar) in funcPairs do
    let ar ← expectNatStrict jar s!"arity({fn})"
    funcNames := funcNames ++ [fn]
    funcArities := funcArities ++ [ar]

  -- Decode constant table strictly
  let ctabObj ← getField j "const_table"
  if (← jsonObjectNames ctabObj).length != constNames.length then throw "extra constant"
  let mut constTable : List ℕ := []
  for cn in constNames do
    let jv ← getField ctabObj cn
    let v ← expectNatStrict jv s!"const_table[{cn}]"
    constTable := constTable ++ [v]

  -- Decode function tables strictly, checking exact cell count & NO duplicate cells!
  let ftabsObj ← getField j "func_tables"
  if (← jsonObjectNames ftabsObj).length != funcNames.length then throw "extra function"
  let mut funcTables : List (List ℕ) := []
  for (fn, ar) in List.zip funcNames funcArities do
    let jrows ← getField ftabsObj fn
    let rawRows : Array Json ← expectArrStrict jrows s!"func_tables[{fn}]"
    let expected := k ^ ar
    if rawRows.size != expected then
      throw s!"func_tables[{fn}] length {rawRows.size} != {expected}"
    let mut dense : Array (Option ℕ) := Array.replicate expected none
    for r in rawRows do
      let jrargs ← getField r "args"
      let rawArgs : Array Json ← expectArrStrict jrargs s!"{fn}.args"
      if rawArgs.size != ar then throw s!"{fn}: arg tuple length mismatch"
      let mut argNums : List ℕ := []
      for a in rawArgs do
        let av ← expectNatStrict a s!"{fn}.arg"
        if av >= k then throw s!"{fn}: arg {av} >= {k}"
        argNums := argNums ++ [av]
      let jval ← getField r "val"
      let val ← expectNatStrict jval s!"{fn}.val"
      let idx := tupleIndex k argNums
      if idx >= expected then throw s!"{fn}: tuple index out of range"
      match dense[idx]! with
      | some _ => throw s!"duplicate cell in func_tables[{fn}] at {argNums}"
      | none => dense := dense.set! idx (some val)
    let mut flat : List ℕ := []
    for opt in dense do
      match opt with
      | none => throw s!"incomplete table in func_tables[{fn}]"
      | some v => flat := flat ++ [v]
    funcTables := funcTables ++ [flat]

  -- Decode final equations
  let jeqs ← getField j "final_equations"
  let rawEqs ← expectArrStrict jeqs "final_equations"
  let mut eqs : List (FTerm × FTerm) := []
  for je in rawEqs do
    let p ← decodeEqPair constNames funcNames je
    eqs := eqs ++ [p]

  -- Decode goals
  let jgoals ← getField j "goal_distinctions"
  let rawGoals ← expectArrStrict jgoals "goal_distinctions"
  let mut goals : List (FTerm × FTerm) := []
  for jg in rawGoals do
    let p ← decodeEqPair constNames funcNames jg
    goals := goals ++ [p]

  -- Decode acyclic reachability DAG
  let jdag ← getField j "reachability_dag"
  let rawDag ← expectArrStrict jdag "reachability_dag"
  let mut dag : List FDagNode := []
  for jd in rawDag do
    let nd ← decodeDagNode constNames funcNames jd
    dag := dag ++ [nd]

  return {
    carrierSize := k
    nConsts := constNames.length
    funcArities := funcArities
    constTable := constTable
    funcTables := funcTables
    equations := eqs
    goals := goals
    dag := dag
  }

/-- Decode raw JSON text AND run the kernel-proved Boolean verifier `checkFiniteImageCert`. -/
def decodeAndVerifyCertText (text : String) : Except String FiniteImageCert := do
  let j ← Json.parse text |>.mapError (fun e => s!"JSON parse error: {e}")
  let cert ← decodeFiniteImageCertJson j
  if checkFiniteImageCert cert then
    return cert
  else
    throw "reflected semantic verification checkFiniteImageCert returned false"

/-- **Decoder-to-Judgment Soundness Bridge (§5)**:
    Whenever `decodeAndVerifyCertText text = .ok cert`, `checkFiniteImageCert cert = true`
    holds unconditionally — directly unlocking `checkFiniteImageCert_sound`! -/
theorem decodeAndVerifyCertText_sound (text : String) (cert : FiniteImageCert)
    (h : decodeAndVerifyCertText text = .ok cert) :
    checkFiniteImageCert cert = true := by
  simp only [decodeAndVerifyCertText, bind, Except.bind] at h
  cases hparse : Json.parse text with
  | error e => simp [hparse, Except.mapError] at h
  | ok j =>
      simp only [hparse, Except.mapError] at h
      cases hdec : decodeFiniteImageCertJson j with
      | error e => simp [hdec] at h
      | ok c =>
          simp only [hdec] at h
          cases hchk : checkFiniteImageCert c with
          | false => simp [hchk] at h
          | true =>
              simp only [hchk, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
              subst h; exact hchk

/-- Lift a source term along a checked inclusion. Only names are
translated: variable occurrences still share one environment per equation. -/
partial def liftInput (cm fm : Json) (t : Json) : Except String Json := do
  let a ← expectArrStrict t "source term"
  match a.toList with
  | [.str "V", .str _] => return t
  | [.str "C", .str c] => return .arr #[.str "C", ← getField cm c]
  | [.str "F", .str f, .arr children] =>
      let args ← children.mapM (liftInput cm fm)
      return .arr #[.str "F", ← getField fm f, .arr args]
  | _ => throw "malformed source term"

/-- A packet describes a candidate table. It cannot change the alphabet,
laws or questions fixed by the receiver. Hashes are labels; the task
itself is supplied separately and checked field by field. -/
def bindTask (task packet : Json) : Except String Json := do
  let a ← getField packet "alphabet"
  for field in ["signature", "original_signature", "inclusion"] do
    if (← getField a field) != (← getField task field) then throw s!"wrong {field}"
  for field in ["task_hash", "final_equations", "goal_distinctions", "source_obligations"] do
    if (← getField packet field) != (← getField task field) then throw s!"wrong {field}"
  if (← getField packet "order") != ((task.getObjVal? "order").toOption.getD .null) then
    throw "wrong order"
  let target ← getField task "signature"
  let orig ← getField task "original_signature"
  let inc ← getField task "inclusion"
  let cm ← getField inc "const_map"
  let fm ← getField inc "func_map"
  let srcC ← expectArrStrict (← getField orig "constants") "source constants"
  let dstC ← expectArrStrict (← getField target "constants") "target constants"
  let srcF ← getField orig "functions"
  let dstF ← getField target "functions"
  if (← jsonObjectNames cm).length != srcC.size || (← jsonObjectNames fm) != (← jsonObjectNames srcF) then
    throw "incomplete inclusion"
  let mut seen := #[]
  for c in srcC do
    let image ← getField cm (← expectStrStrict c "source constant")
    if !dstC.contains image || seen.contains image then throw "invalid constant map"
    seen := seen.push image
  let mut fs : Array String := #[]
  for f in ← jsonObjectNames srcF do
    let image ← expectStrStrict (← getField fm f) "mapped function"
    if (← getField srcF f) != (← getField dstF image) || fs.contains image then
      throw "invalid function map"
    fs := fs.push image
  let mut eqs ← expectArrStrict (← getField task "final_equations") "final equations"
  for pair in ← expectArrStrict (← getField task "source_obligations") "source equations" do
    let terms ← expectArrStrict pair "source equation"
    let lifted := Json.arr (← terms.mapM (liftInput cm fm))
    if !eqs.contains lifted then eqs := eqs.push lifted
  return packet.setObjVal! "final_equations" (.arr eqs)

/-- Verify the union of final and lifted source equations. This is a
mathematical check, not validation of optional provenance or timings. -/
def verifyForTask (task packet : Json) : Except String FiniteImageCert := do
  let bound ← bindTask task packet
  let cert ← decodeFiniteImageCertJson bound
  if checkFiniteImageCert cert then return cert
  throw "invalid finite image"

theorem verifyForTask_sound (task packet : Json) (cert : FiniteImageCert)
    (ok : verifyForTask task packet = .ok cert) :
    ∃ bound, bindTask task packet = .ok bound ∧
      decodeFiniteImageCertJson bound = .ok cert ∧ checkFiniteImageCert cert = true := by
  cases h : bindTask task packet with
  | error e => simp [verifyForTask, h, bind, Except.bind] at ok
  | ok bound =>
    cases hd : decodeFiniteImageCertJson bound with
    | error e => simp [verifyForTask, h, hd, bind, Except.bind] at ok
    | ok c =>
      cases hc : checkFiniteImageCert c <;>
        simp [verifyForTask, h, hd, hc, bind, Except.bind, pure, Except.pure,
              throw] at ok
      subst c
      exact ⟨bound, rfl, hd, hc⟩

#print axioms verifyForTask_sound

#print axioms decodeAndVerifyCertText_sound

end Mettapedia.Tools.Formats.SaturatedModels.FiniteImages
