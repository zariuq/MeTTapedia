import Lean.Data.Json
import Mettapedia.Logic.SaturatedModels.OrderedDirectVerifier

/-!
# Zero-Trust Verified Lean 4 Decoder & Full-Corpus Checker for 304 Ordered Completions

Lives strictly in `Mettapedia/Tools/Formats/SaturatedModels` (never imported by mathematical
theory). Parses raw TPTP CNFs from `manifest_817.json` and raw S-expression certificates from
`models/<id>.json` directly into typed `DynSig`, `SigInclusion`, `KBOSpec` / `LPOSpec` (via
kernel-proved `mkKBOSpec?` / `mkLPOSpec?`), `checkMinConstKBO` / `checkMinConstLPO`, and
invokes the kernel-proved reflected verifiers:
- `OrderedDirect.verifyOrderedModelDirect` (sound via `verifyOrderedModelDirect_sound`),
- `OrderedDirect.checkPumpingRayMin` (sound via `checkPumpingRayMin_infinite`),
- `OrderedDirect.checkSigma0RayDef` (sound via `origSubalgebra_infinite_of_sigma0_ray`).

Also runs mandatory mutation negative controls confirming that altered signatures, corrupted
precedences, mutated axioms, flipped goal polarity, and corrupted ray leaves are refused.
-/

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.SaturatedModels.OrderedCertDecoder

open Lean (Json)
open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open Mettapedia.Logic.SaturatedModels.OrderedDirect

/-! ## 1. Minimal S-Expression Parser -/

inductive SExp where
  | atom : String → SExp
  | list : List SExp → SExp
  deriving Repr, Inhabited

private def tokenizeSExp (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
        let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        acc.reverse
    | c :: rest =>
        if c == '(' || c == ')' then
          let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
          go rest [] (c.toString :: acc)
        else if c.isWhitespace then
          let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
          go rest [] acc
        else
          go rest (c :: cur) acc
  go s.toList [] []

private partial def parseSExpTokens : List String → Except String (SExp × List String)
  | [] => .error "unexpected EOF in SExp"
  | ")" :: _ => .error "unexpected ')' in SExp"
  | "(" :: rest =>
      let rec goList (ts : List String) (acc : List SExp) : Except String (SExp × List String) :=
        match ts with
        | [] => .error "unclosed '(' in SExp"
        | ")" :: rest' => .ok (.list acc.reverse, rest')
        | _ => do
            let (item, rest') ← parseSExpTokens ts
            goList rest' (item :: acc)
      goList rest []
  | tok :: rest => .ok (.atom tok, rest)

def parseSExp (s : String) : Except String SExp := do
  let (e, rest) ← parseSExpTokens (tokenizeSExp s)
  if rest.isEmpty then .ok e else .error s!"trailing tokens in SExp: {rest.take 5}"

/-! ## 2. Minimal TPTP CNF Parser (Unit Equational CNFs) -/

inductive RawTerm where
  | var : String → RawTerm
  | const : String → RawTerm
  | app : String → List RawTerm → RawTerm
  deriving Repr, BEq, Inhabited

structure RawCNFProblem where
  axL : RawTerm
  axR : RawTerm
  goalL : RawTerm
  goalR : RawTerm
  deriving Repr

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private partial def tokenizeTPTP (s : String) : List String :=
  -- Strip `%` line comments first
  let stripped := "\n".intercalate <|
    (s.splitOn "\n").map fun line =>
      match line.splitOn "%" with
      | [] => ""
      | h :: _ => h
  let rec go (cs : List Char) (acc : List String) : List String :=
    match cs with
    | [] => acc.reverse
    | c :: rest =>
        if c.isWhitespace then go rest acc
        else if c == '!' then
          match rest with
          | '=' :: rest' => go rest' ("!=" :: acc)
          | _ => go rest ("!" :: acc)
        else if c == '=' || c == '(' || c == ')' || c == ',' || c == '.' then
          go rest (c.toString :: acc)
        else if isIdentChar c then
          let rec takeId (xs : List Char) (buf : List Char) : (String × List Char) :=
            match xs with
            | ch :: tl => if isIdentChar ch then takeId tl (ch :: buf) else (String.ofList buf.reverse, xs)
            | [] => (String.ofList buf.reverse, [])
          let (ident, rest') := takeId (c :: rest) []
          go rest' (ident :: acc)
        else
          go rest (c.toString :: acc)
  go stripped.toList []

private partial def parseRawTerm (ts : List String) : Except String (RawTerm × List String) :=
  match ts with
  | [] => .error "unexpected EOF in TPTP term"
  | name :: rest =>
      match rest with
      | "(" :: rest1 =>
          let rec parseArgs (xs : List String) (acc : List RawTerm) : Except String (List RawTerm × List String) := do
            let (arg, xs1) ← parseRawTerm xs
            match xs1 with
            | "," :: xs2 => parseArgs xs2 (arg :: acc)
            | ")" :: xs2 => .ok ((arg :: acc).reverse, xs2)
            | _ => .error s!"expected ',' or ')' in TPTP args, got {xs1.take 4}"
          do
            let (args, rest2) ← parseArgs rest1 []
            .ok (.app name args, rest2)
      | _ =>
          match name.toList with
          | c :: _ =>
              if c.isUpper then .ok (.var name, rest)
              else .ok (.const name, rest)
          | [] => .error "empty TPTP identifier"

private partial def parseTPTPCNFs (s : String) : Except String RawCNFProblem := do
  let toks := tokenizeTPTP s
  let rec go (xs : List String) (pos : List (RawTerm × RawTerm)) (neg : List (RawTerm × RawTerm)) :
      Except String (List (RawTerm × RawTerm) × List (RawTerm × RawTerm)) :=
    match xs with
    | [] => .ok (pos.reverse, neg.reverse)
    | "cnf" :: "(" :: _name :: "," :: _role :: "," :: rest => do
        -- Optional enclosing parentheses around literal
        let (hasParen, rest1) := match rest with | "(" :: r => (true, r) | r => (false, r)
        let (lhs, rest2) ← parseRawTerm rest1
        let (isPos, rest3) ← match rest2 with
          | "=" :: r => Except.ok (true, r)
          | "!=" :: r => Except.ok (false, r)
          | _ => Except.error s!"expected '=' or '!=' in CNF, got {rest2.take 4}"
        let (rhs, rest4) ← parseRawTerm rest3
        let rest5 ← if hasParen then
            match rest4 with | ")" :: r => Except.ok r | _ => Except.error "missing ')' around literal"
          else Except.ok rest4
        match rest5 with
        | ")" :: "." :: rest6 =>
            if isPos then go rest6 ((lhs, rhs) :: pos) neg
            else go rest6 pos ((lhs, rhs) :: neg)
        | _ => .error s!"expected ').' at end of CNF, got {rest5.take 4}"
    | _ => .error s!"unexpected TPTP tokens: {xs.take 6}"
  let (pos, neg) ← go toks [] []
  match pos, neg with
  | [(axL, axR)], [(gL, gR)] => .ok ⟨axL, axR, gL, gR⟩
  | _, _ => .error s!"expected 1 positive & 1 negative unit equation, got {pos.length} pos, {neg.length} neg"

private def collectRawSig : RawTerm → (List String × List (String × ℕ))
  | .var _ => ([], [])
  | .const c => ([c], [])
  | .app f args =>
      let subs := args.map collectRawSig
      let cs := subs.flatMap Prod.fst
      let fs := (f, args.length) :: subs.flatMap Prod.snd
      (cs, fs)

private def dedupList {α : Type*} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ## 3. Typed Decoding into `DynSig` and Reflected Verification -/

private def findIdx? (xs : List String) (s : String) : Option (Fin xs.length) :=
  let rec go (i : ℕ) : (l : List String) → (h : i + l.length = xs.length) → Option (Fin xs.length)
    | [], _ => none
    | y :: ys, h =>
        if y == s then some ⟨i, by simp at h; omega⟩
        else go (i + 1) ys (by simp at h; omega)
  go 0 xs (Nat.zero_add _)

private def parseVarNum (v : String) (vmap : List (String × ℕ)) : (ℕ × List (String × ℕ)) :=
  match vmap.find? (fun p => p.1 == v) with
  | some (_, n) => (n, vmap)
  | none =>
      let n := vmap.length
      (n, vmap ++ [(v, n)])

private def rawToTerm {nc nf : ℕ} {ar : Fin nf → ℕ}
    (consts : List String) (hc : consts.length = nc)
    (funcs : List (String × ℕ)) (hf : funcs.length = nf)
    (har : ∀ i : Fin nf, (funcs.get (hf ▸ i)).2 = ar i)
    (vmap : List (String × ℕ)) :
    RawTerm → Except String (Term (DynSig nc nf ar) × List (String × ℕ))
  | .var x =>
      let (n, vmap') := parseVarNum x vmap
      .ok (.var n, vmap')
  | .const c =>
      match findIdx? consts c with
      | some idx => .ok (.const (hc ▸ idx), vmap)
      | none => .error s!"unknown constant '{c}'"
  | .app f args =>
      match findIdx? (funcs.map Prod.fst) f with
      | none => .error s!"unknown function '{f}'"
      | some fidx =>
          let ffin : Fin nf := (by simp [hf] : (funcs.map Prod.fst).length = nf) ▸ fidx
          if hlen : args.length = ar ffin then do
            let rec convertArgs (xs : List RawTerm) (vm : List (String × ℕ)) :
                Except String (List (Term (DynSig nc nf ar)) × List (String × ℕ)) :=
              match xs with
              | [] => .ok ([], vm)
              | a :: rest => do
                  let (ta, vm1) ← rawToTerm consts hc funcs hf har vm a
                  let (ts, vm2) ← convertArgs rest vm1
                  .ok (ta :: ts, vm2)
            let (tlist, vm') ← convertArgs args vmap
            if htl : tlist.length = ar ffin then
              .ok (.app ffin (fun i => tlist[i.val]'(by have := i.isLt; change i.val < ar ffin at this; omega)), vm')
            else .error "internal arity mismatch"
          else .error s!"arity mismatch for '{f}': got {args.length}, expected {ar ffin}"

private partial def rawToGround {nc nf : ℕ} {ar : Fin nf → ℕ}
    (consts : List String) (hc : consts.length = nc)
    (funcs : List (String × ℕ)) (hf : funcs.length = nf)
    (har : ∀ i : Fin nf, (funcs.get (hf ▸ i)).2 = ar i) :
    RawTerm → Except String (GroundTerm (DynSig nc nf ar))
  | .var x => .error s!"unexpected variable '{x}' in ground term"
  | .const c =>
      match findIdx? consts c with
      | some idx => .ok (.const (hc ▸ idx))
      | none => .error s!"unknown ground constant '{c}'"
  | .app f args =>
      match findIdx? (funcs.map Prod.fst) f with
      | none => .error s!"unknown ground function '{f}'"
      | some fidx =>
          let ffin : Fin nf := (by simp [hf] : (funcs.map Prod.fst).length = nf) ▸ fidx
          if hlen : args.length = ar ffin then do
            let glist ← args.mapM (rawToGround consts hc funcs hf har)
            if hgl : glist.length = ar ffin then
              .ok (.app ffin (fun i => glist[i.val]'(by have := i.isLt; change i.val < ar ffin at this; omega)))
            else .error "internal ground arity mismatch"
          else .error s!"ground arity mismatch for '{f}'"

private partial def sexpToRawTerm : SExp → Except String RawTerm
  | .list [.atom "Var", .atom x] => .ok (.var x)
  | .list [.atom "Const", .atom c] => .ok (.const c)
  | .list [.atom "App", .atom f, .list args] => do
      let rargs ← args.mapM sexpToRawTerm
      .ok (.app f rargs)
  | e => .error s!"malformed SExp term: {repr e}"

private def sexpToNat : SExp → Except String ℕ
  | .atom s =>
      match s.toNat? with
      | some n => .ok n
      | none => .error s!"expected Nat, got '{s}'"
  | e => .error s!"expected Nat atom, got {repr e}"

private def sexpToSymList : SExp → Except String (List String)
  | .list xs => xs.mapM fun
      | .atom s => .ok s
      | e => .error s!"expected symbol atom, got {repr e}"
  | e => .error s!"expected symbol list, got {repr e}"

private def sexpToFuncList : SExp → Except String (List (String × ℕ))
  | .list xs => xs.mapM fun
      | .list [.atom f, n] => do let ar ← sexpToNat n; .ok (f, ar)
      | e => .error s!"expected (func arity), got {repr e}"
  | e => .error s!"expected func list, got {repr e}"

private def sexpToWeightList : SExp → Except String (List (String × ℕ))
  | .list xs => xs.mapM fun
      | .list [.atom sym, n] => do let w ← sexpToNat n; .ok (sym, w)
      | e => .error s!"expected (sym weight), got {repr e}"
  | e => .error s!"expected weight list, got {repr e}"

private def sexpToEqList : SExp → Except String (List (RawTerm × RawTerm))
  | .list xs => xs.mapM fun
      | .list [.atom "Eq", l, r] => do
          let rl ← sexpToRawTerm l
          let rr ← sexpToRawTerm r
          .ok (rl, rr)
      | e => .error s!"expected (Eq l r), got {repr e}"
  | e => .error s!"expected eq list, got {repr e}"

structure VerifyRowResult where
  id : String
  ok : Bool
  orderKind : String
  eqCount : ℕ
  activeDirCount : ℕ
  activeCPCount : ℕ
  minConst : String
  rayOk : Bool
  origSigExt : Bool
  rayExt : Bool
  sigma0DefOk : Option Bool
  errorMsg : String
  deriving Repr

/-- Optional verified Σ₀ ground definitions for the 3 extended-ray finite-model cases. -/
private def sigma0RayDefFor (pid : String) : Option RawTerm :=
  match pid with
  | "2700_2035" => some (.app "m" [.app "m" [.const "a", .const "a"], .const "a"])
  | "907_1426"  => some (.app "m" [.const "a", .app "m" [.const "a", .const "a"]])
  | "907_614"   => some (.app "m" [.app "m" [.const "a", .const "a"], .const "a"])
  | _ => none

/-- Core zero-trust decoder + reflected verification of ONE problem + certificate + ray! -/
def verifySingleRow (pid : String) (cnfRaw : String) (certStr : String)
    (rayLeaves : List String) (raySym : String) (rayBase rayStep : List ℕ)
    (mutate : String := "") : VerifyRowResult :=
  let fail (msg : String) : VerifyRowResult :=
    ⟨pid, false, "?", 0, 0, 0, "?", false, false, false, none, msg⟩
  match (do
    let prob ← parseTPTPCNFs cnfRaw
    let (ocs1, ofs1) := collectRawSig prob.axL
    let (ocs2, ofs2) := collectRawSig prob.axR
    let (ocs3, ofs3) := collectRawSig prob.goalL
    let (ocs4, ofs4) := collectRawSig prob.goalR
    let origConsts := dedupList (ocs1 ++ ocs2 ++ ocs3 ++ ocs4)
    let origFuncs := dedupList (ofs1 ++ ofs2 ++ ofs3 ++ ofs4)
    let sx ← parseSExp certStr
    let (extConsts, extFuncs, orderSExp, rawEqs, fuel) ← match sx with
      | .list [.atom "OrderedCompletionCert", .list [.atom "Sig", cS, fS], ordS, eqS, _cpH, _axH, fuelS] => do
          let ecs ← sexpToSymList cS
          let efs ← sexpToFuncList fS
          let eqs ← sexpToEqList eqS
          let fl ← sexpToNat fuelS
          .ok (ecs, efs, ordS, eqs, fl)
      | _ => .error "malformed OrderedCompletionCert"
    let extConsts := if mutate == "drop_const" then extConsts.drop 1 else extConsts
    -- Build typed original & extended DynSigs
    let nc0 := origConsts.length
    let nf0 := origFuncs.length
    let ar0 : Fin nf0 → ℕ := fun i => (origFuncs.get i).2
    let nc := extConsts.length
    let nf := extFuncs.length
    let ar : Fin nf → ℕ := fun i => (extFuncs.get i).2
    -- Build verified SigInclusion `inc : SigInclusion σ₀ σ`
    let mapConstFn (c0 : Fin nc0) : Except String (Fin nc) :=
      match findIdx? extConsts (origConsts.get c0) with
      | some c => .ok c
      | none => .error s!"original constant '{origConsts.get c0}' missing from extSig"
    let mapFuncFn (f0 : Fin nf0) : Except String (Fin nf) :=
      let (fname, far) := origFuncs.get f0
      match findIdx? (extFuncs.map Prod.fst) fname with
      | none => .error s!"original function '{fname}' missing from extSig"
      | some fidx =>
          let ffin : Fin nf := (by simp [nf] : (extFuncs.map Prod.fst).length = nf) ▸ fidx
          if ar ffin == far then .ok ffin
          else .error s!"arity mismatch on '{fname}'"
    let cMapList ← (List.finRange nc0).mapM mapConstFn
    let fMapList ← (List.finRange nf0).mapM mapFuncFn
    if hcml : cMapList.length = nc0 then
      if hfml : fMapList.length = nf0 then
        if hArOk : ∀ f0 : Fin nf0, ar (fMapList[f0.val]'(by omega)) = ar0 f0 then
          let inc : SigInclusion (DynSig nc0 nf0 ar0) (DynSig nc nf ar) := {
            mapConst := fun c0 => cMapList[c0.val]'(by omega)
            mapFunc := fun f0 => fMapList[f0.val]'(by omega)
            mapFunc_arity := hArOk
            mapVar := id
          }
          -- Convert original axiom & ground goal
          let (axLT, vm1) ← rawToTerm (ar := ar0) origConsts rfl origFuncs rfl (fun _ => rfl) [] prob.axL
          let (axRT, _)   ← rawToTerm (ar := ar0) origConsts rfl origFuncs rfl (fun _ => rfl) vm1 prob.axR
          let axLT : Term (DynSig nc0 nf0 ar0) := if mutate == "bad_axiom" then Term.var 99 else axLT
          let gLG ← rawToGround (ar := ar0) origConsts rfl origFuncs rfl (fun _ => rfl) prob.goalL
          let gRG ← rawToGround (ar := ar0) origConsts rfl origFuncs rfl (fun _ => rfl) prob.goalR
          let gRG := if mutate == "same_goal" then gLG else gRG
          let E₀ : List (Equation (DynSig nc0 nf0 ar0)) := [⟨axLT, axRT⟩]
          let D₀ : List (GroundTerm (DynSig nc0 nf0 ar0) × GroundTerm (DynSig nc0 nf0 ar0)) := [(gLG, gRG)]
          -- Convert extended equations
          let E ← rawEqs.mapM fun (l, r) => do
            let (lt, vm) ← rawToTerm (ar := ar) extConsts rfl extFuncs rfl (fun _ => rfl) [] l
            let (rt, _)  ← rawToTerm (ar := ar) extConsts rfl extFuncs rfl (fun _ => rfl) vm r
            .ok (⟨lt, rt⟩ : Equation (DynSig nc nf ar))
          let E := if mutate == "drop_eq" then E.drop 1 else E
          -- Parse order & verify admissibility via mkKBOSpec? / mkLPOSpec?
          let symName : SymId (DynSig nc nf ar) → String
            | .inl c => extConsts.get c
            | .inr f => (extFuncs.get f).1
          let precLookup (precList : List String) (s : SymId (DynSig nc nf ar)) : Except String ℕ :=
            let pl := if mutate == "rev_prec" then precList.reverse else precList
            match findIdx? pl (symName s) with
            | some idx => .ok (pl.length - 1 - idx.val)
            | none => .error s!"symbol '{symName s}' missing from precedence"
          let (orderKind, gtGroundBool, gtOpenBool, cMin, minConstName) ← match orderSExp with
            | .list [.atom "KBOSpec", w0S, swS, precS] => do
                let w0 ← sexpToNat w0S
                let swList ← sexpToWeightList swS
                let precList ← sexpToSymList precS
                let allS := dynAllSyms nc nf ar
                let swPairs ← allS.mapM fun s =>
                  match swList.find? (fun (p : String × ℕ) => p.1 == symName s) with
                  | some (_, w) => .ok (s, w)
                  | none => .error s!"symbol '{symName s}' missing from KBO weights"
                let precPairs ← allS.mapM fun s => do
                  let p ← precLookup precList s
                  .ok (s, p)
                let swFn (s : SymId (DynSig nc nf ar)) : ℕ :=
                  (swPairs.find? (fun (p : SymId (DynSig nc nf ar) × ℕ) => decide (p.1 = s))).map Prod.snd |>.getD 0
                let precFn (s : SymId (DynSig nc nf ar)) : ℕ :=
                  (precPairs.find? (fun (p : SymId (DynSig nc nf ar) × ℕ) => decide (p.1 = s))).map Prod.snd |>.getD 0
                let spec ← match mkKBOSpec? w0 swFn precFn with
                  | some sp => .ok sp
                  | none => .error "KBO admissibility check failed"
                let cMin ← match (List.finRange nc).find? (fun c => checkMinConstKBO spec c) with
                  | some c => .ok c
                  | none => .error "no verified minimum KBO constant"
                .ok ("KBO", kboGroundGtBool spec, kboGtBool spec, cMin, extConsts.get cMin)
            | .list [.atom "LPOSpec", precS] => do
                let precList ← sexpToSymList precS
                let allS := dynAllSyms nc nf ar
                let precPairs ← allS.mapM fun s => do
                  let p ← precLookup precList s
                  .ok (s, p)
                let precFn (s : SymId (DynSig nc nf ar)) : ℕ :=
                  (precPairs.find? (fun (p : SymId (DynSig nc nf ar) × ℕ) => decide (p.1 = s))).map Prod.snd |>.getD 0
                let spec ← match mkLPOSpec? precFn with
                  | some sp => .ok sp
                  | none => .error "LPO precedence injectivity check failed"
                let cMin ← match (List.finRange nc).find? (fun c => checkMinConstLPO spec c) with
                  | some c => .ok c
                  | none => .error "no verified minimum LPO constant"
                .ok ("LPO", lpoGroundGtBool spec, lpoGtBool spec, cMin, extConsts.get cMin)
            | _ => .error "unknown order specification"
          -- Run kernel-proved `verifyOrderedModelDirect`!
          let actEqs := activeSymEqs E gtOpenBool
          let actCPs := activeExtendedCriticalPairs natDisjointVarSplit E gtOpenBool
          let modelOk := verifyOrderedModelDirect inc natDisjointVarSplit E gtGroundBool gtOpenBool cMin E₀ D₀ fuel
          -- Decode and verify pumping ray via kernel-proved `checkPumpingRayMin`!
          let nLeaves := rayLeaves.length
          let leafTerms ← rayLeaves.mapM fun cname =>
            rawToGround (ar := ar) extConsts rfl extFuncs rfl (fun _ => rfl) (.const cname)
          let pf ← match findIdx? (extFuncs.map Prod.fst) raySym with
            | some fidx => .ok ((by simp [nf] : (extFuncs.map Prod.fst).length = nf) ▸ fidx)
            | none => .error s!"ray function '{raySym}' not in extSig"
          if hbar : rayBase.length = ar pf then
            if hsar : rayStep.length = ar pf then
              let baseArgs (i : Fin (ar pf)) : Except String (GroundTerm (DynSig nc nf ar)) :=
                let q := rayBase[i.val]'(by omega)
                match leafTerms[q]? with
                | some g => .ok g
                | none => .error s!"ray base state {q} out of range"
              let baseArgList ← (List.finRange (ar pf)).mapM baseArgs
              if hbal : baseArgList.length = ar pf then
                let rootTerm : GroundTerm (DynSig nc nf ar) :=
                  .app pf (fun i => baseArgList[i.val]'(by have := i.isLt; change i.val < ar pf at this; omega))
                let c0 : GroundTerm (DynSig nc nf ar) :=
                  if mutate == "bad_ray_leaf" then .app pf (fun _ => .const cMin)
                  else if nLeaves == 1 then leafTerms[0]?.getD (.const cMin)
                  else rootTerm
                let posIdx ← match (List.finRange (ar pf)).find? (fun (i : Fin (ar pf)) => rayStep[i.val]'(by omega) == nLeaves) with
                  | some p => .ok p
                  | none => .error "no recursive position in ray step"
                let sibArgList ← (List.finRange (ar pf)).mapM fun (i : Fin (ar pf)) =>
                  if i == posIdx then .ok c0
                  else
                    let q := rayStep[i.val]'(by omega)
                    match leafTerms[q]? with
                    | some g => .ok g
                    | none => .error s!"ray step state {q} out of range"
                if hsal : sibArgList.length = ar pf then
                  let sibs : Fin (ar pf) → GroundTerm (DynSig nc nf ar) :=
                    fun i => sibArgList[i.val]'(by omega)
                  let rayOk := checkPumpingRayMin E gtGroundBool gtOpenBool cMin c0 pf sibs posIdx
                  let origSyms := origConsts ++ origFuncs.map Prod.fst
                  let extSyms := extConsts ++ extFuncs.map Prod.fst
                  let origSigExt := extSyms.any (fun s => !origSyms.contains s)
                  let rayExt := (raySym :: rayLeaves).any (fun s => !origSyms.contains s)
                  -- Check Σ₀-definability of the ray if applicable!
                  let sigma0DefOk ← match sigma0RayDefFor pid with
                    | none => .ok none
                    | some rawG0 => do
                        let g0 ← rawToGround (ar := ar0) origConsts rfl origFuncs rfl (fun _ => rfl) rawG0
                        let pf0 ← match findIdx? (origFuncs.map Prod.fst) raySym with
                          | some fidx0 => .ok ((by simp [nf0] : (origFuncs.map Prod.fst).length = nf0) ▸ fidx0)
                          | none => .error s!"ray symbol '{raySym}' not in origSig"
                        if hpfEq : inc.mapFunc pf0 = pf then
                          let sibs' : Fin (ar (inc.mapFunc pf0)) → GroundTerm (DynSig nc nf ar) :=
                            hpfEq ▸ sibs
                          let pos' : Fin (ar (inc.mapFunc pf0)) := hpfEq ▸ posIdx
                          let okDef := checkSigma0RayDef inc E gtGroundBool cMin fuel c0 pf0 sibs' pos' g0 (fun _ => g0)
                          .ok (some okDef)
                        else .error "inc.mapFunc pf0 != pf"
                  .ok (VerifyRowResult.mk pid (modelOk && rayOk && (sigma0DefOk.getD true)) orderKind
                       E.length actEqs.length actCPs.length minConstName
                       rayOk origSigExt rayExt sigma0DefOk
                       (if !modelOk then "verifyOrderedModelDirect returned false"
                        else if !rayOk then "checkPumpingRayMin returned false"
                        else if sigma0DefOk == some false then "checkSigma0RayDef returned false"
                        else ""))
                else .error "internal sib length mismatch"
              else .error "internal base length mismatch"
            else .error "rayStep arity mismatch"
          else .error "rayBase arity mismatch"
        else .error "internal arity check failed"
      else .error "internal fMap length mismatch"
    else .error "internal cMap length mismatch"
  ) with
  | .ok r => r
  | .error msg => fail msg

/-! ## 4. CLI Driver Reading `manifest_817.json` + `models/*.json` Directly -/

private def getStr (j : Json) (k : String) : Except String String := do
  let v ← j.getObjVal? k
  v.getStr?

private def getNatList (j : Json) : Except String (List ℕ) := do
  let arr ← j.getArr?
  arr.toList.mapM Json.getNat?

private def getStrList (j : Json) : Except String (List String) := do
  let arr ← j.getArr?
  arr.toList.mapM Json.getStr?

private def resultToJson (r : VerifyRowResult) : Json :=
  Json.mkObj [
    ("id", Json.str r.id),
    ("ok", Json.bool r.ok),
    ("order_kind", Json.str r.orderKind),
    ("eq_count", Json.num r.eqCount),
    ("active_dir_count", Json.num r.activeDirCount),
    ("active_cp_count", Json.num r.activeCPCount),
    ("min_const", Json.str r.minConst),
    ("ray_ok", Json.bool r.rayOk),
    ("extended_sig", Json.bool r.origSigExt),
    ("extended_ray", Json.bool r.rayExt),
    ("sigma0_def_ok", match r.sigma0DefOk with | none => Json.null | some b => Json.bool b),
    ("error", Json.str r.errorMsg)
  ]

def runCorpus (baseDir : System.FilePath) (outPath : System.FilePath) (onlyIds : List String) : IO UInt32 := do
  let manifestStr ← IO.FS.readFile (baseDir / "inputs" / "manifest_817.json")
  let manifestJson ← IO.ofExcept (Json.parse manifestStr)
  let rowsArr ← IO.ofExcept ((manifestJson.getObjVal? "rows") >>= Json.getArr?)
  if rowsArr.size != 817 || onlyIds.eraseDups.length != onlyIds.length then
    throw <| IO.userError "expected the STAMP snapshot and distinct requested IDs"
  let mut seen : List String := []
  let mut targets : List (String × String × String) := []
  for rj in rowsArr do
    let needs ← IO.ofExcept ((rj.getObjVal? "needs_infin_color") >>= Json.getBool?)
    let pid ← IO.ofExcept (getStr rj "id")
    if seen.contains pid || (pid.splitOn "_").length != 2 ||
        !(pid.splitOn "_").all (fun n => n.toNat?.isSome) then
      throw <| IO.userError s!"invalid or duplicate STAMP ID: {pid}"
    seen := pid :: seen
    if needs then
      let cnf ← IO.ofExcept (getStr rj "cnf_raw")
      if onlyIds.isEmpty || onlyIds.contains pid then
        let digest ← IO.ofExcept (getStr rj "cnf_sha256")
        targets := targets ++ [(pid, cnf, digest)]
  let expected := if onlyIds.isEmpty then 304 else onlyIds.length
  if targets.length != expected then
    throw <| IO.userError s!"expected {expected} target rows, found {targets.length}"
  let mut results : List VerifyRowResult := []
  let mut passed : ℕ := 0
  let mut failed : ℕ := 0
  let mut totalCPs : ℕ := 0
  let mut unoriented : ℕ := 0
  for (pid, cnf, digest) in targets do
    let mStr ← IO.FS.readFile (baseDir / "models" / s!"{pid}.json")
    let mj ← IO.ofExcept (Json.parse mStr)
    if (← IO.ofExcept (getStr mj "cnf_sha256")) != digest then
      throw <| IO.userError s!"certificate and manifest disagree for {pid}"
    let certStr ← IO.ofExcept (getStr mj "certificate")
    let rayArr ← IO.ofExcept ((mj.getObjVal? "ray") >>= Json.getArr?)
    if rayArr.size != 4 then
      throw <| IO.userError s!"malformed ray for {pid}"
    let leaves ← IO.ofExcept (getStrList rayArr[0]!)
    let sym ← IO.ofExcept (rayArr[1]!.getStr?)
    let base ← IO.ofExcept (getNatList rayArr[2]!)
    let step ← IO.ofExcept (getNatList rayArr[3]!)
    let res := verifySingleRow pid cnf certStr leaves sym base step
    results := results ++ [res]
    totalCPs := totalCPs + res.activeCPCount
    if res.activeDirCount > res.eqCount then
      unoriented := unoriented + 1
    if res.ok then
      passed := passed + 1
    else
      failed := failed + 1
      IO.println s!"FAIL {pid}: {res.errorMsg}"
  -- Run mandatory mutation negative controls on 1086_1832 and 2700_2035!
  let mut mutResults : List (String × Bool) := []
  for (pid, mutName) in [
      ("1086_1832", "drop_const"),
      ("1086_1832", "bad_axiom"),
      ("1086_1832", "same_goal"),
      ("1086_1832", "rev_prec"),
      ("1086_1832", "drop_eq"),
      ("2700_2035", "bad_ray_leaf"),
      ("2700_2035", "same_goal"),
      ("2700_2035", "rev_prec")] do
    match targets.find? (fun p => p.1 == pid) with
    | none => pure ()
    | some (_, cnf, _) =>
        let mStr ← IO.FS.readFile (baseDir / "models" / s!"{pid}.json")
        let mj ← IO.ofExcept (Json.parse mStr)
        let certStr ← IO.ofExcept (getStr mj "certificate")
        let rayArr ← IO.ofExcept ((mj.getObjVal? "ray") >>= Json.getArr?)
        let leaves ← IO.ofExcept (getStrList rayArr[0]!)
        let sym ← IO.ofExcept (rayArr[1]!.getStr?)
        let base ← IO.ofExcept (getNatList rayArr[2]!)
        let step ← IO.ofExcept (getNatList rayArr[3]!)
        let mres := verifySingleRow pid cnf certStr leaves sym base step mutName
        let refused := !mres.ok
        mutResults := mutResults ++ [(s!"{pid}:{mutName}", refused)]
        if !refused then
          IO.println s!"MUTATION ESCAPED: {pid}:{mutName}"
  let mutAllRefused := mutResults.all Prod.snd && (!onlyIds.isEmpty || mutResults.length == 8)
  let summaryJson := Json.mkObj [
    ("total_checked", Json.num results.length),
    ("passed", Json.num passed),
    ("failed", Json.num failed),
    ("unoriented_count", Json.num unoriented),
    ("total_active_cps", Json.num totalCPs),
    ("mutations_refused", Json.bool mutAllRefused),
    ("mutation_results", Json.arr (mutResults.map fun (k, v) =>
      Json.mkObj [("mutation", Json.str k), ("refused", Json.bool v)]).toArray),
    ("rows", Json.arr (results.map resultToJson).toArray)
  ]
  IO.FS.writeFile outPath (summaryJson.pretty 2)
  IO.println s!"STAMP304 Lean Verified Decoder: {passed}/{results.length} passed, {failed} failed, {unoriented} unoriented, {totalCPs} total active CPs, mutations_all_refused={mutAllRefused}"
  return if failed == 0 && mutAllRefused then 0 else 1

end Mettapedia.Tools.Formats.SaturatedModels.OrderedCertDecoder

def main (args : List String) : IO UInt32 :=
  match args with
  | baseDir :: outPath :: onlyIds =>
      Mettapedia.Tools.Formats.SaturatedModels.OrderedCertDecoder.runCorpus baseDir outPath onlyIds
  | _ => do
      IO.println "Usage: OrderedCertDecoder <baseline-unpack-dir> <out-json> [id ...]"
      return 2
