module

public import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
public import Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
public import Std.Data.HashMap.Basic

/-!
# Shared Facts as Local MM0 Theorems (`ProjSharedFacts`)

Analyzes `ProjDeriv` trees across all declarations of an export to identify repeated
canonical typing/equality judgments up to:
- bound-variable names (de Bruijn representation),
- free-variable names (compacted to minimal dependent context `Γ_min`), and
- surrounding scope (abstracted over `(G : scope ...)` with `lookup` / `alpha` hypotheses).

Selects local MM0 theorems (`CMD_STMT_LOCAL_THM = 0x0E`) by a measured cost model
comparing repeated inline proof costs against local theorem statement + citation + lookup
overhead, and constructs each local theorem's `Kernel.TheoremDecl` respecting MM0's
disjoint-variable invariants:
- **Invariant A (`G` dependency mask):** `(G : scope ...)` depends on world-fact binders
  `1 .. H_L` and minimal context variables `H_L + 1 .. H_L + k`, and omits conclusion/canonical-type
  binders `y_0 .. y_{m-1}` so call sites instantiate `y` freshly with zero renaming.
  Binderful context types use a regular type argument `A_r` plus an `alpha A_r T_r_canon`
  hypothesis so arbitrary call-site binder names match without DV collisions.
- **Invariant B (shared world-fact slots):** All world-fact hypotheses of a local theorem
  share canonical `projExprApart` bound-variable slots `1 .. H_L` strictly below context
  variables, matching public theorems identically with zero world-fact renaming.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

/-! ## `Spec.Expr` hashing, free-bvar bitmasks, size, and context remapping -/

def hashVLevel : VLevel → UInt64
  | .zero => 11
  | .param i => mixHash 13 (hash i)
  | .succ a => mixHash 17 (hashVLevel a)
  | .max a b => mixHash 19 (mixHash (hashVLevel a) (hashVLevel b))
  | .imax a b => mixHash 23 (mixHash (hashVLevel a) (hashVLevel b))

def hashVLevelList : List VLevel → UInt64
  | [] => 29
  | l :: ls => mixHash (hashVLevel l) (hashVLevelList ls)

def hashSpecExprFuel : Nat → UInt64 → Spec.Expr → UInt64
  | 0, acc, _ => mixHash acc 31
  | _, acc, .bvar i => mixHash acc (mixHash 1 (hash i))
  | _, acc, .sort l => mixHash acc (mixHash 2 (hashVLevel l))
  | _, acc, .const nm ls => mixHash acc (mixHash 3 (mixHash (hash nm) (hashVLevelList ls)))
  | _, acc, .lit (.natVal n) => mixHash acc (mixHash 4 (hash n))
  | _, acc, .lit (.strVal s) => mixHash acc (mixHash 5 (hash s))
  | d + 1, acc, .app f a =>
      let ha := hashSpecExprFuel (d / 2) 37 a
      hashSpecExprFuel d (mixHash acc (mixHash 6 ha)) f
  | d + 1, acc, .lam A b =>
      let hA := hashSpecExprFuel (d / 2) 41 A
      hashSpecExprFuel d (mixHash acc (mixHash 7 hA)) b
  | d + 1, acc, .forallE A b =>
      let hA := hashSpecExprFuel (d / 2) 43 A
      hashSpecExprFuel d (mixHash acc (mixHash 8 hA)) b
  | d + 1, acc, .letE A v b =>
      let hA := hashSpecExprFuel (d / 2) 47 A
      let hv := hashSpecExprFuel (d / 2) 53 v
      hashSpecExprFuel d (mixHash acc (mixHash 9 (mixHash hA hv))) b
  | d + 1, acc, .proj tn i s =>
      hashSpecExprFuel d (mixHash acc (mixHash 10 (mixHash (hash tn) (hash i)))) s

def hashSpecExpr (e : Spec.Expr) : UInt64 := hashSpecExprFuel 16 59 e

def hashSpecExprList : List Spec.Expr → UInt64
  | [] => 61
  | e :: rest => mixHash (hashSpecExpr e) (hashSpecExprList rest)

def eqSpecExprList : List Spec.Expr → List Spec.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.eqB b && eqSpecExprList as bs
  | _, _ => false

/-- Bitmask of loose `bvar`s occurring in `e` at depth `depth` (bit `i` set iff `bvar (depth + i)`
occurs in `e`). Uses arbitrary-precision `Nat` bit operations. -/
def freeBVarsMaskAux (depth : Nat) : Spec.Expr → Nat
  | .bvar i => if i ≥ depth then 1 <<< (i - depth) else 0
  | .sort _ | .const _ _ | .lit _ => 0
  | .app f a => freeBVarsMaskAux depth f ||| freeBVarsMaskAux depth a
  | .lam A b | .forallE A b => freeBVarsMaskAux depth A ||| freeBVarsMaskAux (depth + 1) b
  | .letE A v b =>
      freeBVarsMaskAux depth A ||| freeBVarsMaskAux depth v ||| freeBVarsMaskAux (depth + 1) b
  | .proj _ _ s => freeBVarsMaskAux depth s

def freeBVarsMask (e : Spec.Expr) : Nat := freeBVarsMaskAux 0 e

/-- Bounded AST node count of a `Spec.Expr` for cost estimation (capped to stay O(1) on huge DAGs). -/
def exprCostSizeAux : Nat → Spec.Expr → Nat
  | 0, _ => 1
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => 1
  | d + 1, .app f a => 1 + exprCostSizeAux d f + exprCostSizeAux d a
  | d + 1, .lam A b | d + 1, .forallE A b => 2 + exprCostSizeAux d A + exprCostSizeAux d b
  | d + 1, .letE A v b => 3 + exprCostSizeAux d A + exprCostSizeAux d v + exprCostSizeAux d b
  | d + 1, .proj _ _ s => 2 + exprCostSizeAux d s

def exprCostSize (e : Spec.Expr) : Nat := exprCostSizeAux 12 e

/-- Preterm size capped for fast cost estimation. -/
def pretermCostSizeAux : Nat → Preterm → Nat
  | 0, _ => 1
  | _, .var _ | _, .term _ => 1
  | d + 1, .app f a => 1 + pretermCostSizeAux d f + pretermCostSizeAux d a

def pretermCostSize (t : Preterm) : Nat := pretermCostSizeAux 20 t

def hashPretermAux : Preterm → Nat → UInt64 → Nat × UInt64
  | _, 0, acc => (0, mixHash acc 7)
  | .var i, n + 1, acc => (n, mixHash acc (mixHash 1 (hash i)))
  | .term t, n + 1, acc => (n, mixHash acc (mixHash 2 (hash t)))
  | .app fn arg, n + 1, acc =>
      let argBudget := (n + 1) / 2
      let fnBudget := n - argBudget
      let (remA, hArg) := hashPretermAux arg argBudget 13
      hashPretermAux fn (fnBudget + remA) (mixHash acc (mixHash 3 hArg))

def hashPreterm (e : Preterm) : UInt64 := (hashPretermAux e 1024 17).2

local instance : Hashable Preterm := ⟨hashPreterm⟩

def maxVarPreterm : Preterm → Nat
  | .var i => i
  | .term _ => 0
  | .app f a => max (maxVarPreterm f) (maxVarPreterm a)

/-- Close `mask` transitively under dependencies in context `Γ` (head = `bvar 0` innermost).
Since `Γ[i]` lives in `Γ.drop (i + 1)`, every free `bvar j` of `Γ[i]` refers to `i + 1 + j > i`,
so a single pass from `i = 0` to `Γ.length - 1` computes the exact transitive closure. -/
def closeMaskInContext (Γ : List Spec.Expr) (mask : Nat) : Nat :=
  let rec go (i : Nat) (m : Nat) : List Spec.Expr → Nat
    | [] => m
    | A :: rest =>
        let m' :=
          if m.testBit i then
            m ||| ((freeBVarsMask A) <<< (i + 1))
          else m
        go (i + 1) m' rest
  go 0 mask Γ

/-- Extract ascending kept indices `[i_0 < i_1 < ... < i_{k-1}]` from `mask` within `0 .. len - 1`. -/
def keptIndicesFromMask (len : Nat) (mask : Nat) : Array Nat :=
  let rec go (i : Nat) (acc : Array Nat) : Array Nat :=
    if i < len then
      let acc' := if mask.testBit i then acc.push i else acc
      go (i + 1) acc'
    else acc
  termination_by len - i
  go 0 #[]

/-- Build `oldToNew : Array Nat` (size `len`, mapping `kept[r] ↦ r`). -/
def buildOldToNew (len : Nat) (kept : Array Nat) : Array Nat :=
  Id.run do
    let mut arr := Array.replicate len 0
    for r in [:kept.size] do
      let oldIdx := kept[r]!
      if oldIdx < len then
        arr := arr.set! oldIdx r
    return arr

/-- Remap loose `bvar`s at depth `depth` using `f : oldFreeIdx → newFreeIdx`. -/
def remapExprAux (f : Nat → Nat) (depth : Nat) : Spec.Expr → Spec.Expr
  | .bvar i => if i < depth then .bvar i else .bvar (depth + f (i - depth))
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .lit l => .lit l
  | .app fn a => .app (remapExprAux f depth fn) (remapExprAux f depth a)
  | .lam A b => .lam (remapExprAux f depth A) (remapExprAux f (depth + 1) b)
  | .forallE A b => .forallE (remapExprAux f depth A) (remapExprAux f (depth + 1) b)
  | .letE A v b =>
      .letE (remapExprAux f depth A) (remapExprAux f depth v) (remapExprAux f (depth + 1) b)
  | .proj tn i s => .proj tn i (remapExprAux f depth s)

def remapExpr (oldToNew : Array Nat) (depth : Nat) (e : Spec.Expr) : Spec.Expr :=
  remapExprAux (fun oldIdx => oldToNew.getD oldIdx 0) depth e

/-- Compact `Γ` to `Γ_min` keeping only indices in `kept` (sorted ascending, innermost-first). -/
def compactContext (Γ : List Spec.Expr) (kept : Array Nat) (oldToNew : Array Nat) :
    List Spec.Expr :=
  let arr := Γ.toArray
  Id.run do
    let mut out : Array Spec.Expr := Array.mkEmpty kept.size
    for r in [:kept.size] do
      let oldIdx := kept[r]!
      let origTy := arr.getD oldIdx (.sort .zero)
      -- Free `bvar j` in `origTy` corresponds to `oldIdx + 1 + j` in `Γ`, which maps to
      -- `r' = oldToNew[oldIdx + 1 + j] > r`, so its relative index in `Γ_min.drop (r + 1)` is `r' - r - 1`.
      let newTy := remapExprAux (fun j => (oldToNew.getD (oldIdx + 1 + j) (r + 1)) - (r + 1)) 0 origTy
      out := out.push newTy
    return out.toList

/-- Key for memoizing `remapDerivMemo` so shared `ProjReconstruct` DAGs remap in linear time. -/
structure RemapMemoKey where
  depth : Nat
  hashVal : UInt64
  lhs : Spec.Expr
  rhs : Spec.Expr
  ty : Spec.Expr

instance : BEq RemapMemoKey where
  beq a b :=
    a.depth == b.depth && a.hashVal == b.hashVal &&
    a.lhs.eqB b.lhs && a.rhs.eqB b.rhs && a.ty.eqB b.ty

instance : Hashable RemapMemoKey where
  hash k := mixHash (hash k.depth) k.hashVal

/-- Exact `(lhs, rhs, ty)` conclusion proved by a `ProjDeriv` node. -/
def derivConclusion : ProjDeriv → Spec.Expr × Spec.Expr × Spec.Expr
  | .bvar i ty => (.bvar i, .bvar i, ty)
  | .symm a b T _ => (b, a, T)
  | .trans a _ c T _ _ => (a, c, T)
  | .sortDF l1 l2 => (.sort l1, .sort l2, .sort (.succ l1))
  | .constDF c _ ty ls1 ls2 => (.const c ls1, .const c ls2, Spec.Expr.instL ls1 ty)
  | .appDF f g a b _ B _ _ => (.app f a, .app g b, Spec.Expr.inst B a)
  | .lamDF A A' b1 b2 B _ _ _ => (.lam A b1, .lam A' b2, .forallE A B)
  | .forallEDF A A' b1 b2 u v _ _ => (.forallE A b1, .forallE A' b2, .sort (.imax u v))
  | .defeqDF _ B a b _ _ _ => (a, b, B)
  | .beta A b a B _ _ => (.app (.lam A b) a, Spec.Expr.inst b a, Spec.Expr.inst B a)
  | .eta A B f _ => (.lam A (.app (Spec.Expr.liftN 1 f 0) (.bvar 0)), f, .forallE A B)
  | .proofIrrel p h1 h2 _ _ _ => (h1, h2, p)
  | .equation _ lhs rhs ty ls =>
      (Spec.Expr.instL ls lhs, Spec.Expr.instL ls rhs, Spec.Expr.instL ls ty)
  | .projEq r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ =>
      (.proj r.tn i s1, .proj r.tn i s2, fieldTy)
  | .projEqProp r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ =>
      (.proj r.tn i s1, .proj r.tn i s2, fieldTy)
  | .projBeta r i ls params fields val fieldTy _ _ _ _ =>
      (.proj r.tn i (Spec.Expr.appN (.const r.ctor ls) (params ++ fields)), val, fieldTy)
  | .structEta r ls params e _ _ =>
      let projFields := (List.range r.nF).map fun idx => Spec.Expr.proj r.tn idx e
      (e, Spec.Expr.appN (.const r.ctor ls) (params ++ projFields),
        Spec.Expr.appN (.const r.tn ls) params)
  | .natLitRefl n => (.lit (.natVal n), .lit (.natVal n), .const Spec.natName [])
  | .natLitZero => (.lit (.natVal 0), .const Spec.natZeroName [], .const Spec.natName [])
  | .natLitSucc k =>
      (.lit (.natVal (k + 1)), .app (.const Spec.natSuccName []) (.lit (.natVal k)),
        .const Spec.natName [])
  | .natAddEq addN a b =>
      (.app (.app (.const addN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a + b)), .const Spec.natName [])
  | .natPred0 predN =>
      (.app (.const predN []) (.lit (.natVal 0)), .lit (.natVal 0), .const Spec.natName [])
  | .natPredSucc predN k =>
      (.app (.const predN []) (.lit (.natVal (k + 1))), .lit (.natVal k), .const Spec.natName [])
  | .natSubEq subN a b =>
      (.app (.app (.const subN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a - b)), .const Spec.natName [])
  | .natMulEq mulN a b =>
      (.app (.app (.const mulN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a * b)), .const Spec.natName [])
  | .natPowEq powN a b =>
      (.app (.app (.const powN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a ^ b)), .const Spec.natName [])
  | .natShlEq shlN a b =>
      (.app (.app (.const shlN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a <<< b)), .const Spec.natName [])
  | .natBeqEq beqN boolN trueN falseN a b =>
      (.app (.app (.const beqN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .const (if a == b then trueN else falseN) [], .const boolN [])
  | .natBleEq bleN boolN trueN falseN a b =>
      (.app (.app (.const bleN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .const (if a ≤ b then trueN else falseN) [], .const boolN [])
  | .strLitRefl s => (.lit (.strVal s), .lit (.strVal s), .const Spec.stringName [])
  | .strLitExpand s => (.lit (.strVal s), Spec.strLitToConstructor s, .const Spec.stringName [])
  | .strLitExpandDirect _ _ s _ =>
      (.lit (.strVal s), Spec.strLitToConstructor s, .const Spec.stringName [])
  | .natDivEq divN a b =>
      (.app (.app (.const divN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a / b)), .const Spec.natName [])
  | .natModEq modN a b =>
      (.app (.app (.const modN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (a % b)), .const Spec.natName [])
  | .natGcdEq gcdN a b =>
      (.app (.app (.const gcdN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (Nat.gcd a b)), .const Spec.natName [])
  | .natLog2Eq log2N a =>
      (.app (.const log2N []) (.lit (.natVal a)),
        .lit (.natVal (Nat.log2 a)), .const Spec.natName [])
  | .natLandEq opN a b =>
      (.app (.app (.const opN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (Nat.land a b)), .const Spec.natName [])
  | .natLorEq opN a b =>
      (.app (.app (.const opN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (Nat.lor a b)), .const Spec.natName [])
  | .natXorEq opN a b =>
      (.app (.app (.const opN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (Nat.xor a b)), .const Spec.natName [])
  | .natShrEq shrN a b =>
      (.app (.app (.const shrN []) (.lit (.natVal a))) (.lit (.natVal b)),
        .lit (.natVal (Nat.shiftRight a b)), .const Spec.natName [])

def mkRemapMemoKey (depth : Nat) (d : ProjDeriv) : RemapMemoKey :=
  let (a, b, T) := derivConclusion d
  let h := mixHash (hashSpecExpr a) (mixHash (hashSpecExpr b) (hashSpecExpr T))
  { depth := depth, hashVal := h, lhs := a, rhs := b, ty := T }

mutual

/-- Memoized linear-time remapping of all free `bvar` indices inside a shared `ProjDeriv` DAG. -/
def remapDerivMemo (oldToNew : Array Nat) (depth : Nat) (d : ProjDeriv) :
    StateM (Std.HashMap RemapMemoKey ProjDeriv) ProjDeriv := do
  let rkey := mkRemapMemoKey depth d
  let st0 ← get
  if let some hit := st0[rkey]? then
    return hit
  let res ← match d with
    | .bvar i ty =>
        let i' := if i < depth then i else depth + oldToNew.getD (i - depth) 0
        pure (.bvar i' (remapExpr oldToNew depth ty))
    | .symm a b T d1 =>
        pure (.symm (remapExpr oldToNew depth a) (remapExpr oldToNew depth b)
          (remapExpr oldToNew depth T) (← remapDerivMemo oldToNew depth d1))
    | .trans a b c T d1 d2 =>
        pure (.trans (remapExpr oldToNew depth a) (remapExpr oldToNew depth b)
          (remapExpr oldToNew depth c) (remapExpr oldToNew depth T)
          (← remapDerivMemo oldToNew depth d1) (← remapDerivMemo oldToNew depth d2))
    | .sortDF l1 l2 => pure (.sortDF l1 l2)
    | .constDF c k ty ls1 ls2 => pure (.constDF c k ty ls1 ls2)
    | .appDF f g a b A B df da =>
        pure (.appDF (remapExpr oldToNew depth f) (remapExpr oldToNew depth g)
          (remapExpr oldToNew depth a) (remapExpr oldToNew depth b)
          (remapExpr oldToNew depth A) (remapExpr oldToNew (depth + 1) B)
          (← remapDerivMemo oldToNew depth df) (← remapDerivMemo oldToNew depth da))
    | .lamDF A A' b1 b2 B u dA db =>
        pure (.lamDF (remapExpr oldToNew depth A) (remapExpr oldToNew depth A')
          (remapExpr oldToNew (depth + 1) b1) (remapExpr oldToNew (depth + 1) b2)
          (remapExpr oldToNew (depth + 1) B) u
          (← remapDerivMemo oldToNew depth dA) (← remapDerivMemo oldToNew (depth + 1) db))
    | .forallEDF A A' b1 b2 u v dA db =>
        pure (.forallEDF (remapExpr oldToNew depth A) (remapExpr oldToNew depth A')
          (remapExpr oldToNew (depth + 1) b1) (remapExpr oldToNew (depth + 1) b2) u v
          (← remapDerivMemo oldToNew depth dA) (← remapDerivMemo oldToNew (depth + 1) db))
    | .defeqDF A B a b u dAB dab =>
        pure (.defeqDF (remapExpr oldToNew depth A) (remapExpr oldToNew depth B)
          (remapExpr oldToNew depth a) (remapExpr oldToNew depth b) u
          (← remapDerivMemo oldToNew depth dAB) (← remapDerivMemo oldToNew depth dab))
    | .beta A b a B db da =>
        pure (.beta (remapExpr oldToNew depth A) (remapExpr oldToNew (depth + 1) b)
          (remapExpr oldToNew depth a) (remapExpr oldToNew (depth + 1) B)
          (← remapDerivMemo oldToNew (depth + 1) db) (← remapDerivMemo oldToNew depth da))
    | .eta A B f df =>
        pure (.eta (remapExpr oldToNew depth A) (remapExpr oldToNew (depth + 1) B)
          (remapExpr oldToNew depth f) (← remapDerivMemo oldToNew depth df))
    | .proofIrrel p h1 h2 dp dh1 dh2 =>
        pure (.proofIrrel (remapExpr oldToNew depth p) (remapExpr oldToNew depth h1)
          (remapExpr oldToNew depth h2)
          (← remapDerivMemo oldToNew depth dp) (← remapDerivMemo oldToNew depth dh1)
          (← remapDerivMemo oldToNew depth dh2))
    | .equation k lhs rhs ty ls => pure (.equation k lhs rhs ty ls)
    | .projEq r i ls params indices s1 s2 fdL fieldTy finalBody dStructTy dS dFieldTy nz =>
        pure (.projEq r i ls
          (params.map (remapExpr oldToNew depth)) (indices.map (remapExpr oldToNew depth))
          (remapExpr oldToNew depth s1) (remapExpr oldToNew depth s2)
          fdL (remapExpr oldToNew depth fieldTy) (remapExpr oldToNew (depth + 1) finalBody)
          (← remapDerivMemo oldToNew depth dStructTy) (← remapDerivMemo oldToNew depth dS)
          (← remapDerivMemo oldToNew depth dFieldTy) nz)
    | .projEqProp r i ls params indices s1 s2 fdL fieldTy finalBody dStructTy dS props dFieldTy =>
        pure (.projEqProp r i ls
          (params.map (remapExpr oldToNew depth)) (indices.map (remapExpr oldToNew depth))
          (remapExpr oldToNew depth s1) (remapExpr oldToNew depth s2)
          fdL (remapExpr oldToNew depth fieldTy) (remapExpr oldToNew (depth + 1) finalBody)
          (← remapDerivMemo oldToNew depth dStructTy) (← remapDerivMemo oldToNew depth dS)
          (← remapOptDerivListMemo oldToNew depth props)
          (← remapDerivMemo oldToNew depth dFieldTy))
    | .projBeta r i ls params fields val fieldTy dParams dFields dProj dVal =>
        pure (.projBeta r i ls
          (params.map (remapExpr oldToNew depth)) (fields.map (remapExpr oldToNew depth))
          (remapExpr oldToNew depth val) (remapExpr oldToNew depth fieldTy)
          (← remapDerivListMemo oldToNew depth dParams)
          (← remapDerivListMemo oldToNew depth dFields)
          (← remapDerivMemo oldToNew depth dProj) (← remapDerivMemo oldToNew depth dVal))
    | .structEta r ls params e dE dCtorApp =>
        pure (.structEta r ls (params.map (remapExpr oldToNew depth)) (remapExpr oldToNew depth e)
          (← remapDerivMemo oldToNew depth dE) (← remapDerivMemo oldToNew depth dCtorApp))
    | .natLitRefl n => pure (.natLitRefl n)
    | .natLitZero => pure .natLitZero
    | .natLitSucc k => pure (.natLitSucc k)
    | .natAddEq c a b => pure (.natAddEq c a b)
    | .natPred0 c => pure (.natPred0 c)
    | .natPredSucc c k => pure (.natPredSucc c k)
    | .natSubEq c a b => pure (.natSubEq c a b)
    | .natMulEq c a b => pure (.natMulEq c a b)
    | .natPowEq c a b => pure (.natPowEq c a b)
    | .natShlEq c a b => pure (.natShlEq c a b)
    | .natBeqEq c bl tr fl a b => pure (.natBeqEq c bl tr fl a b)
    | .natBleEq c bl tr fl a b => pure (.natBleEq c bl tr fl a b)
    | .strLitRefl s => pure (.strLitRefl s)
    | .strLitExpand s => pure (.strLitExpand s)
    | .strLitExpandDirect strU strTy s dExp =>
        pure (.strLitExpandDirect strU strTy s (← remapDerivMemo oldToNew depth dExp))
    | .natDivEq c a b => pure (.natDivEq c a b)
    | .natModEq c a b => pure (.natModEq c a b)
    | .natGcdEq c a b => pure (.natGcdEq c a b)
    | .natLog2Eq c a => pure (.natLog2Eq c a)
    | .natLandEq c a b => pure (.natLandEq c a b)
    | .natLorEq c a b => pure (.natLorEq c a b)
    | .natXorEq c a b => pure (.natXorEq c a b)
    | .natShrEq c a b => pure (.natShrEq c a b)
  modify fun m => m.insert rkey res
  return res
termination_by sizeOf d

def remapDerivListMemo (oldToNew : Array Nat) (depth : Nat) (ds : List ProjDeriv) :
    StateM (Std.HashMap RemapMemoKey ProjDeriv) (List ProjDeriv) :=
  match ds with
  | [] => return []
  | d :: rest => do
      let d' ← remapDerivMemo oldToNew depth d
      let rest' ← remapDerivListMemo oldToNew depth rest
      return d' :: rest'
termination_by sizeOf ds

def remapOptDerivListMemo (oldToNew : Array Nat) (depth : Nat) (ods : List (Option ProjDeriv)) :
    StateM (Std.HashMap RemapMemoKey ProjDeriv) (List (Option ProjDeriv)) :=
  match ods with
  | [] => return []
  | od :: rest => do
      let od' ← match od with
        | none => pure none
        | some d0 => pure (some (← remapDerivMemo oldToNew depth d0))
      let rest' ← remapOptDerivListMemo oldToNew depth rest
      return od' :: rest'
termination_by sizeOf ods

end

def remapDeriv (oldToNew : Array Nat) (depth : Nat) (d : ProjDeriv) : ProjDeriv :=
  ((remapDerivMemo oldToNew depth d).run ∅).1

/-- Whether a `ProjDeriv` constructor is a tiny leaf that is never worth hoisting as a lemma. -/
def isTinyLeaf : ProjDeriv → Bool
  | .bvar _ _ | .sortDF _ _ | .natLitRefl _ | .natLitZero | .natLitSucc _ => true
  | _ => false

/-- Pre-hashed canonical fact key `(U, Γ_min, a_min, b_min, T_min)` identifying a Lean judgment
up to bound names, free variable names, and unused outer context. -/
structure CanonFactKey where
  hashVal : UInt64
  U : Nat
  ctx : List Spec.Expr
  lhs : Spec.Expr
  rhs : Spec.Expr
  ty : Spec.Expr

def mkCanonFactKey (U : Nat) (ctx : List Spec.Expr) (lhs rhs ty : Spec.Expr) : CanonFactKey :=
  let h := mixHash (hash U)
    (mixHash (hashSpecExprList ctx)
      (mixHash (hashSpecExpr lhs) (mixHash (hashSpecExpr rhs) (hashSpecExpr ty))))
  { hashVal := h, U := U, ctx := ctx, lhs := lhs, rhs := rhs, ty := ty }

instance : BEq CanonFactKey where
  beq a b :=
    a.hashVal == b.hashVal && a.U == b.U && a.ctx.length == b.ctx.length &&
    a.lhs.eqB b.lhs && a.rhs.eqB b.rhs && a.ty.eqB b.ty &&
    eqSpecExprList a.ctx b.ctx

instance : Hashable CanonFactKey where
  hash k := k.hashVal

/-- Scope-entry descriptor used inside `ProjDAGEmitter` when proving a local lemma `L`
whose base scope is the abstract variable `(G : scope ...)`. -/
structure BaseScopeEntry where
  varIdx : Nat
  lookupTy : Preterm
  canonTy : Preterm
  alphaHyp? : Option Preterm

/-- Metadata of an emitted local MM0 theorem (`CMD_STMT_LOCAL_THM = 0x0E`) used by
`ProjDAGEmitter` to cite it in a single DAG node. -/
structure EmittedLemma where
  ruleIdx : Nat
  U : Nat
  worldFacts : List Preterm
  worldBound : Nat
  k : Nat
  hasBinders : Array Bool
  canonArgTys : Array Preterm
  gIdx : Nat
  yStart : Nat
  m : Nat
  tL : Preterm
  tR : Preterm
  tT : Preterm

/-- Prepared specification for compiling and emitting one local MM0 theorem `L`. -/
structure LocalLemmaSpec where
  factId : Nat
  key : CanonFactKey
  decl : Kernel.TheoremDecl
  base : Nat
  boundArgCount : Nat
  depFloor : Nat
  worldBound : Nat
  baseScope : Array BaseScopeEntry
  gIdx : Nat
  tL : Preterm
  tR : Preterm
  tT : Preterm
  deriv : ProjDeriv
  origCtx : List Spec.Expr
  worldFacts : List Preterm
  hasBinders : Array Bool
  canonArgTys : Array Preterm
  yStart : Nat
  m : Nat
  estStmtCost : Nat
  estCiteCost : Nat
  estProofCost : Nat
  estUses : Nat

/-- Construct `LocalLemmaSpec` for canonical fact `key` with original unremapped derivation
`origDeriv`, original context `origCtx`, and kept variable indices `kept`, placing each kept
variable's `BaseScopeEntry` directly at its original de Bruijn slot so zero `ProjDeriv`
copying/remapping is needed. -/
def buildLocalLemmaSpec? (factId : Nat) (key : CanonFactKey) (origDeriv : ProjDeriv)
    (origCtx : List Spec.Expr) (kept : Array Nat)
    (worldFacts : List Preterm) (estProofCost estUses : Nat)
    (natMode : LitMode := .unary natLitUnaryBound) : Option LocalLemmaSpec := do
  if worldFacts.length > maxDirectWorldHyps then none
  let H_L := worldFacts.foldl (fun acc w => max acc (maxVarPreterm w)) 0
  let k := key.ctx.length
  let gIdx := H_L + k + 1
  let ctxArr := key.ctx.toArray
  let mut hasBinders : Array Bool := Array.mkEmpty k
  let mut aIdxs : Array Nat := Array.mkEmpty k
  let mut nBindTypes := 0
  for r in [:k] do
    let hb := specBinderCount (ctxArr[r]!) > 0
    hasBinders := hasBinders.push hb
    if hb then
      aIdxs := aIdxs.push (gIdx + 1 + nBindTypes)
      nBindTypes := nBindTypes + 1
    else
      aIdxs := aIdxs.push 0
  let yStart := gIdx + 1 + nBindTypes
  let m := max (projScopeBinderCount key.ctx)
    (max (specBinderCount key.lhs) (max (specBinderCount key.rhs) (specBinderCount key.ty)))
  let boundArgCount := H_L + k + m
  -- Leave generous headroom for internal dummies (including `projEq` / `dite` binders)
  -- when proving the local lemma itself under MMB's 55-bound-variable cap;
  -- slots `1 .. H_L` are also reused for internal `expr` binders inside `ProjDAGEmitter`.
  if boundArgCount > 32 then none
  let mut canonArgTys : Array Preterm := Array.mkEmpty k
  for r in [:k] do
    let origTy := ctxArr[r]!
    let (tTy, _) ← projApartTermWith natMode (projScopeVarSubst H_L (k - r - 1)) yStart origTy
    canonArgTys := canonArgTys.push tTy
  let (tL, _) ← projApartTermWith natMode (projScopeVarSubst H_L k) yStart key.lhs
  let (tR, _) ← projApartTermWith natMode (projScopeVarSubst H_L k) yStart key.rhs
  let (tT, _) ← projApartTermWith natMode (projScopeVarSubst H_L k) yStart key.ty
  -- Build argument binders:
  -- 0: (E : world)
  -- 1 .. H_L: {v_1 .. v_{H_L} : expr}
  -- H_L + 1 .. H_L + k: {x_{k-1} .. x_0 : expr}
  -- gIdx = H_L + k + 1: (G : scope v_1 .. v_{H_L} x_{k-1} .. x_0)
  -- gIdx + 1 .. gIdx + nBindTypes: (A_r : expr v_1 .. v_{H_L} x_{k-1} .. x_0)
  -- yStart .. yStart + m - 1: {y_0 .. y_{m-1} : expr}
  let depSet : Finset Nat :=
    (List.range (H_L + k)).foldl (fun s j => insert (j + 1) s) ∅
  let mut args : Array Binder := Array.mkEmpty (yStart + m)
  args := args.push (.regular worldSortIdx ∅)
  for _ in [:H_L + k] do
    args := args.push (.bound exprSortIdx)
  args := args.push (.regular scopeSortIdx depSet)
  for _ in [:nBindTypes] do
    args := args.push (.regular exprSortIdx depSet)
  for _ in [:m] do
    args := args.push (.bound exprSortIdx)
  -- Build hypotheses & sparse `baseScope` indexed by original `origCtx` bvar positions (`kept[r]`):
  let dummyEntry : BaseScopeEntry :=
    { varIdx := 0, lookupTy := .term 0, canonTy := .term 0, alphaHyp? := none }
  let mut hyps : Array Preterm := worldFacts.toArray
  let mut baseScope : Array BaseScopeEntry := Array.replicate origCtx.length dummyEntry
  for r in [:k] do
    let xVar := H_L + k - r
    let tCanon := canonArgTys.getD r (.term 0)
    let origIdx := kept.getD r r
    if hasBinders[r]! then
      let aVar := aIdxs[r]!
      let hLk := op .lookup [.var gIdx, .var xVar, .var aVar]
      let hAlpha := alphaOp (.var aVar) tCanon
      hyps := hyps.push hLk
      hyps := hyps.push hAlpha
      baseScope := baseScope.set! origIdx
        { varIdx := xVar, lookupTy := .var aVar, canonTy := tCanon, alphaHyp? := some hAlpha }
    else
      let hLk := op .lookup [.var gIdx, .var xVar, tCanon]
      hyps := hyps.push hLk
      baseScope := baseScope.set! origIdx
        { varIdx := xVar, lookupTy := tCanon, canonTy := tCanon, alphaHyp? := none }
  if hyps.size > 250 then none
  let concl := op .eq [world, num key.U, .var gIdx, tL, tR, tT]
  let decl : Kernel.TheoremDecl := ⟨args.toList, hyps.toList, concl⟩
  let conclSz := pretermCostSize tL + pretermCostSize tR + pretermCostSize tT
  let hypSz := hyps.foldl (fun acc h => acc + pretermCostSize h) 0
  let estStmtCost := 16 + 2 * args.size + (3 * (conclSz + hypSz)) / 2
  let estCiteCost := 4 + args.size + hyps.size + 3 * k + 8 * nBindTypes
  return {
    factId := factId
    key := key
    decl := decl
    base := args.size - 1
    boundArgCount := boundArgCount
    depFloor := H_L + k
    worldBound := H_L
    baseScope := baseScope
    gIdx := gIdx
    tL := tL
    tR := tR
    tT := tT
    deriv := origDeriv
    origCtx := origCtx
    worldFacts := worldFacts
    hasBinders := hasBinders
    canonArgTys := canonArgTys
    yStart := yStart
    m := m
    estStmtCost := estStmtCost
    estCiteCost := estCiteCost
    estProofCost := estProofCost
    estUses := estUses
  }

/-! ## Global cross-declaration analysis and measured cost-model selection -/

/-- Per-declaration `(Γ, a, b, T)` memoization key for linear-time DAG analysis of `ProjDeriv`. -/
structure LocalVisitKey where
  hashVal : UInt64
  ctx : List Spec.Expr
  lhs : Spec.Expr
  rhs : Spec.Expr
  ty : Spec.Expr

def mkLocalVisitKey (ctx : List Spec.Expr) (lhs rhs ty : Spec.Expr) : LocalVisitKey :=
  let h := mixHash (hashSpecExprList ctx)
    (mixHash (hashSpecExpr lhs) (mixHash (hashSpecExpr rhs) (hashSpecExpr ty)))
  { hashVal := h, ctx := ctx, lhs := lhs, rhs := rhs, ty := ty }

instance : BEq LocalVisitKey where
  beq a b :=
    a.hashVal == b.hashVal && a.ctx.length == b.ctx.length &&
    a.lhs.eqB b.lhs && a.rhs.eqB b.rhs && a.ty.eqB b.ty &&
    eqSpecExprList a.ctx b.ctx

instance : Hashable LocalVisitKey where
  hash k := k.hashVal

/-- Stored summary of a canonical fact in the global `FactAnalyzer`.
Stores the unremapped original derivation plus `(origCtx, kept)` so `LocalLemmaSpec` maps
kept variables directly via sparse `baseScope` without ever deep-copying `ProjDeriv` DAGs. -/
structure FactRecord where
  id : Nat
  key : CanonFactKey
  origDeriv : ProjDeriv
  origCtx : List Spec.Expr
  kept : Array Nat
  worldFactIds : Array Nat
  childFactIds : Array Nat
  ownCost : Nat
  isLeaf : Bool
  hoistable : Bool
  stmtCost : Nat
  citeCost : Nat
  distinctSites : Nat := 1

/-- Memoized result of visiting one `(Γ, d)` node during analysis. -/
structure VisitInfo where
  derivFreeMask : Nat
  worldFactIds : Array Nat
  factId : Nat

structure FactAnalyzer where
  natMode : LitMode := .unary natLitUnaryBound
  natCertFacts : Std.HashMap NatOpCertKey (List Preterm) := ∅
  strCertFacts : List Preterm := []
  worldFacts : Array Preterm := #[]
  worldFactMap : Std.HashMap Preterm Nat := ∅
  facts : Array FactRecord := #[]
  factMap : Std.HashMap CanonFactKey Nat := ∅
  rootFactIds : Array Nat := #[]
  -- Refinement #1 diagnostics: agreement between conclusion free vars and derivation `.bvar` vars
  nodesAnalyzed : Nat := 0
  contextAgreed : Nat := 0
  extraDerivVars : Nat := 0
  -- Per-declaration visit cache (cleared between declarations)
  localMemo : Std.HashMap LocalVisitKey VisitInfo := ∅
  -- Cross-declaration memo of closed (`derivFreeMask == 0`) facts so repeated closed sub-derivations
  -- (e.g. `ClosedLamEq` for `Nat.brecOn`/symbolic `Nat` ops) are never re-walked across distinct `Γ`s.
  closedMemo : Std.HashMap CanonFactKey VisitInfo := ∅

def internWorldFact (st : FactAnalyzer) (w : Preterm) : FactAnalyzer × Nat :=
  match st.worldFactMap[w]? with
  | some id => (st, id)
  | none =>
      let id := st.worldFacts.size
      ({ st with worldFacts := st.worldFacts.push w, worldFactMap := st.worldFactMap.insert w id }, id)

def mergeSortedIds (a b : Array Nat) : Array Nat :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else Id.run do
    let mut out : Array Nat := Array.mkEmpty (a.size + b.size)
    let mut i := 0
    let mut j := 0
    while i < a.size && j < b.size do
      let x := a[i]!
      let y := b[j]!
      if x < y then
        out := out.push x; i := i + 1
      else if y < x then
        out := out.push y; j := j + 1
      else
        out := out.push x; i := i + 1; j := j + 1
    while i < a.size do
      out := out.push a[i]!; i := i + 1
    while j < b.size do
      out := out.push b[j]!; j := j + 1
    return out

def dedupIds (xs : Array Nat) : Array Nat :=
  if xs.size ≤ 1 then xs
  else
    let sorted := xs.qsort (· < ·)
    Id.run do
      let mut out : Array Nat := Array.mkEmpty sorted.size
      for x in sorted do
        if out.isEmpty || out.back! != x then
          out := out.push x
      return out

/-- Estimate the local MMB proof-command cost of one `ProjDeriv` constructor's OWN rule step
(excluding its child `ProjDeriv`s, which are accounted for separately in the DAG), calibrated
against measured MMB command counts including substitution and alpha-alignment work. -/
def estimateOwnCost : ProjDeriv → Nat
  | .bvar _ _ => 6
  | .sortDF _ _ => 12
  | .constDF _ _ ty _ _ => 24 + 5 * exprCostSize ty
  | .equation _ lhs rhs ty _ => 30 + 5 * (exprCostSize lhs + exprCostSize rhs + exprCostSize ty)
  | .symm _ _ _ _ => 12
  | .trans _ _ _ _ _ _ => 24
  | .appDF _ _ _ _ _ B _ _ => 36 + 8 * exprCostSize B
  | .lamDF A _ _ _ _ _ _ _ => 28 + 3 * exprCostSize A
  | .forallEDF A _ _ _ _ _ _ _ => 28 + 3 * exprCostSize A
  | .defeqDF _ _ _ _ _ _ _ => 24
  | .beta _ b _ B _ _ => 48 + 10 * (exprCostSize b + exprCostSize B)
  | .eta _ _ _ _ => 28
  | .proofIrrel _ _ _ _ _ _ => 28
  | .projEq r i _ _ _ _ _ _ _ _ _ _ _ _ =>
      60 + 6 * exprCostSize r.ctorTy + 45 * (r.nP + i + i)
  | .projEqProp r i _ _ _ _ _ _ _ _ _ _ _ _ =>
      65 + 6 * exprCostSize r.ctorTy + 48 * (r.nP + i + i)
  | .projBeta r _ _ _ _ _ _ _ _ _ _ =>
      32 + 6 * exprCostSize r.ctorTy + 45 * (r.nP + r.nF)
  | .structEta r _ _ _ _ _ => 32 + 8 * (r.nP + r.nF)
  | .natLitRefl _ | .natLitZero => 16
  | .natLitSucc k => 24 + 4 * (k.log2 + 1)
  | .natPred0 _ => 12
  | .natPredSucc _ k => 16 + 4 * (k.log2 + 1)
  | .natAddEq _ a b | .natSubEq _ a b | .natBeqEq _ _ _ _ a b | .natBleEq _ _ _ _ a b =>
      20 + 6 * (max a.log2 b.log2 + 1)
  | .natMulEq _ a b => 24 + 8 * (a.log2 + 1) * (b.log2 + 1)
  | .natPowEq _ a b => 32 + 12 * (b.log2 + 1) * (a.log2 + 1)
  | .natShlEq _ _ b => 24 + 12 * min b 4096
  | .strLitRefl s => 16 + 24 * s.length
  | .strLitExpand s => 20 + 28 * s.length
  | .strLitExpandDirect _ _ s _ => 24 + 28 * s.length
  | .natDivEq _ a b | .natModEq _ a b => 24 + 8 * (a.log2 + 1) * (b.log2 + 1)
  | .natGcdEq _ a b => 32 + 12 * (a.log2 + 1) * (b.log2 + 1)
  | .natLog2Eq _ a => 16 + 6 * (a.log2 + 1)
  | .natLandEq _ a b | .natLorEq _ a b | .natXorEq _ a b =>
      20 + 8 * (max a.log2 b.log2 + 1)
  | .natShrEq _ a b => 20 + 8 * (max a.log2 b.log2 + 1)

/-- Estimate statement & citation costs directly from `(key, worldFacts)` calibrated for
`UTermSave`/`URef`-shared unify streams (`ProofEncoding.declarationShared`). -/
def estimateLemmaOverhead (key : CanonFactKey) (worldFacts : Array Preterm)
    (wfIds : Array Nat) : Bool × Nat × Nat :=
  let H_L := wfIds.foldl (fun acc id => max acc (maxVarPreterm (worldFacts.getD id (.term 0)))) 0
  let k := key.ctx.length
  let nBindTypes := key.ctx.foldl (fun acc ty => if specBinderCount ty > 0 then acc + 1 else acc) 0
  let m := max (projScopeBinderCount key.ctx)
    (max (specBinderCount key.lhs) (max (specBinderCount key.rhs) (specBinderCount key.ty)))
  let boundArgs := H_L + k + m
  if boundArgs > 32 then
    (false, 0, 0)
  else
    let numArgs := 1 + H_L + k + 1 + nBindTypes + m
    let numHyps := wfIds.size + k + nBindTypes
    let conclSz := exprCostSize key.lhs + exprCostSize key.rhs + exprCostSize key.ty
    let ctxSz := key.ctx.foldl (fun acc ty => acc + exprCostSize ty) 0
    -- With `declarationShared`, repeated names/subterms across conclusion and world hypotheses
    -- compress heavily via `UTermSave`/`URef`.
    let stmtCost := 24 + 2 * numArgs + conclSz + ctxSz + 18 * wfIds.size
    let citeCost := 4 + numArgs + numHyps + 3 * k + 8 * nBindTypes
    (true, stmtCost, citeCost)

abbrev AnalyzeM := StateM FactAnalyzer

mutual

def analyzeDerivList (U : Nat) (Γ : List Spec.Expr) (ds : List ProjDeriv)
    (derivMask : Nat) (wfIds childIds : Array Nat) :
    AnalyzeM (Nat × Array Nat × Array Nat) :=
  match ds with
  | [] => return (derivMask, wfIds, childIds)
  | dp :: rest => do
      let rp ← analyzeDeriv U Γ dp
      analyzeDerivList U Γ rest
        (derivMask ||| rp.derivFreeMask)
        (mergeSortedIds wfIds rp.worldFactIds)
        (childIds.push rp.factId)
termination_by sizeOf ds

def analyzeOptDerivList (U : Nat) (Γ : List Spec.Expr) (ods : List (Option ProjDeriv))
    (derivMask : Nat) (wfIds childIds : Array Nat) :
    AnalyzeM (Nat × Array Nat × Array Nat) :=
  match ods with
  | [] => return (derivMask, wfIds, childIds)
  | od :: rest => do
      let mut dm := derivMask
      let mut wfs := wfIds
      let mut cids := childIds
      match od with
      | none => pure ()
      | some dDom =>
          let rdom ← analyzeDeriv U Γ dDom
          dm := dm ||| rdom.derivFreeMask
          wfs := mergeSortedIds wfs rdom.worldFactIds
          cids := cids.push rdom.factId
      analyzeOptDerivList U Γ rest dm wfs cids
termination_by sizeOf ods

def maxAnalyzeNodes : Nat := 250000
def maxTotalFacts : Nat := 100000

/-- Analyze a `ProjDeriv` in `(U, Γ)`, memoized by `(Γ, concl(d))` so shared `ProjReconstruct`
DAGs are traversed in linear time. Returns `(derivFreeMask, worldFactIds, canonFactId)`. -/
def analyzeDeriv (U : Nat) (Γ : List Spec.Expr) (d : ProjDeriv) : AnalyzeM VisitInfo := do
  let (a, b, T) := derivConclusion d
  let vkey := mkLocalVisitKey Γ a b T
  let st0 ← get
  if let some hit := st0.localMemo[vkey]? then
    return hit
  let conclMask0 := freeBVarsMask a ||| freeBVarsMask b ||| freeBVarsMask T
  if conclMask0 == 0 then
    let ckey0 := mkCanonFactKey U [] a b T
    if let some hit := st0.closedMemo[ckey0]? then
      let facts' :=
        match st0.facts[hit.factId]? with
        | some rec0 => st0.facts.set! hit.factId { rec0 with distinctSites := rec0.distinctSites + 1 }
        | none => st0.facts
      set { st0 with
        facts := facts'
        localMemo := st0.localMemo.insert vkey hit }
      return hit
  if st0.localMemo.size ≥ maxAnalyzeNodes || st0.facts.size ≥ maxTotalFacts then
    return { derivFreeMask := 0, worldFactIds := #[], factId := 0 }
  let mut derivMask : Nat := 0
  let mut wfIds : Array Nat := #[]
  let mut childIds : Array Nat := #[]
  match d with
  | .bvar i _ =>
      derivMask := 1 <<< i
  | .sortDF _ _ => pure ()
  | .constDF c k ty _ _ =>
      let st ← get
      if let some wf := projHasApartWith st.natMode c k ty then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
  | .equation k lhs rhs ty _ =>
      let st ← get
      if let some wf := projEquationApartWith st.natMode k lhs rhs ty then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
  | .symm _ _ _ d1 =>
      let r1 ← analyzeDeriv U Γ d1
      derivMask := r1.derivFreeMask
      wfIds := r1.worldFactIds
      childIds := #[r1.factId]
  | .trans _ _ _ _ d1 d2 =>
      let r1 ← analyzeDeriv U Γ d1
      let r2 ← analyzeDeriv U Γ d2
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .appDF _ _ _ _ _ _ df da =>
      let r1 ← analyzeDeriv U Γ df
      let r2 ← analyzeDeriv U Γ da
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .lamDF A _ _ _ _ _ dA db =>
      let r1 ← analyzeDeriv U Γ dA
      let r2 ← analyzeDeriv U (A :: Γ) db
      derivMask := r1.derivFreeMask ||| (r2.derivFreeMask >>> 1)
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .forallEDF A _ _ _ _ _ dA db =>
      let r1 ← analyzeDeriv U Γ dA
      let r2 ← analyzeDeriv U (A :: Γ) db
      derivMask := r1.derivFreeMask ||| (r2.derivFreeMask >>> 1)
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .defeqDF _ _ _ _ _ dAB dab =>
      let r1 ← analyzeDeriv U Γ dAB
      let r2 ← analyzeDeriv U Γ dab
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .beta A _ _ _ db da =>
      let r1 ← analyzeDeriv U Γ da
      let r2 ← analyzeDeriv U (A :: Γ) db
      derivMask := r1.derivFreeMask ||| (r2.derivFreeMask >>> 1)
      wfIds := mergeSortedIds r1.worldFactIds r2.worldFactIds
      childIds := #[r1.factId, r2.factId]
  | .eta _ _ _ df =>
      let r1 ← analyzeDeriv U Γ df
      derivMask := r1.derivFreeMask
      wfIds := r1.worldFactIds
      childIds := #[r1.factId]
  | .proofIrrel _ _ _ dp dh1 dh2 =>
      let r1 ← analyzeDeriv U Γ dp
      let r2 ← analyzeDeriv U Γ dh1
      let r3 ← analyzeDeriv U Γ dh2
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask ||| r3.derivFreeMask
      wfIds := mergeSortedIds (mergeSortedIds r1.worldFactIds r2.worldFactIds) r3.worldFactIds
      childIds := #[r1.factId, r2.factId, r3.factId]
  | .projEq r _ _ _ _ _ _ _ _ _ dStructTy dS dFieldTy _ =>
      let st ← get
      if let some wf := projStructInfoApartWith st.natMode r.tn r.ctor r.nL r.nP r.nI r.nF
          r.ctorTy r.lT then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
      let r1 ← analyzeDeriv U Γ dStructTy
      let r2 ← analyzeDeriv U Γ dS
      let r3 ← analyzeDeriv U Γ dFieldTy
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask ||| r3.derivFreeMask
      wfIds := mergeSortedIds wfIds
        (mergeSortedIds r1.worldFactIds (mergeSortedIds r2.worldFactIds r3.worldFactIds))
      childIds := #[r1.factId, r2.factId, r3.factId]
  | .projEqProp r _ _ _ _ _ _ _ _ _ dStructTy dS props dFieldTy =>
      let st ← get
      if let some wf := projStructInfoApartWith st.natMode r.tn r.ctor r.nL r.nP r.nI r.nF
          r.ctorTy r.lT then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
      let r1 ← analyzeDeriv U Γ dStructTy
      let r2 ← analyzeDeriv U Γ dS
      let (dm1, wf1, ci1) ← analyzeOptDerivList U Γ props
        (r1.derivFreeMask ||| r2.derivFreeMask)
        (mergeSortedIds wfIds (mergeSortedIds r1.worldFactIds r2.worldFactIds))
        #[r1.factId, r2.factId]
      let r3 ← analyzeDeriv U Γ dFieldTy
      derivMask := dm1 ||| r3.derivFreeMask
      wfIds := mergeSortedIds wf1 r3.worldFactIds
      childIds := ci1.push r3.factId
  | .projBeta r _ _ _ _ _ _ dParams dFields dProj dVal =>
      let st ← get
      if let some wf := projStructInfoApartWith st.natMode r.tn r.ctor r.nL r.nP r.nI r.nF
          r.ctorTy r.lT then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
      let r1 ← analyzeDeriv U Γ dProj
      let r2 ← analyzeDeriv U Γ dVal
      let (dm1, wf1, ci1) ← analyzeDerivList U Γ dParams
        (r1.derivFreeMask ||| r2.derivFreeMask)
        (mergeSortedIds wfIds (mergeSortedIds r1.worldFactIds r2.worldFactIds))
        #[r1.factId, r2.factId]
      let (dm2, wf2, ci2) ← analyzeDerivList U Γ dFields dm1 wf1 ci1
      derivMask := dm2
      wfIds := wf2
      childIds := ci2
  | .structEta r _ _ _ dE dCtorApp =>
      let wf := projStructEtaInfoApart r.tn r.ctor r.nL r.nP r.nF
      let st ← get
      let (st', wid) := internWorldFact st wf
      set st'
      wfIds := #[wid]
      let r1 ← analyzeDeriv U Γ dE
      let r2 ← analyzeDeriv U Γ dCtorApp
      derivMask := r1.derivFreeMask ||| r2.derivFreeMask
      wfIds := mergeSortedIds wfIds (mergeSortedIds r1.worldFactIds r2.worldFactIds)
      childIds := #[r1.factId, r2.factId]
  | .natLitRefl _ | .natLitZero | .natLitSucc _ =>
      let st ← get
      let natE : Spec.Expr := .const Spec.natName []
      let mut needed : List Preterm := [natLitNatInductApart]
      if let some hZ := projHasApartWith st.natMode Spec.natZeroName 0 natE then
        needed := needed ++ [hZ]
      if let some hS := projHasApartWith st.natMode Spec.natSuccName 0 (.forallE natE natE) then
        needed := needed ++ [hS]
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in needed do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'
        ids := ids.push wid
      set stCur
      wfIds := dedupIds ids
  | .natAddEq c _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.add c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natPred0 c | .natPredSucc c _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.pred c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natSubEq c _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.sub c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natMulEq c _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.mul c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natPowEq c _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.pow c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natShlEq c _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.shl c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natBeqEq c bl tr fl _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.beq c bl tr fl) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natBleEq c bl tr fl _ _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.ble c bl tr fl) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .strLitRefl _ | .strLitExpand _ =>
      let st ← get
      let mut stCur := st
      let mut ids : Array Nat := #[]
      for wf in st.strCertFacts do
        let (st', wid) := internWorldFact stCur wf
        stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .strLitExpandDirect strU strTy _ dExp =>
      let st ← get
      if let some wf := projHasApartWith st.natMode Spec.stringName strU strTy then
        let (st', wid) := internWorldFact st wf
        set st'
        wfIds := #[wid]
      let r1 ← analyzeDeriv U Γ dExp
      derivMask := r1.derivFreeMask
      wfIds := mergeSortedIds wfIds r1.worldFactIds
      childIds := #[r1.factId]
  | .natDivEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.div c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natModEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.mod c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natGcdEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.gcd c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natLog2Eq c _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.log2 c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natLandEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.land c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natLorEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.lor c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natXorEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.xor c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  | .natShrEq c _ _ =>
      let st ← get; let mut stCur := st; let mut ids : Array Nat := #[]
      for wf in st.natCertFacts.getD (.shr c) [natLitNatInductApart] do
        let (st', wid) := internWorldFact stCur wf; stCur := st'; ids := ids.push wid
      set stCur; wfIds := dedupIds ids
  -- Collect free vars from BOTH conclusion `(a, b, T)` AND derivation `.bvar` steps;
  -- check agreement and keep extra vars when the derivation references variables discarded from the conclusion.
  let conclMask := freeBVarsMask a ||| freeBVarsMask b ||| freeBVarsMask T
  let closedConcl := closeMaskInContext Γ conclMask
  let closedFull := closeMaskInContext Γ (conclMask ||| derivMask)
  let hasExtra := closedFull != closedConcl
  let kept := keptIndicesFromMask Γ.length closedFull
  let oldToNew := buildOldToNew Γ.length kept
  let ctxMin := compactContext Γ kept oldToNew
  let aMin := remapExpr oldToNew 0 a
  let bMin := remapExpr oldToNew 0 b
  let TMin := remapExpr oldToNew 0 T
  let ckey := mkCanonFactKey U ctxMin aMin bMin TMin
  let st ← get
  let nodesAnalyzed := st.nodesAnalyzed + 1
  let contextAgreed := if hasExtra then st.contextAgreed else st.contextAgreed + 1
  let extraDerivVars := if hasExtra then st.extraDerivVars + 1 else st.extraDerivVars
  let (factId, st1) :=
    match st.factMap[ckey]? with
    | some existingId =>
        let facts' :=
          match st.facts[existingId]? with
          | some rec0 => st.facts.set! existingId { rec0 with distinctSites := rec0.distinctSites + 1 }
          | none => st.facts
        (existingId, { st with
          facts := facts'
          nodesAnalyzed := nodesAnalyzed
          contextAgreed := contextAgreed
          extraDerivVars := extraDerivVars })
    | none =>
        let newId := st.facts.size
        let childrenClean := (dedupIds childIds).filter (· < newId)
        let leaf := isTinyLeaf d
        let (hoistable, stmtCost, citeCost) :=
          if leaf then (false, 0, 0)
          else estimateLemmaOverhead ckey st.worldFacts wfIds
        let recEntry : FactRecord := {
          id := newId
          key := ckey
          origDeriv := d
          origCtx := Γ
          kept := kept
          worldFactIds := wfIds
          childFactIds := childrenClean
          ownCost := estimateOwnCost d
          isLeaf := leaf
          hoistable := hoistable
          stmtCost := stmtCost
          citeCost := citeCost
        }
        (newId, { st with
          facts := st.facts.push recEntry
          factMap := st.factMap.insert ckey newId
          nodesAnalyzed := nodesAnalyzed
          contextAgreed := contextAgreed
          extraDerivVars := extraDerivVars })
  let info : VisitInfo := { derivFreeMask := derivMask, worldFactIds := wfIds, factId := factId }
  let isHoist := match st1.facts[factId]? with | some r => r.hoistable | none => false
  let closedMemo' :=
    if conclMask == 0 && derivMask == 0 && isHoist then st1.closedMemo.insert ckey info
    else st1.closedMemo
  set { st1 with localMemo := st1.localMemo.insert vkey info, closedMemo := closedMemo' }
  return info
termination_by sizeOf d

end

/-- Analyze one public theorem root `(U, Γ, d)` and record its root fact ID.
Clears `localMemo` between roots so intra-theorem sharing is respected accurately while
cross-declaration sharing accumulates in `facts` / `factMap`. -/
def analyzeRoot (st : FactAnalyzer) (U : Nat) (Γ : List Spec.Expr) (d : ProjDeriv) :
    FactAnalyzer :=
  let (info, st1) := (analyzeDeriv U Γ d).run { st with localMemo := ∅ }
  { st1 with rootFactIds := st1.rootFactIds.push info.factId, localMemo := ∅ }

/-- Analysis and selection result returned by `selectSharedFacts`. -/
structure SharedFactsPlan where
  lemmas : Array LocalLemmaSpec
  totalCanonicalFacts : Nat
  nodesAnalyzed : Nat
  contextAgreed : Nat
  extraDerivVars : Nat
  totalHoisted : Nat := 0
  outlinedCount : Nat := 0

/-- Run the 3-iteration measured cost model over all canonical facts in `st`:
1. Bottom-up: compute effective inline proof cost `effCost[id]` given currently hoisted children.
2. Top-down (reverse topological order, parents before children): propagate `liveUses[id]`.
   A hoisted lemma emits its body ONCE (contributing `+1` use to each child);
   an unhoisted fact emits its body `liveUses[id]` times (contributing `+liveUses[id]` to each child).
   A fact is hoisted iff `liveUses ≥ 2` and `(liveUses - 1) * effCost > stmtCost + liveUses * citeCost`.
3. Enforce `maxLemmas` on shared facts BEFORE Pass 4 so Pass 4's bottom-up cost model sees the
   exact retained `hoisted` bitset and never lets a parent blow up from a dropped child.
Returns selected `LocalLemmaSpec`s in strict bottom-up topological order (children before parents). -/
def selectSharedFacts (st : FactAnalyzer) (maxLemmas : Nat := 12000) : SharedFactsPlan :=
  let n := st.facts.size
  if n == 0 then
    { lemmas := #[], totalCanonicalFacts := 0, nodesAnalyzed := st.nodesAnalyzed,
      contextAgreed := st.contextAgreed, extraDerivVars := st.extraDerivVars }
  else Id.run do
    let mut hoisted : Array Bool := Array.replicate n false
    let mut effCost : Array Nat := Array.replicate n 0
    let mut liveUses : Array Nat := Array.replicate n 0
    for _iter in [:3] do
      -- Bottom-up effective inline cost given current `hoisted`
      for id in [:n] do
        if let some f := st.facts[id]? then
          let mut c := f.ownCost
          for cid in f.childFactIds do
            if let some child := st.facts[cid]? then
              if hoisted.getD cid false then
                c := c + child.citeCost
              else
                c := c + effCost.getD cid 0
          effCost := effCost.set! id (min c 10000000)
      -- Top-down live use counts + measured cost-benefit decision
      liveUses := Array.replicate n 0
      for rid in st.rootFactIds do
        if rid < n then
          liveUses := liveUses.set! rid (liveUses.getD rid 0 + 1)
      let mut nextHoisted : Array Bool := Array.replicate n false
      for step in [:n] do
        let id := n - 1 - step
        let uRaw := liveUses.getD id 0
        if uRaw > 0 then
          if let some f := st.facts[id]? then
            let u := min uRaw f.distinctSites
            let benefit := (u - 1) * effCost.getD id 0
            let overhead := f.stmtCost + u * f.citeCost
            let shouldHoist := f.hoistable && u ≥ 2 && benefit > overhead
            nextHoisted := nextHoisted.set! id shouldHoist
            let childInc := if shouldHoist then 1 else u
            for cid in f.childFactIds do
              if cid < n then
                liveUses := liveUses.set! cid (min (liveUses.getD cid 0 + childInc) 1000000)
      hoisted := nextHoisted
    -- Cap shared lemmas BEFORE Pass 4 so Pass 4 sees the exact retained `hoisted` set.
    let mut sharedIds : Array Nat := #[]
    for id in [:n] do
      if hoisted.getD id false then
        sharedIds := sharedIds.push id
    let totalHoistedCount := sharedIds.size
    if sharedIds.size > maxLemmas then
      let scored := sharedIds.map fun id =>
        match st.facts[id]? with
        | none => (0, id)
        | some f =>
            let u := min (liveUses.getD id 0) f.distinctSites
            let save := (u - 1) * effCost.getD id 0 - (f.stmtCost + u * f.citeCost)
            (save, id)
      sharedIds := ((scored.qsort (fun a b => a.1 > b.1)).extract 0 maxLemmas).map Prod.snd
      hoisted := Array.replicate n false
      for id in sharedIds do
        hoisted := hoisted.set! id true
    -- Pass 4 (bottom-up proof outlining): if any single root or lemma still exceeds
    -- `outlineThreshold` estimated commands given the ACTUAL retained `hoisted` set, greedily
    -- outline large single-use (`liveUses ≥ 1`) hoistable sub-derivations in strict bottom-up
    -- topological order so neither the outlined lemma nor its parent approaches `mm0-c`'s
    -- 65,536 heap limit or blows up in `encodeDAGPruned`.
    let outlineThreshold : Nat := 80000
    let mut outlined : Array Bool := Array.replicate n false
    let mut curCost : Array Nat := Array.replicate n 0
    for id in [:n] do
      if let some f := st.facts[id]? then
        let mut c := f.ownCost
        for cid in f.childFactIds do
          if let some child := st.facts[cid]? then
            if hoisted.getD cid false || outlined.getD cid false then
              c := c + child.citeCost
            else
              c := c + curCost.getD cid 0
        let cCap := min c 10000000
        if !hoisted.getD id false && f.hoistable && liveUses.getD id 0 > 0 && cCap ≥ outlineThreshold then
          outlined := outlined.set! id true
          curCost := curCost.set! id cCap
        else
          curCost := curCost.set! id cCap
    let mut outlinedIds : Array Nat := #[]
    for id in [:n] do
      if outlined.getD id false then
        outlinedIds := outlinedIds.push id
    let selectedIds := (outlinedIds ++ sharedIds).qsort (· < ·)
    let mut specs : Array LocalLemmaSpec := Array.mkEmpty selectedIds.size
    for id in selectedIds do
      if let some f := st.facts[id]? then
        let wfs := f.worldFactIds.toList.map fun wid => st.worldFacts.getD wid (.term 0)
        if let some spec := buildLocalLemmaSpec? id f.key f.origDeriv f.origCtx f.kept wfs (curCost.getD id 0) (min (liveUses.getD id 0) f.distinctSites) st.natMode then
          specs := specs.push spec
    return {
      lemmas := specs
      totalCanonicalFacts := n
      nodesAnalyzed := st.nodesAnalyzed
      contextAgreed := st.contextAgreed
      extraDerivVars := st.extraDerivVars
      totalHoisted := totalHoistedCount
      outlinedCount := outlinedIds.size
    }

/-- Fast per-derivation lookup helper: given `(U, Γ, d)` and `derivFreeMask`, compute the
exact `(keptIndices, canonKey)` to probe `lemmaTable`. -/
def computeCallKey (U : Nat) (Γ : List Spec.Expr) (d : ProjDeriv) (derivMask : Nat) :
    Array Nat × CanonFactKey :=
  let (a, b, T) := derivConclusion d
  let conclMask := freeBVarsMask a ||| freeBVarsMask b ||| freeBVarsMask T
  let closedFull := closeMaskInContext Γ (conclMask ||| derivMask)
  let kept := keptIndicesFromMask Γ.length closedFull
  let oldToNew := buildOldToNew Γ.length kept
  let ctxMin := compactContext Γ kept oldToNew
  let aMin := remapExpr oldToNew 0 a
  let bMin := remapExpr oldToNew 0 b
  let TMin := remapExpr oldToNew 0 T
  (kept, mkCanonFactKey U ctxMin aMin bMin TMin)

/-- Compute a per-derivation `LocalVisitKey → (kept, CanonFactKey)` table in a single memoized
pass so `ProjDAGEmitter.emitDeriv` can probe `lemmaTable` in O(1) without re-walking `d`. -/
structure DerivCallTable where
  entries : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) := ∅

structure CallMaskState where
  masks : Std.HashMap LocalVisitKey Nat := ∅
  table : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) := ∅
  closedSet : Std.HashSet CanonFactKey := ∅

mutual

def buildCallDerivList (U : Nat) (Γ : List Spec.Expr)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma) (ds : List ProjDeriv) (mask : Nat) :
    StateM CallMaskState Nat :=
  match ds with
  | [] => return mask
  | dp :: rest => do
      let m ← buildCallTableAux U Γ lemmaTable dp
      buildCallDerivList U Γ lemmaTable rest (mask ||| m)
termination_by sizeOf ds

def buildCallOptDerivList (U : Nat) (Γ : List Spec.Expr)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma) (ods : List (Option ProjDeriv))
    (mask : Nat) : StateM CallMaskState Nat :=
  match ods with
  | [] => return mask
  | od :: rest => do
      let mut m := mask
      match od with
      | none => pure ()
      | some dDom => m := m ||| (← buildCallTableAux U Γ lemmaTable dDom)
      buildCallOptDerivList U Γ lemmaTable rest m
termination_by sizeOf ods

def buildCallTableAux (U : Nat) (Γ : List Spec.Expr)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma) (d : ProjDeriv) :
    StateM CallMaskState Nat := do
  let (a, b, T) := derivConclusion d
  let vkey := mkLocalVisitKey Γ a b T
  let st0 ← get
  if let some m := st0.masks[vkey]? then
    return m
  let conclMask := freeBVarsMask a ||| freeBVarsMask b ||| freeBVarsMask T
  let pairConcl := computeCallKey U Γ d 0
  if lemmaTable.contains pairConcl.2 then
    modify fun st => {
      st with
      masks := st.masks.insert vkey conclMask
      table := st.table.insert vkey pairConcl
    }
    return conclMask
  if st0.masks.size ≥ maxAnalyzeNodes then
    return 0
  let mut mask : Nat := 0
  match d with
  | .bvar i _ => mask := 1 <<< i
  | .sortDF _ _ | .constDF _ _ _ _ _ | .equation _ _ _ _ _
  | .natLitRefl _ | .natLitZero | .natLitSucc _
  | .natAddEq _ _ _ | .natPred0 _ | .natPredSucc _ _
  | .natSubEq _ _ _ | .natMulEq _ _ _ | .natPowEq _ _ _ | .natShlEq _ _ _
  | .natBeqEq _ _ _ _ _ _ | .natBleEq _ _ _ _ _ _
  | .strLitRefl _ | .strLitExpand _
  | .natDivEq _ _ _ | .natModEq _ _ _ | .natGcdEq _ _ _ | .natLog2Eq _ _
  | .natLandEq _ _ _ | .natLorEq _ _ _ | .natXorEq _ _ _ | .natShrEq _ _ _ => pure ()
  | .symm _ _ _ d1 | .eta _ _ _ d1 | .strLitExpandDirect _ _ _ d1 =>
      mask ← buildCallTableAux U Γ lemmaTable d1
  | .trans _ _ _ _ d1 d2 | .appDF _ _ _ _ _ _ d1 d2 | .defeqDF _ _ _ _ _ d1 d2
  | .structEta _ _ _ _ d1 d2 =>
      let m1 ← buildCallTableAux U Γ lemmaTable d1
      let m2 ← buildCallTableAux U Γ lemmaTable d2
      mask := m1 ||| m2
  | .projBeta _ _ _ _ _ _ _ dParams dFields d1 d2 =>
      let m1 ← buildCallTableAux U Γ lemmaTable d1
      let m2 ← buildCallTableAux U Γ lemmaTable d2
      let m3 ← buildCallDerivList U Γ lemmaTable dParams (m1 ||| m2)
      mask ← buildCallDerivList U Γ lemmaTable dFields m3
  | .lamDF A _ _ _ _ _ dA db | .forallEDF A _ _ _ _ _ dA db =>
      let m1 ← buildCallTableAux U Γ lemmaTable dA
      let m2 ← buildCallTableAux U (A :: Γ) lemmaTable db
      mask := m1 ||| (m2 >>> 1)
  | .beta A _ _ _ db da =>
      let m1 ← buildCallTableAux U Γ lemmaTable da
      let m2 ← buildCallTableAux U (A :: Γ) lemmaTable db
      mask := m1 ||| (m2 >>> 1)
  | .proofIrrel _ _ _ dp dh1 dh2 =>
      let m1 ← buildCallTableAux U Γ lemmaTable dp
      let m2 ← buildCallTableAux U Γ lemmaTable dh1
      let m3 ← buildCallTableAux U Γ lemmaTable dh2
      mask := m1 ||| m2 ||| m3
  | .projEq _ _ _ _ _ _ _ _ _ _ dStructTy dS dFieldTy _ =>
      let m1 ← buildCallTableAux U Γ lemmaTable dStructTy
      let m2 ← buildCallTableAux U Γ lemmaTable dS
      let m3 ← buildCallTableAux U Γ lemmaTable dFieldTy
      mask := m1 ||| m2 ||| m3
  | .projEqProp _ _ _ _ _ _ _ _ _ _ dStructTy dS props dFieldTy =>
      let m1 ← buildCallTableAux U Γ lemmaTable dStructTy
      let m2 ← buildCallTableAux U Γ lemmaTable dS
      let m3 ← buildCallOptDerivList U Γ lemmaTable props (m1 ||| m2)
      let m4 ← buildCallTableAux U Γ lemmaTable dFieldTy
      mask := m3 ||| m4
  let pair := computeCallKey U Γ d mask
  modify fun st => {
    masks := st.masks.insert vkey mask
    table := st.table.insert vkey pair
    closedSet := if conclMask == 0 && mask == 0 then st.closedSet.insert pair.2 else st.closedSet
  }
  return mask
termination_by sizeOf d

end

def buildCallTable (U : Nat) (Γ : List Spec.Expr) (d : ProjDeriv)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅) : DerivCallTable :=
  let (_, st) := (buildCallTableAux U Γ lemmaTable d).run {}
  { entries := st.table }

end Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts
