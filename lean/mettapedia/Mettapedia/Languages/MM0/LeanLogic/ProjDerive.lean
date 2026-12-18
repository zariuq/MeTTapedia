module

public import Mettapedia.Languages.MM0.LeanLogic.ProjStatement
public import Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables

/-!
# Proof-Relevant Derivation Tree for `core + alpha + proj` (`ProjDeriv`)

Untrusted intermediate derivation representation 1-to-1 with `proj.mm0`'s typing, definitional
equality, projection, `projBeta`, and `structEta` axioms. A constructor's declared type is walked
literally (`walkParams`, `walkFields`, `walkFieldsG` with `fstepFree` / `fstepProp`, `walkArgs`):
the walk is determined by the structure record, the use's levels and the arguments, so a
derivation carries only the judgments the walk needs (a proposition proof for each guarded
dependent field, one typing per constructor argument).

Every proof emitted from `ProjDeriv` by `ProjDAGEmitter` is verified independently by
`FastVerify.verifyFast`, `ProofEncoding.readExport?`, stock `mm0-c`, and the kernel-certified
soundness theorem `LeanProjConservativity.shipped_mmb_replay_proj_trust_theorem`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjDerive

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement

def hashPretermKey : Preterm → UInt64
  | .var i => mixHash 1 (hash i)
  | .term t => mixHash 2 (hash t)
  | .app f a => mixHash 3 (mixHash (hashPretermKey f) (hashPretermKey a))

/-- Syntactic witness for `neverZero l` (`ProjGuardPolicy.strictNeverZero`). -/
inductive NeverZeroStep where
  | succ (a : VLevel)
  | joinL (a b : VLevel) (ha : NeverZeroStep)
  | joinR (a b : VLevel) (hb : NeverZeroStep)
  | imp (a b : VLevel) (hb : NeverZeroStep)

def buildNeverZero? : VLevel → Option NeverZeroStep
  | .zero | .param _ => none
  | .succ a => some (.succ a)
  | .max a b =>
      match buildNeverZero? a with
      | some ha => some (.joinL a b ha)
      | none => (buildNeverZero? b).map (.joinR a b)
  | .imax a b => (buildNeverZero? b).map (.imp a b)

/-- Key identifying a self-certified `Nat` literal arithmetic operation or helper (`isNat*` /
`isBool*` certificate in `natlit.mm0` / `natops.mm0`, proved once per file as a `0x0E` local MM0
theorem and never licensed by name). -/
inductive NatOpCertKey where
  | add (opN : Lean.Name)
  | pred (opN : Lean.Name)
  | sub (opN : Lean.Name)
  | mul (opN : Lean.Name)
  | pow (opN : Lean.Name)
  | shl (opN : Lean.Name)
  | beq (opN boolN trueN falseN : Lean.Name)
  | ble (opN boolN trueN falseN : Lean.Name)
  -- Extended `Nat` arithmetic & abstract Bool/eager helpers (`natops.mm0`).
  | boolCond (boolN trueN falseN : Lean.Name) (condP : Preterm)
  | boolBranch (boolN trueN falseN : Lean.Name) (rP brP : Preterm)
  | natEager (eagerP : Preterm)
  | div (opN : Lean.Name)
  | mod (opN : Lean.Name)
  | gcd (opN : Lean.Name)
  | log2 (opN : Lean.Name)
  | bitwise (opN boolN trueN falseN : Lean.Name)
  | land (opN : Lean.Name)
  | lor (opN : Lean.Name)
  | xor (opN : Lean.Name)
  | shr (opN : Lean.Name)
  deriving BEq

instance : Hashable NatOpCertKey where
  hash
    | .add c => mixHash 1 (hash c)
    | .pred c => mixHash 2 (hash c)
    | .sub c => mixHash 3 (hash c)
    | .mul c => mixHash 4 (hash c)
    | .pow c => mixHash 5 (hash c)
    | .shl c => mixHash 6 (hash c)
    | .beq c b t f => mixHash 7 (mixHash (hash c) (mixHash (hash b) (mixHash (hash t) (hash f))))
    | .ble c b t f => mixHash 8 (mixHash (hash c) (mixHash (hash b) (mixHash (hash t) (hash f))))
    | .boolCond b t f cp => mixHash 9 (mixHash (hash b) (mixHash (hash t) (mixHash (hash f) (hashPretermKey cp))))
    | .boolBranch b t f rp bp => mixHash 10 (mixHash (hash b) (mixHash (hash t) (mixHash (hash f) (mixHash (hashPretermKey rp) (hashPretermKey bp)))))
    | .natEager ep => mixHash 11 (hashPretermKey ep)
    | .div c => mixHash 12 (hash c)
    | .mod c => mixHash 13 (hash c)
    | .gcd c => mixHash 14 (hash c)
    | .log2 c => mixHash 15 (hash c)
    | .bitwise c b t f => mixHash 16 (mixHash (hash c) (mixHash (hash b) (mixHash (hash t) (hash f))))
    | .land c => mixHash 17 (hash c)
    | .lor c => mixHash 18 (hash c)
    | .xor c => mixHash 19 (hash c)
    | .shr c => mixHash 20 (hash c)

def NatOpCertKey.opName : NatOpCertKey → Lean.Name
  | .add c | .pred c | .sub c | .mul c | .pow c | .shl c
  | .beq c _ _ _ | .ble c _ _ _
  | .div c | .mod c | .gcd c | .log2 c | .bitwise c _ _ _
  | .land c | .lor c | .xor c | .shr c => c
  | .boolCond b _ _ _ => .str b "condE"
  | .boolBranch b _ _ _ _ => .str b "branchE"
  | .natEager _ => `Nat.eagerE

/-- Target `isNat*` / `isBool*` MM0 claim preterm concluded by a `0x0E` local certificate theorem. -/
def NatOpCertKey.claimTerm : NatOpCertKey → Preterm
  | .add c => projOp isNatAddTermIdx [world, encodeName Spec.natName, encodeName c]
  | .pred c => projOp isNatPredTermIdx [world, encodeName Spec.natName, encodeName c]
  | .sub c => projOp isNatSubTermIdx [world, encodeName Spec.natName, encodeName c]
  | .mul c => projOp isNatMulTermIdx [world, encodeName Spec.natName, encodeName c]
  | .pow c => projOp isNatPowTermIdx [world, encodeName Spec.natName, encodeName c]
  | .shl c => projOp isNatShlTermIdx [world, encodeName Spec.natName, encodeName c]
  | .beq c b t f => projOp isNatBeqTermIdx
      [world, encodeName Spec.natName, encodeName c, encodeName b, encodeName t, encodeName f]
  | .ble c b t f => projOp isNatBleTermIdx
      [world, encodeName Spec.natName, encodeName c, encodeName b, encodeName t, encodeName f]
  | .boolCond b t f condP => projOp isBoolCondTermIdx
      [world, encodeName Spec.natName, encodeName b, encodeName t, encodeName f, condP]
  | .boolBranch b t f rP brP => projOp isBoolBranchTermIdx
      [world, encodeName Spec.natName, encodeName b, encodeName t, encodeName f, rP, brP]
  | .natEager eagerP => projOp isNatEagerTermIdx
      [world, encodeName Spec.natName, eagerP]
  | .div c => projOp isNatDivTermIdx [world, encodeName Spec.natName, encodeName c]
  | .mod c => projOp isNatModTermIdx [world, encodeName Spec.natName, encodeName c]
  | .gcd c => projOp isNatGcdTermIdx [world, encodeName Spec.natName, encodeName c]
  | .log2 c => projOp isNatLog2TermIdx [world, encodeName Spec.natName, encodeName c]
  | .bitwise c b t f => projOp isNatBitwiseTermIdx
      [world, encodeName Spec.natName, encodeName b, encodeName t, encodeName f, encodeName c]
  | .land c => projOp isNatLandTermIdx [world, encodeName Spec.natName, encodeName c]
  | .lor c => projOp isNatLorTermIdx [world, encodeName Spec.natName, encodeName c]
  | .xor c => projOp isNatXorTermIdx [world, encodeName Spec.natName, encodeName c]
  | .shr c => projOp isNatShrTermIdx [world, encodeName Spec.natName, encodeName c]

/-- Target `isStrLit` MM0 claim preterm concluded by the per-file `0x0E` local string-literal
readiness certificate theorem (zero new world facts). -/
def strLitCertClaimTerm : Preterm :=
  projOp isStrLitTermIdx
    [world, encodeName Spec.stringName, encodeName Spec.stringOfListName,
     encodeName Spec.charName, encodeName Spec.charOfNatName,
     encodeName Spec.listName, encodeName Spec.listNilName,
     encodeName Spec.listConsName]

/-- Proof-relevant derivation tree for `Γ ⊢ a ≡ b : T` over `Spec.Expr` (`core + proj + natlit`). -/
inductive ProjDeriv where
  | bvar (i : Nat) (ty : Spec.Expr)
  | symm (a b T : Spec.Expr) (d : ProjDeriv)
  | trans (a b c T : Spec.Expr) (d1 d2 : ProjDeriv)
  | sortDF (l1 l2 : VLevel)
  | constDF (c : Lean.Name) (k : Nat) (ty : Spec.Expr) (ls1 ls2 : List VLevel)
  | appDF (f g a b A B : Spec.Expr) (df da : ProjDeriv)
  | lamDF (A A' b1 b2 B : Spec.Expr) (u : VLevel) (dA db : ProjDeriv)
  | forallEDF (A A' b1 b2 : Spec.Expr) (u v : VLevel) (dA db : ProjDeriv)
  | defeqDF (A B a b : Spec.Expr) (u : VLevel) (dAB dab : ProjDeriv)
  | beta (A b a B : Spec.Expr) (db da : ProjDeriv)
  | eta (A B f : Spec.Expr) (df : ProjDeriv)
  | proofIrrel (p h1 h2 : Spec.Expr) (dp dh1 dh2 : ProjDeriv)
  | equation (k : Nat) (lhs rhs ty : Spec.Expr) (ls : List VLevel)
  /-- `projEq`: the structure's sort is never `Prop` (`nz` for `r.lT.inst ls`). `dStructTy` types
  the structure type at `.sort (r.lT.inst ls)`, `dS` proves `s1 ≡ s2` at it, and `dFieldTy`
  types `fieldTy`, the domain of the literal final step, at `.sort fieldLvl`. -/
  | projEq (r : StructInfoRecord) (i : Nat) (ls : List VLevel)
      (params indices : List Spec.Expr) (s1 s2 : Spec.Expr)
      (fieldLvl : VLevel) (fieldTy finalBody : Spec.Expr)
      (dStructTy dS dFieldTy : ProjDeriv)
      (nz : NeverZeroStep)
  /-- `projEqProp`: as `projEq` for a structure that may be a proposition; `fieldProps` has one
  entry per field step before `i`: a proof that the step's domain is a proposition when the
  step's body depends on it, `none` otherwise; `fieldLvl ≈ 0`. -/
  | projEqProp (r : StructInfoRecord) (i : Nat) (ls : List VLevel)
      (params indices : List Spec.Expr) (s1 s2 : Spec.Expr)
      (fieldLvl : VLevel) (fieldTy finalBody : Spec.Expr)
      (dStructTy dS : ProjDeriv) (fieldProps : List (Option ProjDeriv)) (dFieldTy : ProjDeriv)
  /-- `projBeta`: `dParams` and `dFields` type each constructor argument at its domain along the
  constructor's declared type, walked literally. -/
  | projBeta (r : StructInfoRecord) (i : Nat) (ls : List VLevel)
      (params fields : List Spec.Expr) (val fieldTy : Spec.Expr)
      (dParams dFields : List ProjDeriv) (dProj dVal : ProjDeriv)
  | structEta (r : StructInfoRecord) (ls : List VLevel)
      (params : List Spec.Expr) (e : Spec.Expr)
      (dE dCtorApp : ProjDeriv)
  -- Compact binary `Nat` literal & self-certifying literal arithmetic leaves (`natlit.mm0`).
  | natLitRefl (n : Nat)
  | natLitZero
  | natLitSucc (k : Nat)
  | natAddEq (addN : Lean.Name) (a b : Nat)
  | natPred0 (predN : Lean.Name)
  | natPredSucc (predN : Lean.Name) (k : Nat)
  | natSubEq (subN : Lean.Name) (a b : Nat)
  | natMulEq (mulN : Lean.Name) (a b : Nat)
  | natPowEq (powN : Lean.Name) (a b : Nat)
  | natShlEq (shlN : Lean.Name) (a b : Nat)
  | natBeqEq (beqN boolN trueN falseN : Lean.Name) (a b : Nat)
  | natBleEq (bleN boolN trueN falseN : Lean.Name) (a b : Nat)
  -- Compact Unicode scalar string literal leaves (`strlit.mm0`).
  | strLitRefl (s : String)
  | strLitExpand (s : String)
  | strLitExpandDirect (strU : Nat) (strTy : Spec.Expr) (s : String) (dExp : ProjDeriv)
  -- Compact extended `Nat` arithmetic leaves (`natops.mm0`).
  | natDivEq (divN : Lean.Name) (a b : Nat)
  | natModEq (modN : Lean.Name) (a b : Nat)
  | natGcdEq (gcdN : Lean.Name) (a b : Nat)
  | natLog2Eq (log2N : Lean.Name) (a : Nat)
  | natLandEq (opN : Lean.Name) (a b : Nat)
  | natLorEq (opN : Lean.Name) (a b : Nat)
  | natXorEq (opN : Lean.Name) (a b : Nat)
  | natShrEq (shrN : Lean.Name) (a b : Nat)

/-- Open-equation certificate witness for proving an `isNat*` / `isBool*` local MM0 theorem (`0x0E`)
once per file via `mkNatAdd` .. `mkNatBle` / `mkBoolCond` .. `mkNatShr` (never licensed as a world axiom). -/
structure NatOpCert where
  key : NatOpCertKey
  depKey? : Option NatOpCertKey := none
  depKeys : List NatOpCertKey := []
  extraExprs : List Spec.Expr := []
  certVariant : Nat := 0
  dOpTy : ProjDeriv
  eqDerivs : List ProjDeriv
  worldFacts : List Preterm

/-- Emitted `0x0E` local MM0 theorem handle for a certified `isNat*` fact. -/
structure EmittedNatCert where
  key : NatOpCertKey
  ruleIdx : Nat
  worldBound : Nat
  depKeys : List NatOpCertKey := []
  worldFacts : List Preterm

/-- Self-certifying per-file witness for proving `isStrLit` once as a `0x0E` local MM0 theorem via
`mkStrLit` from `natInduct`, `has E String`, and the 7 closed `U = 0, Γ = []` constant typing
derivations (`Nat.zero`, `Nat.succ`, `Char`, `Char.ofNat`, `List.nil.{0}`, `List.cons.{0}`,
`String.ofList`). -/
structure StrLitCert where
  strU : Nat
  strTy : Spec.Expr
  dZero : ProjDeriv
  dSucc : ProjDeriv
  dChar : ProjDeriv
  dCharOfNat : ProjDeriv
  dNil : ProjDeriv
  dCons : ProjDeriv
  dOfList : ProjDeriv
  worldFacts : List Preterm

/-- Emitted `0x0E` local MM0 theorem handle for the per-file `isStrLit` certificate. -/
structure EmittedStrCert where
  ruleIdx : Nat
  worldBound : Nat
  worldFacts : List Preterm

end Mettapedia.Languages.MM0.LeanLogic.ProjDerive
