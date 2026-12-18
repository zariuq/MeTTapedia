module

public import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness
public import Mettapedia.Languages.MM0.LeanLogic.ReconBudget

/-!
# Bidirectional Derivation Reconstructor for `core + alpha + proj` (`Spec.Expr`)

Untrusted proof-relevant reconstructor over `Spec.Expr` producing `ProjDeriv` trees
for `core + proj` declarations (`thm`, safe non-mutual `def`/`opaque`, safe `axiom`) over an
admitted `ProjAdmittedEntry` history.

Search strategy (shared with `BoundedReconstruct` via `ReconBudget`):
- Per-declaration memoization of `inferType`, `whnfCore`, `whnf`, `ensureSort`, and `ensurePi`
  derivations keyed by `(context, term)`.
- Lean-kernel-style lazy-delta `isDefEq`: `whnfCore` first (beta spine, `proj` with full `whnf`
  on receiver, `projBeta`, indexed recursor `iota`), then `ReconBudget.decideLazyDelta`
  (same-head argument comparison before unfolding, then `DefHints` priority: `abbrev` > higher
  `regular` height > `opaque`), then structural / proof-irrelevance / eta / `structEta`.
- Single-type preservation along `whnfCore` and `whnf` reduction chains (no trailing `inferType`
  or redundant `conv` after reduction steps).
- Enforces `ProjGuardPolicy.strictNeverZero` via `buildNeverZero?` (`projEq`) and guarded
  `fstepFree` / `fstepProp` + `fieldLvl ≈ 0` (`projEqProp`), at the structure's sort pinned to
  its type former's declared sort (`r.lT.inst ls`).
- Walks a constructor's declared type literally (each step a product, as the record's literal
  telescope guarantees), for projections and for the argument typings of `projBeta`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ReconBudget

/-! ## Environment context with indexed hints and recursor equations -/

def splitApp (e : Spec.Expr) (acc : List Spec.Expr := []) : Spec.Expr × List Spec.Expr :=
  match e with
  | .app f a => splitApp f (a :: acc)
  | _ => (e, acc)

/-- Peel outer `.lam` binders, collecting domain types (outermost first). -/
def peelLams : Spec.Expr → List Spec.Expr × Spec.Expr
  | .lam A b =>
      let (doms, body) := peelLams b
      (A :: doms, body)
  | e => ([], e)

def countLeadingSpecLams : Spec.Expr → Nat
  | .lam _ b => countLeadingSpecLams b + 1
  | _ => 0

def countTrailingFieldBvarsSpec (args : List Spec.Expr) : Nat :=
  let rec go (expected : Nat) : List Spec.Expr → Nat
    | .bvar i :: rest => if i == expected then go (expected + 1) rest else expected
    | _ => expected
  go 0 args.reverse

structure ProjEnvCtx where
  U : Nat
  env : Spec.Env
  eqs : List Spec.Equation
  structs : List StructInfoRecord
  hintsMap : Std.HashMap Lean.Name DefHints
  iotaMap : Std.HashMap Lean.Name (List Spec.Equation)
  hist : List ProjAdmittedEntry := []
  litMode : LitMode := .unary natLitUnaryBound
  compactNatLit : Bool := false
  hasNatInduct : Bool := false
  allowNatOpReduce : Bool := true
  allowExtNatOps : Bool := false
  allowBrecShortcut : Bool := true
  certifying : List Lean.Name := []

def buildProjHintsMapWith {mode : LitMode} (decls : List (ArenaProjDeclM mode)) :
    Std.HashMap Lean.Name DefHints :=
  decls.foldl (fun m d =>
    match d with
    | .defn dfn => if dfn.isOpaque then m else m.insert dfn.name dfn.hints
    | _ => m) {}

abbrev buildProjHintsMap (decls : List ArenaProjDecl) : Std.HashMap Lean.Name DefHints :=
  buildProjHintsMapWith decls

def buildIotaMap (eqs : List Spec.Equation) : Std.HashMap Lean.Name (List Spec.Equation) :=
  let revMap := eqs.foldl (fun m df =>
    let (_, body) := peelLams df.lhs
    let (hd, _) := splitApp body
    match hd with
    | .const recNm _ =>
        let prev := m.getD recNm []
        m.insert recNm (df :: prev)
    | _ => m) ({} : Std.HashMap Lean.Name (List Spec.Equation))
  revMap.fold (fun m k v => m.insert k v.reverse) {}

def ProjEnvCtx.ofHistory (U : Nat) (hist : List ProjAdmittedEntry)
    (hintsMap : Std.HashMap Lean.Name DefHints := {})
    (litMode : LitMode := .unary natLitUnaryBound)
    (allowExtNatOps : Bool := false) : ProjEnvCtx :=
  let eqs := hist.flatMap ProjAdmittedEntry.equations
  let env := specEnvOfProjHistory hist
  let hasNat :=
    match env.lookup Spec.natName, env.lookup Spec.natZeroName, env.lookup Spec.natSuccName with
    | some ciN, some ciZ, some ciS =>
        isNatInductInfoB ciN && isNatZeroInfoB ciZ && isNatSuccInfoB ciS
    | _, _, _ => false
  { U := U
    env := env
    eqs := eqs
    structs := hist.flatMap ProjAdmittedEntry.structInfos
    hintsMap := hintsMap
    iotaMap := buildIotaMap eqs
    hist := hist
    litMode := litMode
    compactNatLit := litMode.allowsCompactNat
    hasNatInduct := hasNat
    allowExtNatOps := allowExtNatOps }

def ProjEnvCtx.lookupStruct? (ctx : ProjEnvCtx) (tn : Lean.Name) : Option StructInfoRecord :=
  ctx.structs.find? fun r => r.tn == tn

def ProjEnvCtx.lookupHints (ctx : ProjEnvCtx) (c : Lean.Name) : DefHints :=
  ctx.hintsMap.getD c (.regular 0)

def isLevelEquiv (U : Nat) (l1 l2 : VLevel) : Bool :=
  (Universe.prove U l1 l2).isSome

def levelsEquiv (U : Nat) : List VLevel → List VLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => isLevelEquiv U a b && levelsEquiv U as bs
  | _, _ => false

def ProjEnvCtx.deltaHeadInfo? (ctx : ProjEnvCtx) : Spec.Expr → Option (Lean.Name × DefHints)
  | .app f _ => ctx.deltaHeadInfo? f
  | .proj _ _ s => ctx.deltaHeadInfo? s
  | .const c ls =>
      match ctx.env.lookup c with
      | some (.defnInfo c' k _ _ .safe) =>
          if c' == c && ls.length == k && ls.all (levelWF ctx.U) then
            some (c, ctx.lookupHints c)
          else none
      | _ => none
  | _ => none

def ProjEnvCtx.isCtorOrAbbrevCtor (ctx : ProjEnvCtx) (e : Spec.Expr) : Bool :=
  match (splitApp e).1 with
  | .const c _ =>
      match ctx.env.lookup c with
      | some (.ctorInfo ..) => true
      | some (.defnInfo _ _ _ val .safe) =>
          match ctx.lookupHints c with
          | .abbrev_ =>
              match (splitApp (peelLams val).2).1 with
              | .const c2 _ =>
                  match ctx.env.lookup c2 with
                  | some (.ctorInfo ..) => true
                  | _ => false
              | _ => false
          | _ => false
      | _ => false
  | .lit (.natVal _) => ctx.compactNatLit && ctx.hasNatInduct
  | _ => false

def ProjEnvCtx.isNonRecRecursor (ctx : ProjEnvCtx) (recNm : Lean.Name) : Bool :=
  if (ctx.iotaMap.getD recNm []).isEmpty then false
  else match ctx.env.lookup recNm with
    | some (.recInfo _ _ _ (indNm :: _) _ _ _ _ _ _ _) =>
        match ctx.env.lookup indNm with
        | some (.inductInfo _ _ _ _ _ _ _ _ isRec _ _) => !isRec
        | _ => false
    | _ => false

def ProjEnvCtx.projParamOf (val : Spec.Expr) : Option Nat :=
  let (doms, body) := peelLams val
  let k := doms.length
  match body with
  | .proj _ _ (.bvar b) => if b < k then some (k - 1 - b) else none
  | _ => none

def ProjEnvCtx.extractMajorBVar (ctx : ProjEnvCtx) (e : Spec.Expr) : Option Nat :=
  match e with
  | .bvar b => some b
  | .proj _ _ (.bvar b) => some b
  | _ =>
      let (hd, args) := splitApp e
      match hd with
      | .const f _ =>
          match ctx.env.lookup f with
          | some (.defnInfo _ _ _ fVal .safe) =>
              match ProjEnvCtx.projParamOf fVal with
              | some fp =>
                  match args[fp]? with
                  | some (.bvar b) => some b
                  | _ => none
              | none => none
          | _ => none
      | _ => none

def ProjEnvCtx.nonRecMajorParam? (ctx : ProjEnvCtx) : Nat → Spec.Expr → Option Nat
  | 0, _ => none
  | depth + 1, val =>
      let (doms, body) := peelLams val
      let k := doms.length
      let (hd, bArgs) := splitApp body
      match hd with
      | .const h _ =>
          if ctx.isNonRecRecursor h then
            match ctx.env.lookup h with
            | some (.recInfo _ _ _ _ numParams numIndices numMotives numMinors _ _ _) =>
                let majorIdx := numParams + numMotives + numMinors + numIndices
                match bArgs[majorIdx]? >>= ctx.extractMajorBVar with
                | some b => if b < k then some (k - 1 - b) else none
                | none => none
            | _ => none
          else
            match ctx.env.lookup h with
            | some (.defnInfo _ _ _ hVal .safe) =>
                match ctx.nonRecMajorParam? depth hVal with
                | some subP =>
                    match bArgs[subP]? >>= ctx.extractMajorBVar with
                    | some b => if b < k then some (k - 1 - b) else none
                    | none => none
                | none => none
            | _ => none
      | _ => none

/-- True iff `e` is a fully-applied non-recursive case-split wrapper (e.g. `dite`, `ite`,
`Bool.casesOn`, `Decidable.casesOn`) whose traced major-premise argument (directly or through a
projection `abbrev` like `Decidable.decide`) is headed by a constructor or `abbrev`-constructor
(e.g. `Decidable.isTrue h`), so unfolding it reduces immediately to the selected branch without
expanding a higher-height recursive definition on the other side. -/
def ProjEnvCtx.isNonRecElimOnCtor (ctx : ProjEnvCtx) (e : Spec.Expr) : Bool :=
  let (hd, args) := splitApp e
  match hd with
  | .const c _ =>
      match ctx.env.lookup c with
      | some (.defnInfo _ _ _ val .safe) =>
          let (doms, _) := peelLams val
          if args.length ≥ doms.length then
            match ctx.nonRecMajorParam? 3 val with
            | some majorP =>
                match args[majorP]? with
                | some arg => ctx.isCtorOrAbbrevCtor arg
                | none => false
            | none => false
          else false
      | _ => false
  | _ => false

def ProjEnvCtx.sameConstArityLevels (ctx : ProjEnvCtx) (e1 e2 : Spec.Expr) : Bool :=
  let (hd1, args1) := splitApp e1
  let (hd2, args2) := splitApp e2
  match hd1, hd2 with
  | .const c1 ls1, .const c2 ls2 =>
      c1 == c2 && args1.length == args2.length && levelsEquiv ctx.U ls1 ls2
  | .proj tn1 i1 _, .proj tn2 i2 _ =>
      tn1 == tn2 && i1 == i2 && args1.length == args2.length
  | _, _ => false

def lookupCtx (Γ : List Spec.Expr) (i : Nat) : Option Spec.Expr :=
  (Γ[i]?).map fun ty => ty.liftN (i + 1) 0

def defeqIfNeeded (A B a b : Spec.Expr) (u : VLevel) (dAB dab : ProjDeriv) : ProjDeriv :=
  if A.eqB B then dab else .defeqDF A B a b u dAB dab

def defeqPiIfNeeded (T A B a b : Spec.Expr)
    (piConv? : Option (VLevel × ProjDeriv)) (dab : ProjDeriv) : ProjDeriv :=
  match piConv? with
  | none => dab
  | some (uPi, dPi) => defeqIfNeeded T (.forallE A B) a b uPi dPi dab

/-! ## Per-declaration `(context, term)` derivation cache -/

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

def hashSpecExpr (e : Spec.Expr) : UInt64 :=
  hashSpecExprFuel 12 59 e

def hashSpecExprList : List Spec.Expr → UInt64
  | [] => 61
  | e :: rest => mixHash (hashSpecExpr e) (hashSpecExprList rest)

def eqSpecExprList : List Spec.Expr → List Spec.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.eqB b && eqSpecExprList as bs
  | _, _ => false

structure ProjCacheKey where
  ctx : List Spec.Expr
  term : Spec.Expr

instance : BEq ProjCacheKey where
  beq a b := a.term.eqB b.term && eqSpecExprList a.ctx b.ctx

instance : Hashable ProjCacheKey where
  hash k := mixHash (hashSpecExpr k.term) (hashSpecExprList k.ctx)

structure ProjDefEqKey where
  ctx : List Spec.Expr
  lhs : Spec.Expr
  rhs : Spec.Expr
  ty : Spec.Expr

instance : BEq ProjDefEqKey where
  beq a b := a.lhs.eqB b.lhs && a.rhs.eqB b.rhs && a.ty.eqB b.ty && eqSpecExprList a.ctx b.ctx

instance : Hashable ProjDefEqKey where
  hash k :=
    mixHash (hashSpecExpr k.lhs)
      (mixHash (hashSpecExpr k.rhs) (mixHash (hashSpecExpr k.ty) (hashSpecExprList k.ctx)))

/-- Closed (`Γ = []`) lambda-wrapped definitional equality derivation `(λ ... => lhs) ≡ (λ ... => rhs) : piT`,
reused across declarations so `ProjSharedFacts` hoists it once as a `0x0E` local lemma. -/
structure ClosedLamEq where
  lamL : Spec.Expr
  lamR : Spec.Expr
  piT : Spec.Expr
  deriv : ProjDeriv

structure BrecLamKey where
  U : Nat
  u : VLevel
  isSucc : Bool

instance : BEq BrecLamKey where
  beq a b := a.U == b.U && a.isSucc == b.isSucc && a.u == b.u

instance : Hashable BrecLamKey where
  hash k := mixHash (hash k.U) (mixHash (hash k.isSucc) (hashVLevel k.u))

/-- Per-file store of self-certified `Nat` literal arithmetic operations (dependencies before
dependents; negative results cached as `none` so each constant is tested at most once per file),
plus closed parametric lambda lemmas for symbolic `Nat` ops and `Nat.brecOn`. -/
structure NatOpCertStore where
  byName : Std.HashMap Lean.Name (Option NatOpCertKey) := {}
  certs : Array NatOpCert := #[]
  certMap : Std.HashMap NatOpCertKey NatOpCert := {}
  symNatLams : Std.HashMap (Lean.Name × Nat) ClosedLamEq := {}
  brecLams : Std.HashMap BrecLamKey (Option ClosedLamEq) := {}
  strCert? : Option StrLitCert := none
  strCertFailedAtLen : Option Nat := none

def NatOpCertStore.insertCert (st : NatOpCertStore) (cert : NatOpCert) : NatOpCertStore :=
  let byName' := st.byName.insert cert.key.opName (some cert.key)
  if st.certMap.contains cert.key then
    { st with byName := byName' }
  else
    { st with
      byName := byName'
      certs := st.certs.push cert
      certMap := st.certMap.insert cert.key cert }

def NatOpCertStore.insertHelperCert (st : NatOpCertStore) (cert : NatOpCert) : NatOpCertStore :=
  if st.certMap.contains cert.key then st
  else
    { st with
      certs := st.certs.push cert
      certMap := st.certMap.insert cert.key cert }

def NatOpCertStore.insertReject (st : NatOpCertStore) (nm : Lean.Name) : NatOpCertStore :=
  { st with byName := st.byName.insert nm none }

/-- Pre-evaluation bit-length cap for compact binary `Nat` literal arithmetic results. -/
def maxNatLitResultBits : Nat := 4096

def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else n.log2 + 1

def natExpr : Spec.Expr := .const Spec.natName []
def natZeroExpr : Spec.Expr := .const Spec.natZeroName []
def natSuccExpr : Spec.Expr := .const Spec.natSuccName []
def strExpr : Spec.Expr := .const Spec.stringName []
def charExpr : Spec.Expr := .const Spec.charName []
def listCharExpr : Spec.Expr := Spec.listCharTy
def natApp2 (c a b : Spec.Expr) : Spec.Expr := .app (.app c a) b
def natBinTy (ret : Spec.Expr) : Spec.Expr := .forallE natExpr (.forallE natExpr ret)

def hashPretermWFAux : Preterm → Nat → UInt64 → Nat × UInt64
  | _, 0, acc => (0, mixHash acc 17)
  | .var i, budget + 1, acc => (budget, mixHash acc (mixHash 1 (hash i)))
  | .term t, budget + 1, acc => (budget, mixHash acc (mixHash 2 (hash t)))
  | .app fn arg, budget + 1, acc =>
      let argBudget := budget / 3 + 1
      let fnBudget := budget - argBudget
      let (remA, hArg) := hashPretermWFAux arg argBudget 13
      hashPretermWFAux fn (fnBudget + remA) (mixHash acc (mixHash 3 hArg))

structure HashedWF where
  h : UInt64
  term : Preterm

instance : BEq HashedWF where
  beq a b := a.h == b.h && a.term == b.term

instance : Hashable HashedWF where
  hash a := a.h

def mkHashedWF (t : Preterm) : HashedWF :=
  ⟨(hashPretermWFAux t 512 17).2, t⟩

structure WFVisitKey where
  h : UInt64
  depth : Nat
  lhs : Spec.Expr
  rhs : Spec.Expr
  ty : Spec.Expr

instance : BEq WFVisitKey where
  beq a b := a.h == b.h && a.depth == b.depth && a.lhs.eqB b.lhs && a.rhs.eqB b.rhs && a.ty.eqB b.ty

instance : Hashable WFVisitKey where
  hash k := k.h

def mkWFVisitKey (depth : Nat) (a b T : Spec.Expr) : WFVisitKey :=
  let h := mixHash (hash depth) (mixHash (hashSpecExpr a) (mixHash (hashSpecExpr b) (hashSpecExpr T)))
  ⟨h, depth, a, b, T⟩

structure WFCollectState where
  visited : Std.HashSet WFVisitKey := {}
  facts : Std.HashSet HashedWF := {}
  factsOrder : Array Preterm := #[]

abbrev WFCollectM := StateM WFCollectState

def recordWF (t : Preterm) : WFCollectM Unit :=
  modify fun st =>
    let ht := mkHashedWF t
    if st.facts.contains ht then st
    else { st with facts := st.facts.insert ht, factsOrder := st.factsOrder.push t }

def recordWFOpt (t? : Option Preterm) : WFCollectM Unit :=
  match t? with
  | some t => recordWF t
  | none => pure ()

def compoundDerivConcl? : ProjDeriv → Option (Spec.Expr × Spec.Expr × Spec.Expr)
  | .symm a b A _ => some (b, a, A)
  | .trans a _ c A _ _ => some (a, c, A)
  | .appDF f1 f2 a1 a2 _ B _ _ => some (.app f1 a1, .app f2 a2, B.inst a1)
  | .lamDF A1 A2 b1 b2 B _ _ _ => some (.lam A1 b1, .lam A2 b2, .forallE A1 B)
  | .forallEDF A1 A2 B1 B2 u1 u2 _ _ => some (.forallE A1 B1, .forallE A2 B2, .sort (.imax u1 u2))
  | .defeqDF _ B a b _ _ _ => some (a, b, B)
  | .beta A b a B _ _ => some (.app (.lam A b) a, b.inst a, B.inst a)
  | .eta A f B _ => some (.lam A (.app (f.liftN 1 0) (.bvar 0)), f, .forallE A B)
  | .proofIrrel P p1 p2 _ _ _ => some (p1, p2, P)
  | .projEq r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ => some (.proj r.tn i s1, .proj r.tn i s2, fieldTy)
  | .projEqProp r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ =>
      some (.proj r.tn i s1, .proj r.tn i s2, fieldTy)
  | .projBeta r i ls params fields val fieldTy _ _ _ _ =>
      some (.proj r.tn i ((Spec.Expr.const r.ctor ls).appN (params ++ fields)), val, fieldTy)
  | .structEta r _ _ e _ _ => some (e, e, .const r.tn [])
  | .strLitExpandDirect _ strTy s _ => some (.lit (.strVal s), .lit (.strVal s), strTy)
  | _ => none

mutual
partial def collectDerivWorldFactsDAG (mode : LitMode) (depth : Nat) (d : ProjDeriv) : WFCollectM Unit := do
  match d with
  | .bvar _ _ | .sortDF _ _ | .strLitRefl _ | .strLitExpand _ => pure ()
  | .constDF c k ty _ _ => recordWFOpt (projHasApartWith mode c k ty)
  | .equation k lhs rhs ty _ => recordWFOpt (projEquationApartWith mode k lhs rhs ty)
  | .natLitRefl _ | .natLitZero | .natLitSucc _ =>
      recordWF natLitNatInductApart
      recordWFOpt (projHasApartWith mode Spec.natZeroName 0 natExpr)
      recordWFOpt (projHasApartWith mode Spec.natSuccName 0 (.forallE natExpr natExpr))
  | .natAddEq _ _ _ | .natPred0 _ | .natPredSucc _ _
  | .natSubEq _ _ _ | .natMulEq _ _ _ | .natPowEq _ _ _ | .natShlEq _ _ _
  | .natBeqEq _ _ _ _ _ _ | .natBleEq _ _ _ _ _ _
  | .natDivEq _ _ _ | .natModEq _ _ _ | .natGcdEq _ _ _ | .natLog2Eq _ _
  | .natLandEq _ _ _ | .natLorEq _ _ _ | .natXorEq _ _ _ | .natShrEq _ _ _ =>
      recordWF natLitNatInductApart
  | _ =>
      if let some (a, b, T) := compoundDerivConcl? d then
        let vkey := mkWFVisitKey depth a b T
        let st ← get
        if st.visited.contains vkey then return ()
        set { st with visited := st.visited.insert vkey }
      match d with
      | .symm _ _ _ d1 => collectDerivWorldFactsDAG mode depth d1
      | .eta _ _ _ d1 => collectDerivWorldFactsDAG mode (depth + 1) d1
      | .trans _ _ _ _ d1 d2 | .appDF _ _ _ _ _ _ d1 d2 | .defeqDF _ _ _ _ _ d1 d2 =>
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
      | .lamDF _ _ _ _ _ _ d1 d2 | .forallEDF _ _ _ _ _ _ d1 d2 | .beta _ _ _ _ d1 d2 =>
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode (depth + 1) d2
      | .proofIrrel _ _ _ d1 d2 d3 =>
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
          collectDerivWorldFactsDAG mode depth d3
      | .projEq r _ _ _ _ _ _ _ _ _ d1 d2 d3 _ =>
          recordWFOpt (r.structInfoFactWith? mode)
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
          collectDerivWorldFactsDAG mode depth d3
      | .projEqProp r _ _ _ _ _ _ _ _ _ d1 d2 props d3 =>
          recordWFOpt (r.structInfoFactWith? mode)
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
          collectOptListWorldFactsDAG mode depth props
          collectDerivWorldFactsDAG mode depth d3
      | .projBeta r _ _ _ _ _ _ dParams dFields d1 d2 =>
          recordWFOpt (r.structInfoFactWith? mode)
          collectListWorldFactsDAG mode depth dParams
          collectListWorldFactsDAG mode depth dFields
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
      | .structEta r _ _ _ d1 d2 =>
          recordWFOpt r.structEtaInfoFact?
          collectDerivWorldFactsDAG mode depth d1
          collectDerivWorldFactsDAG mode depth d2
      | .strLitExpandDirect strU strTy _ dExp =>
          recordWFOpt (projHasApartWith mode Spec.stringName strU strTy)
          collectDerivWorldFactsDAG mode depth dExp
      | _ => pure ()

partial def collectListWorldFactsDAG (mode : LitMode) (depth : Nat) (ds : List ProjDeriv) :
    WFCollectM Unit := do
  for d in ds do
    collectDerivWorldFactsDAG mode depth d

partial def collectOptListWorldFactsDAG (mode : LitMode) (depth : Nat)
    (ods : List (Option ProjDeriv)) : WFCollectM Unit := do
  for od in ods do
    if let some d0 := od then
      collectDerivWorldFactsDAG mode depth d0
end

def collectDerivWorldFactsList (mode : LitMode) (derivs : List ProjDeriv)
    (seed : List Preterm := []) : List Preterm :=
  let runM : WFCollectM Unit := do
    for f in seed do recordWF f
    for d in derivs do collectDerivWorldFactsDAG mode 0 d
  (runM.run {}).2.factsOrder.toList

def dedupPreterms (xs : List Preterm) : List Preterm :=
  let (_, out) := xs.foldl (fun (seen, acc) t =>
    let ht := mkHashedWF t
    if seen.contains ht then (seen, acc) else (seen.insert ht, acc.push t))
    (({} : Std.HashSet HashedWF), #[])
  out.toList

/-- Filter `wfList` to only world facts directly referenced by `derivs` and (when
`needsNatInduct = true`) `natInduct`/`Nat.zero`/`Nat.succ`. Dependency certificates
(`depKeys`) are passed as single `isNat*`/`isBool*` hypotheses of the dependent `0x0E`
local theorem rather than duplicating their transitive world-fact lists, keeping every
certificate well below `maxDirectWorldHyps = 200`. -/
def pruneCertWorldFacts (mode : LitMode) (wfList : List Preterm)
    (_certStore : NatOpCertStore) (_depKeys : List NatOpCertKey)
    (derivs : List ProjDeriv) (needsNatInduct : Bool := true) : List Preterm :=
  let runM : WFCollectM Unit := do
    if needsNatInduct then
      recordWF natLitNatInductApart
      recordWFOpt (projHasApartWith mode Spec.natZeroName 0 natExpr)
      recordWFOpt (projHasApartWith mode Spec.natSuccName 0 (.forallE natExpr natExpr))
    for d in derivs do
      collectDerivWorldFactsDAG mode 0 d
  let (_, st) := runM.run {}
  let kept := wfList.filter (fun f => st.facts.contains (mkHashedWF f))
  dedupPreterms kept

/-- Extended Euclidean Bézout witness `(g, u, v, isLeft)` for `a > 0, b > 0`
(for checking the 4096-bit Bézout product bound before emitting `bGcdBezoutL/R`). -/
def extGcdBezoutCheck (a b : Nat) : Nat × Nat × Nat × Bool :=
  let rec go (r0 r1 : Nat) (s0 s1 t0 t1 : Int) : Nat × Int × Int :=
    if h : r1 = 0 then (r0, s0, t0)
    else
      let q : Int := Int.ofNat (r0 / r1)
      have : r0 % r1 < r1 := Nat.mod_lt r0 (Nat.pos_of_ne_zero h)
      go r1 (r0 % r1) s1 (s0 - q * s1) t1 (t0 - q * t1)
  termination_by r1
  let (g, s, t) := go a b 1 0 0 1
  if s > 0 && t ≤ 0 then (g, s.toNat, (-t).toNat, true)
  else (g, (-s).toNat, t.toNat, false)

/-- Replace exact occurrences of `target` (lifted by binder depth) with `.bvar (repIdx + depth)`. -/
def abstractSubExpr (target : Spec.Expr) (repIdx : Nat) : Spec.Expr → Spec.Expr :=
  let rec go (d : Nat) (e : Spec.Expr) : Spec.Expr :=
    if e.eqB (target.liftN d 0) then .bvar (repIdx + d)
    else match e with
      | .app f a => .app (go d f) (go d a)
      | .lam A b => .lam (go d A) (go (d + 1) b)
      | .forallE A B => .forallE (go d A) (go (d + 1) B)
      | .proj tn i s => .proj tn i (go d s)
      | _ => e
  go 0

/-- Replace occurrences of `target` with `rep` (both shifted under binders). -/
def replaceSubExpr (target rep : Spec.Expr) : Spec.Expr → Spec.Expr :=
  let rec go (d : Nat) (e : Spec.Expr) : Spec.Expr :=
    if e.eqB (target.liftN d 0) then rep.liftN d 0
    else match e with
      | .app f a => .app (go d f) (go d a)
      | .lam A b => .lam (go d A) (go (d + 1) b)
      | .forallE A B => .forallE (go d A) (go (d + 1) B)
      | .proj tn i s => .proj tn i (go d s)
      | _ => e
  go 0

/-- Inspect a `Bool.rec` application (`4` or `5` args) from `env` without hardcoding Bool names.
Returns `(recN, uLvl, boolN, ctor0, ctor1, motive, m0, m1, scrut, extra?)`. -/
def extractBoolRecApp? (env : Spec.Env) (e : Spec.Expr) :
    Option (Lean.Name × VLevel × Lean.Name × Lean.Name × Lean.Name ×
            Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr × Option Spec.Expr) :=
  let (hd, args) := splitApp e
  match hd, args with
  | .const recN [uLvl], [motive, m0, m1, scrut] =>
      match env.lookup recN with
      | some (.recInfo _ 1 _ [boolN] 0 0 1 2 [r0, r1] _ _) =>
          some (recN, uLvl, boolN, r0.ctor, r1.ctor, motive, m0, m1, scrut, none)
      | _ => none
  | .const recN [uLvl], [motive, m0, m1, scrut, extra] =>
      match env.lookup recN with
      | some (.recInfo _ 1 _ [boolN] 0 0 1 2 [r0, r1] _ _) =>
          some (recN, uLvl, boolN, r0.ctor, r1.ctor, motive, m0, m1, scrut, some extra)
      | _ => none
  | _, _ => none

/-- Build `condE` (`Bool → Nat → Nat → Nat`) from a `Bool.rec` application (direct `Bool.rec`
or `ite (b = true)` dependent `Bool.rec`), abstracting `scrut` as `#2`, true-branch as `#1`,
false-branch as `#0`. -/
def buildCondExprFromBoolRec (recN : Lean.Name) (uLvl : VLevel) (boolN : Lean.Name)
    (ctor0IsFalse : Bool) : Spec.Expr :=
  let boolE : Spec.Expr := .const boolN []
  let m0 := if ctor0IsFalse then .bvar 0 else .bvar 1
  let m1 := if ctor0IsFalse then .bvar 1 else .bvar 0
  .lam boolE (.lam natExpr (.lam natExpr
    (.app (.app (.app (.app (.const recN [uLvl]) (.lam boolE natExpr)) m0) m1) (.bvar 2))))

/-- Build `br` (`(P : Prop) → (b : Bool) → R b P → (R true P → Nat) → (R false P → Nat) → Nat`)
from `Bool.rec` and `R : Bool → Prop → Prop`. -/
def buildBranchExprFromBoolRec (recN : Lean.Name) (uLvl : VLevel)
    (boolN trueN falseN : Lean.Name) (R : Spec.Expr) (ctor0IsFalse : Bool) : Spec.Expr :=
  let boolE : Spec.Expr := .const boolN []
  let propE : Spec.Expr := .sort .zero
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let rTy := .app (.app R (.bvar 0)) (.bvar 1)
  let tTy := .forallE (.app (.app R trueE) (.bvar 2)) natExpr
  let eTy := .forallE (.app (.app R falseE) (.bvar 3)) natExpr
  -- Inside body: #4 = P, #3 = b, #2 = r, #1 = t, #0 = e
  let motive := .lam boolE (.forallE (.app (.app R (.bvar 0)) (.bvar 5)) natExpr)
  let m0 := if ctor0IsFalse then .bvar 0 else .bvar 1
  let m1 := if ctor0IsFalse then .bvar 1 else .bvar 0
  .lam propE (.lam boolE (.lam rTy (.lam tTy (.lam eTy
    (.app (.app (.app (.app (.app (.const recN [uLvl]) motive) m0) m1) (.bvar 3)) (.bvar 2))))))

/-- Extract `(R, P)` from a `dite`-style `Bool.rec` motive `fun (b : Bool) => R b P → Nat`. -/
def extractReflectsMotive? (motive : Spec.Expr) : Option (Spec.Expr × Spec.Expr) :=
  match motive with
  | .lam _ (.forallE (.app (.app R (.bvar 0)) pLifted) retTy) =>
      if retTy.eqB natExpr && !R.hasLooseBVar 0 && !pLifted.hasLooseBVar 0 then
        some (R.inst (.sort .zero), pLifted.inst (.sort .zero))
      else none
  | _ => none

/-- Extract `(ltP, relHead)` by stripping the last 2 arguments of `rel a b`. -/
def stripBinRelHead? : Spec.Expr → Option (Spec.Expr × Spec.Expr × Spec.Expr)
  | .app (.app head a) b => some (head, a, b)
  | _ => none

/-- Collect all constant names appearing in a `Spec.Expr` (for fast dependency discovery). -/
def collectExprConsts (e : Spec.Expr) : List Lean.Name :=
  let rec go (e : Spec.Expr) (acc : List Lean.Name) : List Lean.Name :=
    match e with
    | .const c _ => if acc.contains c then acc else c :: acc
    | .app f a => go a (go f acc)
    | .lam A b | .forallE A b => go b (go A acc)
    | .proj _ _ s => go s acc
    | _ => acc
  go e []

def natOneExpr : Spec.Expr := .app natSuccExpr natZeroExpr
def natTwoExpr : Spec.Expr := .app natSuccExpr natOneExpr

def mkAppList (fn : Spec.Expr) (args : List Spec.Expr) : Spec.Expr :=
  args.foldl .app fn

/-- True iff `e` contains any loose `.bvar i` with `i ≥ k`. -/
def hasLooseBVarGe (k : Nat) : Spec.Expr → Bool
  | .bvar i => i ≥ k
  | .app f a => hasLooseBVarGe k f || hasLooseBVarGe k a
  | .lam A b | .forallE A b => hasLooseBVarGe k A || hasLooseBVarGe (k + 1) b
  | .proj _ _ s => hasLooseBVarGe k s
  | _ => false

/-- Remap free de Bruijn indices according to `mapping`, returning `none` if any free bvar
is not listed in `mapping`. -/
def remapFreeBVars (mapping : List (Nat × Nat)) : Spec.Expr → Option Spec.Expr :=
  let rec go (d : Nat) : Spec.Expr → Option Spec.Expr
    | .bvar i =>
        if i < d then some (.bvar i)
        else match mapping.find? (fun p => p.1 == i - d) with
          | some (_, j) => some (.bvar (j + d))
          | none => none
    | .app f a => do return .app (← go d f) (← go d a)
    | .lam A b => do return .lam (← go d A) (← go (d + 1) b)
    | .forallE A B => do return .forallE (← go d A) (← go (d + 1) B)
    | .proj tn i s => do return .proj tn i (← go d s)
    | e => some e
  go 0

/-- Replace exact occurrences of either `target1` or `target2` (shifted by binder depth)
with `.bvar (repIdx + depth)`. -/
def abstractSubExpr2 (target1 target2 : Spec.Expr) (repIdx : Nat) : Spec.Expr → Spec.Expr :=
  let rec go (d : Nat) (e : Spec.Expr) : Spec.Expr :=
    if e.eqB (target1.liftN d 0) || e.eqB (target2.liftN d 0) then .bvar (repIdx + d)
    else match e with
      | .app f a => .app (go d f) (go d a)
      | .lam A b => .lam (go d A) (go (d + 1) b)
      | .forallE A B => .forallE (go d A) (go (d + 1) B)
      | .proj tn i s => .proj tn i (go d s)
      | _ => e
  go 0

/-- Substitute `#1 ↦ a` and `#0 ↦ b` simultaneously in an expression with only `#0, #1` free. -/
def substPair2 (e a b : Spec.Expr) : Spec.Expr :=
  (e.inst (b.liftN 1 0)).inst a

/-- Build a closed `condE : Bool → Nat → Nat → Nat` from a 4-arg direct `Bool.rec`,
abstracting `(bExpr, wBExpr)` to the first lambda argument using a fresh sentinel index so
existing free `#0` variables (e.g. `n : Nat`) can never collide with the abstracted `Bool`. -/
def buildCondExprFromAnyBoolRec? (recN : Lean.Name) (uLvl : VLevel) (boolN : Lean.Name)
    (ctor0IsFalse : Bool) (scrut bExpr wBExpr : Spec.Expr) : Option Spec.Expr :=
  let boolE : Spec.Expr := .const boolN []
  let sentinel : Nat := 9999
  let scrutRaw := abstractSubExpr2 bExpr wBExpr sentinel scrut
  match remapFreeBVars [(sentinel, 0)] scrutRaw with
  | none => none
  | some scrut0 =>
      let m0 := if ctor0IsFalse then .bvar 0 else .bvar 1
      let m1 := if ctor0IsFalse then .bvar 1 else .bvar 0
      some (.lam boolE (.lam natExpr (.lam natExpr
        (.app (.app (.app (.app (.const recN [uLvl]) (.lam boolE natExpr)) m0) m1)
          (scrut0.liftN 2 0)))))

/-- Build a closed `condE : Bool → Nat → Nat → Nat` from a 5-arg `ite`-style `Bool.rec`
whose branches are lambdas `m0 = .lam dom0 _`, `m1 = .lam dom1 _`, abstracting `(bExpr, wBExpr)`
via a fresh sentinel index. -/
def buildIteCondExpr? (recN : Lean.Name) (uLvl : VLevel) (boolN : Lean.Name)
    (ctor0IsFalse : Bool) (motive m0 m1 scrut extra bExpr wBExpr : Spec.Expr) :
    Option Spec.Expr :=
  let boolE : Spec.Expr := .const boolN []
  let sentinel : Nat := 9999
  match m0, m1 with
  | .lam dom0 _, .lam dom1 _ =>
      let mot0? := remapFreeBVars [(sentinel, 0)] (abstractSubExpr2 bExpr wBExpr sentinel motive)
      let d0? := remapFreeBVars [(sentinel, 0)] (abstractSubExpr2 bExpr wBExpr sentinel dom0)
      let d1? := remapFreeBVars [(sentinel, 0)] (abstractSubExpr2 bExpr wBExpr sentinel dom1)
      let scrut0? := remapFreeBVars [(sentinel, 0)] (abstractSubExpr2 bExpr wBExpr sentinel scrut)
      let extra0? := remapFreeBVars [(sentinel, 0)] (abstractSubExpr2 bExpr wBExpr sentinel extra)
      match mot0?, d0?, d1?, scrut0?, extra0? with
      | some mot0, some d0, some d1, some scrut0, some extra0 =>
          let b0 := if ctor0IsFalse then .lam (d0.liftN 2 0) (.bvar 1) else .lam (d0.liftN 2 0) (.bvar 2)
          let b1 := if ctor0IsFalse then .lam (d1.liftN 2 0) (.bvar 2) else .lam (d1.liftN 2 0) (.bvar 1)
          some (.lam boolE (.lam natExpr (.lam natExpr
            (.app (.app (.app (.app (.app (.const recN [uLvl]) (mot0.liftN 2 0)) b0) b1)
              (scrut0.liftN 2 0)) (extra0.liftN 2 0)))))
      | _, _, _, _, _ => none
  | _, _ => none

/-- Pure bounded β/ζ-reduction of syntactic `(.lam _ body) arg` and `letE` redexes inside `e`
(exposing recursive `Nat.rec` calls inside `WellFounded.Nat.fix`'s `ih` lambda). -/
def betaReducePure (fuel : Nat) (e : Spec.Expr) : Spec.Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
      match e with
      | .app f a =>
          let f' := betaReducePure fuel' f
          let a' := betaReducePure fuel' a
          match f' with
          | .lam _ body => betaReducePure fuel' (body.inst a')
          | _ => .app f' a'
      | .lam A b => .lam (betaReducePure fuel' A) (betaReducePure fuel' b)
      | .forallE A B => .forallE (betaReducePure fuel' A) (betaReducePure fuel' B)
      | .letE _ v b =>
          let v' := betaReducePure fuel' v
          betaReducePure fuel' (b.inst v')
      | .proj tn i s => .proj tn i (betaReducePure fuel' s)
      | _ => e

/-- Find the first subexpression whose head matches `isHead` with at least `minArgs` arguments,
returning `(lamDepth, head, args)` where `lamDepth` is the number of `.lam` binders crossed. -/
def findFirstAppWhereDepth (isHead : Spec.Expr → Bool) (minArgs : Nat) (e : Spec.Expr) :
    Option (Nat × Spec.Expr × List Spec.Expr) :=
  let rec go (d : Nat) (e : Spec.Expr) : Option (Nat × Spec.Expr × List Spec.Expr) :=
    let (hd, args) := splitApp e
    if isHead hd && args.length ≥ minArgs then some (d, hd, args)
    else match e with
      | .app f a =>
          match go d f with
          | some hit => some hit
          | none => go d a
      | .lam _ b => go (d + 1) b
      | _ => none
  go 0 e

/-- Inspect a `Nat.rec` application (`4`+ args) whose inductive is `Spec.natName`.
Returns `(recN, uLvl, motive, zCase, sCase, fuelArg, extraArgs)`. -/
def extractNatRecApp? (env : Spec.Env) (e : Spec.Expr) :
    Option (Lean.Name × VLevel × Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr × List Spec.Expr) :=
  let (hd, args) := splitApp e
  match hd, args with
  | .const recN [uLvl], motive :: zCase :: sCase :: fuelArg :: rest =>
      match env.lookup recN with
      | some (.recInfo _ 1 _ [natN] 0 0 1 2 [_, _] _ _) =>
          if natN == Spec.natName then some (recN, uLvl, motive, zCase, sCase, fuelArg, rest)
          else none
      | _ => none
  | _, _ => none

def isStdSymbolicNatOp (c : Lean.Name) : Bool :=
  c == `Nat.pred || c == `Nat.add || c == `Nat.sub || c == `Nat.mul || c == `Nat.ble || c == `Nat.beq

structure ProjCache where
  infer : Std.HashMap ProjCacheKey (Spec.Expr × ProjDeriv) := {}
  whnfCore : Std.HashMap ProjCacheKey (Spec.Expr × Spec.Expr × ProjDeriv) := {}
  whnf : Std.HashMap ProjCacheKey (Spec.Expr × Spec.Expr × ProjDeriv) := {}
  sort : Std.HashMap ProjCacheKey (VLevel × ProjDeriv) := {}
  pi : Std.HashMap ProjCacheKey (Spec.Expr × Spec.Expr × VLevel × ProjDeriv) := {}
  defEq : Std.HashMap ProjDefEqKey ProjDeriv := {}
  certStore : NatOpCertStore := {}
  /-- Records the first site where recursion-depth `fuel` hit 0 during this declaration's search,
  so if a speculative branch swallows the failure and falls back to `"terms are not definitionally
  equal"`, the top-level verdict still honestly reports `"search depth exhausted"`. -/
  depthExhausted? : Option String := none

/-- Typed decline error for projection reconstruction, sharing `ReconBudget.BudgetError`. -/
abbrev ProjDecline := BudgetError String

/-- Cache-bearing linearly-budgeted search monad for projection reconstruction. -/
abbrev ProjReconM := CachedBudgetM String ProjCache

/-- Record recursion-depth exhaustion in the persistent per-declaration cache (surviving
`tryCachedBranch` fallbacks) and fail the current branch. -/
def throwDepthExhausted {α : Type} (where_ : String) : ProjReconM α := do
  modifyReconCache fun c =>
    match c.depthExhausted? with
    | some _ => c
    | none => { c with depthExhausted? := some where_ }
  throw (.err s!"search depth exhausted in {where_}")

/-! ## Bounded AST size guards -/

/-- Bounded AST node count of a `Spec.Expr`, stopping as soon as it exceeds `limit`. -/
def specExprSizeCapped (limit : Nat) : Spec.Expr → Nat
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a | .lam f a | .forallE f a =>
      let sf := specExprSizeCapped limit f
      if sf > limit then limit + 1
      else sf + specExprSizeCapped (limit - sf) a + 1
  | .letE A v b =>
      let sA := specExprSizeCapped limit A
      if sA > limit then limit + 1
      else
        let sv := specExprSizeCapped (limit - sA) v
        if sA + sv > limit then limit + 1
        else sA + sv + specExprSizeCapped (limit - sA - sv) b + 1
  | .proj _ _ s =>
      let ss := specExprSizeCapped limit s
      if ss > limit then limit + 1 else ss + 1

/-- Bounded AST node count of `b.inst a` computed WITHOUT allocating `b.inst a`. -/
def specInstSizeCapped (limit argSize depth : Nat) : Spec.Expr → Nat
  | .bvar i => if i == depth then argSize else 1
  | .sort _ | .const _ _ | .lit _ => 1
  | .app f a =>
      let sf := specInstSizeCapped limit argSize depth f
      if sf > limit then limit + 1
      else sf + specInstSizeCapped (limit - sf) argSize depth a + 1
  | .lam A b | .forallE A b =>
      let sA := specInstSizeCapped limit argSize depth A
      if sA > limit then limit + 1
      else sA + specInstSizeCapped (limit - sA) argSize (depth + 1) b + 1
  | .letE A v b =>
      let sA := specInstSizeCapped limit argSize depth A
      if sA > limit then limit + 1
      else
        let sv := specInstSizeCapped (limit - sA) argSize depth v
        if sA + sv > limit then limit + 1
        else sA + sv + specInstSizeCapped (limit - sA - sv) argSize (depth + 1) b + 1
  | .proj _ _ s =>
      let ss := specInstSizeCapped limit argSize depth s
      if ss > limit then limit + 1 else ss + 1

def checkSpecExprSize (where_ : String) (e : Spec.Expr)
    (limit : Nat := defaultMaxExprNodes) : ProjReconM Unit := do
  if specExprSizeCapped limit e > limit then
    throw (.sizeBudgetExhausted s!"expression exceeds {limit} nodes in {where_}")

def checkSpecInstSize (where_ : String) (b a : Spec.Expr)
    (limit : Nat := defaultMaxExprNodes) : ProjReconM Unit := do
  let sa := specExprSizeCapped limit a
  if sa > limit || specInstSizeCapped limit sa 0 b > limit then
    throw (.sizeBudgetExhausted s!"instantiation exceeds {limit} nodes in {where_}")

/-- Convert a derivation `dab : Γ ⊢ a ≡ b : A` to type `B`, using a direct one-step `.sortDF`
whenever both `A` and `B` are `.sort _` (preventing infinite `Sort (succ ...)` towers). -/
def convertSortDirect? (U : Nat) (A B a b : Spec.Expr) (dab : ProjDeriv) : Option ProjDeriv :=
  if A.eqB B then some dab
  else match A, B with
    | .sort l1, .sort l2 =>
        if isLevelEquiv U l1 l2 then
          some (.defeqDF A B a b (.succ l1) (.sortDF l1 l2) dab)
        else none
    | _, _ => none

/-- Maximum free de Bruijn variable index `+ 1` occurring in `e` relative to `depth`,
capped at `cap` for fast early exit when all of `Γ` is needed. -/
def maxFreeBVarCapped (cap depth : Nat) : Spec.Expr → Nat
  | .bvar i => if i ≥ depth then min cap (i - depth + 1) else 0
  | .sort _ | .const _ _ | .lit _ => 0
  | .app f a =>
      let mf := maxFreeBVarCapped cap depth f
      if mf ≥ cap then cap else max mf (maxFreeBVarCapped cap depth a)
  | .lam A b | .forallE A b =>
      let mA := maxFreeBVarCapped cap depth A
      if mA ≥ cap then cap else max mA (maxFreeBVarCapped cap (depth + 1) b)
  | .letE A v b =>
      let mA := maxFreeBVarCapped cap depth A
      if mA ≥ cap then cap
      else
        let mV := max mA (maxFreeBVarCapped cap depth v)
        if mV ≥ cap then cap else max mV (maxFreeBVarCapped cap (depth + 1) b)
  | .proj _ _ s => maxFreeBVarCapped cap depth s

def closedPrefixLenAux (arr : Array Spec.Expr) (i p : Nat) : Nat :=
  if h : i < p ∧ i < arr.size then
    let m := maxFreeBVarCapped arr.size 0 arr[i]
    let need := if m == 0 then 0 else min arr.size (i + 1 + m)
    closedPrefixLenAux arr (i + 1) (max p need)
  else min p arr.size
termination_by arr.size - i

/-- Smallest prefix length `p ≥ initNeed` of `Γ` that is transitively closed under free bvar
dependencies of its own types: any `ProjDeriv` in `Γ.take p` is identically valid in `Γ` by
right-weakening (no index remapping needed). -/
def closedPrefixLen (Γ : List Spec.Expr) (initNeed : Nat) : Nat :=
  let arr := Γ.toArray
  closedPrefixLenAux arr 0 (min initNeed arr.size)

def trimCtx1 (Γ : List Spec.Expr) (e : Spec.Expr) : List Spec.Expr :=
  if Γ.isEmpty then Γ
  else
    let n := Γ.length
    let p0 := maxFreeBVarCapped n 0 e
    if p0 ≥ n then Γ
    else
      let p := closedPrefixLen Γ p0
      if p ≥ n then Γ else Γ.take p

def trimCtx3 (Γ : List Spec.Expr) (e1 e2 e3 : Spec.Expr) : List Spec.Expr :=
  if Γ.isEmpty then Γ
  else
    let n := Γ.length
    let p1 := maxFreeBVarCapped n 0 e1
    if p1 ≥ n then Γ
    else
      let p2 := max p1 (maxFreeBVarCapped n 0 e2)
      if p2 ≥ n then Γ
      else
        let p3 := max p2 (maxFreeBVarCapped n 0 e3)
        if p3 ≥ n then Γ
        else
          let p := closedPrefixLen Γ p3
          if p ≥ n then Γ else Γ.take p

/-- Run a `U = 0` certification check on a clean per-call derivation cache (so `U = 0` entries
never mix with `U > 0` cache entries), sharing ONLY `certStore` and the global linear step budget
capped by `localCap`. -/
def runCertSubM {α : Type} (localCap : Nat) (m : ProjReconM α) : ProjReconM (Option α) := do
  let (b, outerCache) ← get
  let localB := min b localCap
  let reserve := b - localB
  let subCache : ProjCache := { certStore := outerCache.certStore }
  let (res, (localRem, subCache')) := m.run (localB, subCache)
  set (reserve + localRem, { outerCache with certStore := subCache'.certStore })
  match res with
  | .ok v => pure (some v)
  | .error (.sizeBudgetExhausted r) =>
      if reserve > 0 && localRem == 0 && r.startsWith "step limit reached" then
        pure none
      else
        throw (.sizeBudgetExhausted r)
  | .error (.err _) => pure none

/-- Run an extended (`natops.mm0`) one-time per-file certification sub-computation with its own
strictly bounded step budget `localCap`, charging at most `4096` steps against the calling
declaration's budget so certifying `Nat.div`/`Nat.mod`/`Nat.gcd`/`Nat.bitwise` once never starves
a small theorem's default per-declaration budget. -/
def runExtCertSubM {α : Type} (localCap : Nat) (m : ProjReconM α) : ProjReconM (Option α) := do
  let (b, outerCache) ← get
  let subCache : ProjCache := { certStore := outerCache.certStore }
  let (res, (localRem, subCache')) := m.run (localCap, subCache)
  let used := localCap - localRem
  let charge := min b (min 4096 used)
  set (b - charge, { outerCache with certStore := subCache'.certStore })
  match res with
  | .ok v => pure (some v)
  | .error _ => pure none

/-- Check whether a constant `c` in `ctx.env` is a safe `uvars == 0` definition. -/
def ProjEnvCtx.isSafeZeroUDef (ctx : ProjEnvCtx) (c : Lean.Name) : Bool :=
  match ctx.env.lookup c with
  | some (.defnInfo c' 0 _ _ .safe) => c' == c
  | _ => false

/-- Check pre-evaluation bit-length cap (`maxNatLitResultBits = 4096`) and compute the result
expression and `ProjDeriv` leaf for a certified binary `Nat` operation applied to `(a, b)`. -/
def evalCertifiedNatBinOp (key : NatOpCertKey) (a b : Nat) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) :=
  match key with
  | .add opN => do
      if max (natBitLen a) (natBitLen b) + 1 > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal add result exceeds bit-length limit ({maxNatLitResultBits} bits)")
      pure (.lit (.natVal (a + b)), natExpr, .natAddEq opN a b)
  | .sub opN => do
      if natBitLen a > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal sub result exceeds bit-length limit ({maxNatLitResultBits} bits)")
      pure (.lit (.natVal (a - b)), natExpr, .natSubEq opN a b)
  | .mul opN => do
      if a == 0 || b == 0 then
        pure (.lit (.natVal 0), natExpr, .natMulEq opN a b)
      else if a.log2 + b.log2 ≥ maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal mul result exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        let r := a * b
        if natBitLen r > maxNatLitResultBits then
          throw (.sizeBudgetExhausted s!"Nat literal mul result exceeds bit-length limit ({maxNatLitResultBits} bits)")
        pure (.lit (.natVal r), natExpr, .natMulEq opN a b)
  | .pow opN => do
      if b == 0 then
        pure (.lit (.natVal 1), natExpr, .natPowEq opN a b)
      else if a == 0 then
        pure (.lit (.natVal 0), natExpr, .natPowEq opN a b)
      else if a == 1 then
        pure (.lit (.natVal 1), natExpr, .natPowEq opN a b)
      else if b > maxNatLitResultBits || b * a.log2 ≥ maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal pow result exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        let r := a ^ b
        if natBitLen r > maxNatLitResultBits then
          throw (.sizeBudgetExhausted s!"Nat literal pow result exceeds bit-length limit ({maxNatLitResultBits} bits)")
        pure (.lit (.natVal r), natExpr, .natPowEq opN a b)
  | .shl opN => do
      if a == 0 then
        pure (.lit (.natVal 0), natExpr, .natShlEq opN a b)
      else if b == 0 then
        pure (.lit (.natVal a), natExpr, .natShlEq opN a b)
      else if b > maxNatLitResultBits || natBitLen a + b > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal shiftLeft result exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        let r := a <<< b
        pure (.lit (.natVal r), natExpr, .natShlEq opN a b)
  | .beq opN boolN trueN falseN =>
      pure (.const (if a == b then trueN else falseN) [], .const boolN [],
        .natBeqEq opN boolN trueN falseN a b)
  | .ble opN boolN trueN falseN =>
      pure (.const (if a ≤ b then trueN else falseN) [], .const boolN [],
        .natBleEq opN boolN trueN falseN a b)
  | .div opN => do
      if b == 0 || a < b then
        pure (.lit (.natVal 0), natExpr, .natDivEq opN a b)
      else if natBitLen a > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal div operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (a / b)), natExpr, .natDivEq opN a b)
  | .mod opN => do
      if b == 0 || a < b then
        pure (.lit (.natVal a), natExpr, .natModEq opN a b)
      else if natBitLen a > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal mod operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (a % b)), natExpr, .natModEq opN a b)
  | .gcd opN => do
      if a == 0 then
        pure (.lit (.natVal b), natExpr, .natGcdEq opN 0 b)
      else if b == 0 then
        pure (.lit (.natVal a), natExpr, .natGcdEq opN a 0)
      else if max (natBitLen a) (natBitLen b) > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal gcd operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        let (g, u, v, _) := extGcdBezoutCheck a b
        if natBitLen (u * a) > maxNatLitResultBits || natBitLen (v * b) > maxNatLitResultBits then
          throw (.sizeBudgetExhausted s!"Nat literal gcd Bezout product exceeds bit-length limit ({maxNatLitResultBits} bits)")
        pure (.lit (.natVal g), natExpr, .natGcdEq opN a b)
  | .land opN => do
      if a == 0 || b == 0 then
        pure (.lit (.natVal 0), natExpr, .natLandEq opN a b)
      else if max (natBitLen a) (natBitLen b) > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal land operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (Nat.land a b)), natExpr, .natLandEq opN a b)
  | .lor opN => do
      if a == 0 then
        pure (.lit (.natVal b), natExpr, .natLorEq opN 0 b)
      else if b == 0 then
        pure (.lit (.natVal a), natExpr, .natLorEq opN a 0)
      else if max (natBitLen a) (natBitLen b) > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal lor operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (Nat.lor a b)), natExpr, .natLorEq opN a b)
  | .xor opN => do
      if a == 0 then
        pure (.lit (.natVal b), natExpr, .natXorEq opN 0 b)
      else if b == 0 then
        pure (.lit (.natVal a), natExpr, .natXorEq opN a 0)
      else if max (natBitLen a) (natBitLen b) > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal xor operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (Nat.xor a b)), natExpr, .natXorEq opN a b)
  | .shr opN => do
      if a == 0 then
        pure (.lit (.natVal 0), natExpr, .natShrEq opN 0 b)
      else if b == 0 then
        pure (.lit (.natVal a), natExpr, .natShrEq opN a 0)
      else if b > a.log2 then
        if natBitLen a > maxNatLitResultBits || natBitLen b > maxNatLitResultBits then
          throw (.sizeBudgetExhausted s!"Nat literal shiftRight operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
        pure (.lit (.natVal 0), natExpr, .natShrEq opN a b)
      else if max (natBitLen a) (natBitLen b) > maxNatLitResultBits then
        throw (.sizeBudgetExhausted s!"Nat literal shiftRight operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
      else
        pure (.lit (.natVal (Nat.shiftRight a b)), natExpr, .natShrEq opN a b)
  | _ => throw (.err "internal: non-binary NatOpCertKey passed to binary evaluator")

/-- Collect candidate safe `uvars == 0` unary (`Nat → Nat`), binary `Nat`-returning
(`Nat → Nat → Nat`), and binary comparison (`Nat → Nat → C`, `C ≠ Nat`) helper constants from
`citedRev` (closest dependencies first), skipping `Prop`/`Decidable`/higher-arity definitions. -/
def collectCertCands (c : Lean.Name) (citedRev : List ProjAdmittedEntry) :
    List Lean.Name × List Lean.Name × List Lean.Name :=
  let rec go (es : List ProjAdmittedEntry) (preds natBins cmpBins : Array Lean.Name) :
      List Lean.Name × List Lean.Name × List Lean.Name :=
    match es with
    | [] => (preds.toList, natBins.toList, cmpBins.toList)
    | entry :: rest =>
        let (preds', natBins', cmpBins') := entry.constInfos.foldl (fun (ps, nbs, cbs) ci =>
          match ci with
          | .defnInfo nm 0 cty _ .safe =>
              if nm != c then
                match cty with
                | .forallE _ (.forallE _ (.const r [])) =>
                    if r == Spec.natName then (ps, nbs.push nm, cbs)
                    else (ps, nbs, cbs.push nm)
                | .forallE _ (.const r []) =>
                    if r == Spec.natName then (ps.push nm, nbs, cbs)
                    else (ps, nbs, cbs)
                | .const _ [] => (ps.push nm, nbs.push nm, cbs.push nm)
                | _ => (ps, nbs, cbs)
              else (ps, nbs, cbs)
          | _ => (ps, nbs, cbs)) (preds, natBins, cmpBins)
        go rest preds' natBins' cmpBins'
  go citedRev #[] #[] #[]

def recordNatOpCert (cert : NatOpCert) : ProjReconM (Option NatOpCertKey) := do
  modifyReconCache fun ch => { ch with certStore := ch.certStore.insertCert cert }
  pure (some cert.key)

def recordNatOpReject (c : Lean.Name) : ProjReconM (Option NatOpCertKey) := do
  modifyReconCache fun ch => { ch with certStore := ch.certStore.insertReject c }
  pure none

def prioritizeCands (hints cands : List Lean.Name) : List Lean.Name :=
  let first := cands.filter (fun n => hints.contains n)
  let rest := cands.filter (fun n => !hints.contains n)
  first ++ rest

def allHistoryWorldFacts (ctx : ProjEnvCtx) : List Preterm :=
  ctx.hist.flatMap (ProjAdmittedEntry.factsWith ctx.litMode)

/-- Helper choosing bounded extended one-time certification budget (`runExtCertSubM`) when
`allowExtNatOps = true` and standard `runCertSubM` otherwise. -/
def runOptCertSubM {α : Type} (allowExt : Bool) (localCap : Nat) (m : ProjReconM α) :
    ProjReconM (Option α) :=
  if allowExt then runExtCertSubM localCap m else runCertSubM localCap m

/-- Callbacks into the core `mutual` reconstruction block so extended `Nat` op self-certifiers
live cleanly outside `mutual` without inflating Lean's mutual `PSum` termination measure. -/
structure ExtCertOps where
  whnf : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv)
  whnfCore : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv)
  unfoldDeltaHead : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv))
  isDefEq : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → Spec.Expr → Spec.Expr → ProjReconM ProjDeriv
  inferType : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → ProjReconM (Spec.Expr × ProjDeriv)
  ensurePiFast : ProjEnvCtx → Nat → List Spec.Expr → Spec.Expr → ProjReconM (Spec.Expr × Spec.Expr × Option (VLevel × ProjDeriv))
  tryCertifyNatOp : ProjEnvCtx → Nat → Lean.Name → ProjReconM (Option NatOpCertKey)

/-- Unfold `e0` step-by-step (up to `maxSteps` delta steps) looking for a `WellFounded.Nat.fix.go`-
style application `goCore fuelArg pairArg ltProof` whose ONE additional delta step reduces to
`Nat.rec mot zCase sCase fuelArg pairArg ltProof`. Keeping `goCore` un-unfolded prevents `dTopEq`
from unfolding `WellFounded.Nat.eager` / `Nat.rec` and shrinks `tGo` by >10x. Falls back to direct
`extractNatRecApp?` if `Nat.rec` is reached directly. -/
def extractFixGoOrNatRec? (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (Γ : List Spec.Expr) (e0 : Spec.Expr) (maxSteps : Nat := 8) :
    ProjReconM (Option (Lean.Name × Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr)) := do
  let rec loop (k : Nat) (cur : Spec.Expr) :
      ProjReconM (Option (Lean.Name × Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr × Spec.Expr)) := do
    let (w, _, _) ← ops.whnfCore subCtx fuel Γ cur
    if let some (natRecN, uLvl, mot, zCase, sCase, fuelArg, [pairArg, ltProof]) :=
        extractNatRecApp? subCtx.env w then
      let goCore := mkAppList (.const natRecN [uLvl]) [mot, zCase, sCase]
      return some (natRecN, goCore, mot, fuelArg, pairArg, ltProof)
    match k with
    | 0 => pure none
    | k' + 1 =>
        match ← ops.unfoldDeltaHead subCtx fuel Γ w with
        | none => pure none
        | some (next, _, _) =>
            let (wn, _, _) ← ops.whnfCore subCtx fuel Γ next
            if let some (natRecN, _, mot, _, _, _, [_, _]) := extractNatRecApp? subCtx.env wn then
              let (hdW, argsW) := splitApp w
              if argsW.length ≥ 3 then
                let n := argsW.length
                let goCore := mkAppList hdW (argsW.take (n - 3))
                let fuelArg := argsW[n - 3]!
                let pairArg := argsW[n - 2]!
                let ltProof := argsW[n - 1]!
                return some (natRecN, goCore, mot, fuelArg, pairArg, ltProof)
              else
                loop k' wn
            else
              loop k' wn
  loop maxSteps e0

/-- Self-certify `isBoolCond E Nat boolN trueN falseN condE` (`mkBoolCond`) at `U = 0`. -/
def certifyBoolCond (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (boolN trueN falseN : Lean.Name) (condE : Spec.Expr) :
    ProjReconM (Option NatOpCertKey) := do
  let some tCond := projExprApartWith subCtx.litMode condE | return none
  let key : NatOpCertKey := .boolCond boolN trueN falseN tCond
  let ch0 ← getReconCache
  if ch0.certStore.certMap.contains key then return some key
  let boolE : Spec.Expr := .const boolN []
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let condTy : Spec.Expr := .forallE boolE (.forallE natExpr (.forallE natExpr natExpr))
  let res? ← runExtCertSubM 65536 do
    let dT ← ops.isDefEq subCtx fuel [] trueE trueE boolE
    let dF ← ops.isDefEq subCtx fuel [] falseE falseE boolE
    let dTy ← ops.isDefEq subCtx fuel [] condE condE condTy
    let dTEq ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (.app (.app (.app condE trueE) (.bvar 1)) (.bvar 0)) (.bvar 1) natExpr
    let dFEq ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (.app (.app (.app condE falseE) (.bvar 1)) (.bvar 0)) (.bvar 0) natExpr
    pure (dT, dF, dTy, dTEq, dFEq)
  match res? with
  | none => pure none
  | some (dT, dF, dTy, dTEq, dFEq) =>
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore [] [dT, dF, dTy, dTEq, dFEq] false
      if wfs.length > maxDirectWorldHyps then return none
      let cert : NatOpCert := {
        key := key
        dOpTy := dTy
        eqDerivs := [dT, dF, dTEq, dFEq]
        extraExprs := [condE]
        worldFacts := wfs
      }
      modifyReconCache fun ch => { ch with certStore := ch.certStore.insertHelperCert cert }
      pure (some key)

/-- Self-certify `isBoolBranch E Nat boolN trueN falseN R br` (`mkBoolBranch`) at `U = 0`. -/
def certifyBoolBranch (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (boolN trueN falseN : Lean.Name) (R br : Spec.Expr) :
    ProjReconM (Option NatOpCertKey) := do
  let some tR := projExprApartWith subCtx.litMode R | return none
  let some tBr := projExprApartWith subCtx.litMode br | return none
  let key : NatOpCertKey := .boolBranch boolN trueN falseN tR tBr
  let ch0 ← getReconCache
  if ch0.certStore.certMap.contains key then return some key
  let boolE : Spec.Expr := .const boolN []
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let propE : Spec.Expr := .sort .zero
  let rTy : Spec.Expr := .forallE boolE (.forallE propE propE)
  let brTy : Spec.Expr :=
    .forallE propE (.forallE boolE
      (.forallE (.app (.app R (.bvar 0)) (.bvar 1))
        (.forallE (.forallE (.app (.app R trueE) (.bvar 2)) natExpr)
          (.forallE (.forallE (.app (.app R falseE) (.bvar 3)) natExpr) natExpr))))
  let rTrue0 := .app (.app R trueE) (.bvar 0)
  let rFalse0 := .app (.app R falseE) (.bvar 0)
  let rTrue1 := .app (.app R trueE) (.bvar 1)
  let rFalse2 := .app (.app R falseE) (.bvar 2)
  let ΓT : List Spec.Expr := [.forallE rFalse2 natExpr, .forallE rTrue1 natExpr, rTrue0, propE]
  let ΓF : List Spec.Expr := [.forallE rFalse2 natExpr, .forallE rTrue1 natExpr, rFalse0, propE]
  let res? ← runExtCertSubM 65536 do
    let dT ← ops.isDefEq subCtx fuel [] trueE trueE boolE
    let dF ← ops.isDefEq subCtx fuel [] falseE falseE boolE
    let dRTy ← ops.isDefEq subCtx fuel [] R R rTy
    let dBrTy ← ops.isDefEq subCtx fuel [] br br brTy
    let dTEq ← ops.isDefEq subCtx fuel ΓT
      (mkAppList br [.bvar 3, trueE, .bvar 2, .bvar 1, .bvar 0]) (.app (.bvar 1) (.bvar 2)) natExpr
    let dFEq ← ops.isDefEq subCtx fuel ΓF
      (mkAppList br [.bvar 3, falseE, .bvar 2, .bvar 1, .bvar 0]) (.app (.bvar 0) (.bvar 2)) natExpr
    pure (dT, dF, dRTy, dBrTy, dTEq, dFEq)
  match res? with
  | none => pure none
  | some (dT, dF, dRTy, dBrTy, dTEq, dFEq) =>
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore [] [dT, dF, dRTy, dBrTy, dTEq, dFEq] false
      if wfs.length > maxDirectWorldHyps then return none
      let cert : NatOpCert := {
        key := key
        dOpTy := dBrTy
        eqDerivs := [dT, dF, dRTy, dTEq, dFEq]
        extraExprs := [R, br]
        worldFacts := wfs
      }
      modifyReconCache fun ch => { ch with certStore := ch.certStore.insertHelperCert cert }
      pure (some key)

/-- Self-certify `isNatEager E Nat eagerE` via `mkNatEagerId` (variant 0) or
`mkNatEagerBeq` (variant 1, e.g. `WellFounded.Nat.eager`). -/
def certifyNatEager (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat) (eagerE : Spec.Expr)
    (beqInfo? : Option (NatOpCertKey × Lean.Name × Lean.Name × Lean.Name × Lean.Name)) :
    ProjReconM (Option NatOpCertKey) := do
  let some tEager := projExprApartWith subCtx.litMode eagerE | return none
  let key : NatOpCertKey := .natEager tEager
  let ch0 ← getReconCache
  if ch0.certStore.certMap.contains key then return some key
  let eagerTy : Spec.Expr := .forallE natExpr natExpr
  -- Try variant 0: `eagerE x ≡ x`
  let idRes? ← runExtCertSubM 32768 do
    let dTy ← ops.isDefEq subCtx fuel [] eagerE eagerE eagerTy
    let dEq ← ops.isDefEq subCtx fuel [natExpr] (.app eagerE (.bvar 0)) (.bvar 0) natExpr
    pure (dTy, dEq)
  match idRes? with
  | some (dTy, dEq) =>
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore [] [dTy, dEq] true
      if wfs.length > maxDirectWorldHyps then return none
      let cert : NatOpCert := {
        key := key
        dOpTy := dTy
        eqDerivs := [dEq]
        extraExprs := [eagerE]
        certVariant := 0
        worldFacts := wfs
      }
      modifyReconCache fun ch => { ch with certStore := ch.certStore.insertHelperCert cert }
      pure (some key)
  | none =>
      let some (kBeq, beqN, boolN, trueN, falseN) := beqInfo? | return none
      let bxx := natApp2 (.const beqN []) (.bvar 0) (.bvar 0)
      let cond? ← runExtCertSubM 65536 do
        let (w, _, _) ← ops.whnf subCtx fuel [natExpr] (.app eagerE (.bvar 0))
        let (wb, _, _) ← ops.whnf subCtx fuel [natExpr] bxx
        match extractBoolRecApp? subCtx.env w with
        | some (recN, uLvl, bN, ctor0, ctor1, mot, m0, m1, scrut, extra?) =>
            if bN != boolN || !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
              return none
            let c0F := ctor0 == falseN
            match extra? with
            | none => pure (buildCondExprFromAnyBoolRec? recN uLvl boolN c0F scrut bxx wb)
            | some extra => pure (buildIteCondExpr? recN uLvl boolN c0F mot m0 m1 scrut extra bxx wb)
        | none => pure none
      let some (some condE) := cond? | return none
      let some kCond ← certifyBoolCond ops subCtx fuel boolN trueN falseN condE | return none
      let beqRes? ← runExtCertSubM 65536 do
        let dTy ← ops.isDefEq subCtx fuel [] eagerE eagerE eagerTy
        let dEq ← ops.isDefEq subCtx fuel [natExpr]
          (.app eagerE (.bvar 0)) (.app (.app (.app condE bxx) (.bvar 0)) (.bvar 0)) natExpr
        pure (dTy, dEq)
      match beqRes? with
      | none => pure none
      | some (dTy, dEq) =>
          let ch1 ← getReconCache
          let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
            ch1.certStore [kBeq, kCond] [dTy, dEq] false
          if 2 + wfs.length > maxDirectWorldHyps then return none
          let cert : NatOpCert := {
            key := key
            depKeys := [kBeq, kCond]
            dOpTy := dTy
            eqDerivs := [dEq]
            extraExprs := [eagerE]
            certVariant := 1
            worldFacts := wfs
          }
          modifyReconCache fun ch => { ch with certStore := ch.certStore.insertHelperCert cert }
          pure (some key)

/-- Find the first candidate in `cands` certifying with a matching key under `pred`. -/
def findCertifiedCand (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat) (cands : List Lean.Name)
    (pred : NatOpCertKey → Bool) : ProjReconM (Option NatOpCertKey) :=
  match cands with
  | [] => pure none
  | nm :: rest => do
      match ← ops.tryCertifyNatOp subCtx fuel nm with
      | some k => if pred k then pure (some k) else findCertifiedCand ops subCtx fuel rest pred
      | none => findCertifiedCand ops subCtx fuel rest pred

/-- Try certifying `c` as `isNatShr` (`mkNatShr`) given `d0X : c x 0 ≡ x` and `natBinCands`. -/
def tryCertifyNatShr (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name)
    (dOpTy d0X : ProjDeriv) (natBinCands : List Lean.Name) :
    ProjReconM (Option NatOpCertKey) :=
  match natBinCands with
  | [] => pure none
  | depN :: rest => do
      match ← ops.tryCertifyNatOp subCtx fuel depN with
      | some (kDiv@(.div divN)) =>
          let dS? ← runExtCertSubM 131072 do
            ops.isDefEq subCtx fuel [natExpr, natExpr]
              (natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)))
              (natApp2 (.const divN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)) natTwoExpr)
              natExpr
          match dS? with
          | some dS =>
              let ch1 ← getReconCache
              let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
                ch1.certStore [kDiv] [dOpTy, d0X, dS] true
              if 1 + wfs.length > maxDirectWorldHyps then return none
              recordNatOpCert {
                key := .shr c
                depKeys := [kDiv]
                dOpTy := dOpTy
                eqDerivs := [d0X, dS]
                worldFacts := wfs
              }
          | none => tryCertifyNatShr ops subCtx fuel c dOpTy d0X rest
      | _ => tryCertifyNatShr ops subCtx fuel c dOpTy d0X rest

/-- Try certifying `c : Nat → Nat` as `isNatLog2` (`mkNatLog2`). -/
def tryCertifyNatLog2 (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name)
    (natBinCands cmpBinCands : List Lean.Name) : ProjReconM (Option NatOpCertKey) := do
  -- Fast cheap probe first so arbitrary user `Nat → Nat` functions fail in < 4k steps.
  let go? ← runExtCertSubM 4096 do
    let (wTop, _, _) ← ops.whnf subCtx fuel [natExpr] (.app (.const c []) (.bvar 0))
    let (hd, args) := splitApp wTop
    if args.length < 2 then return none
    match args.reverse with
    | .bvar 0 :: .bvar 0 :: restRev =>
        let go := mkAppList hd restRev.reverse
        if hasLooseBVarGe 0 go then return none
        return some go
    | _ => return none
  let some (some go) := go? | return none
  let probe? ← runExtCertSubM 32768 do
    let (wStep, _, _) ← ops.whnf subCtx fuel [natExpr, natExpr]
      (natApp2 go (.app natSuccExpr (.bvar 1)) (.bvar 0))
    match extractBoolRecApp? subCtx.env wStep with
    | some (recN, uLvl, boolN, ctor0, ctor1, mot, m0, m1, scrut, extra?) =>
        return some (recN, uLvl, boolN, ctor0, ctor1, mot, m0, m1, scrut, extra?)
    | none => return none
  let some (some (recN, uLvl, boolN, ctor0, ctor1, mot, m0, m1, scrut, extra?)) := probe?
    | return none
  let hints := collectExprConsts go ++ collectExprConsts m0 ++ collectExprConsts m1 ++ collectExprConsts scrut
  let some (kBle@(.ble bleN _ trueN falseN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands hints cmpBinCands)
      (fun k => match k with | .ble _ bN _ _ => bN == boolN | _ => false)
    | return none
  if !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
    return none
  let c0F := ctor0 == falseN
  let trueBr := if c0F then m1 else m0
  let divHints := collectExprConsts trueBr ++ collectExprConsts go
  let some (kDiv@(.div divN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands divHints natBinCands)
      (fun k => match k with | .div _ => true | _ => false)
    | return none
  let bExpr := natApp2 (.const bleN []) natTwoExpr (.bvar 0)
  let condE? ← runExtCertSubM 65536 do
    let (wb, _, _) ← ops.whnf subCtx fuel [natExpr, natExpr] bExpr
    match extra? with
    | none =>
        pure (buildCondExprFromAnyBoolRec? recN uLvl boolN c0F scrut bExpr wb |>.orElse
          fun _ => some (buildCondExprFromBoolRec recN uLvl boolN c0F))
    | some extra => pure (buildIteCondExpr? recN uLvl boolN c0F mot m0 m1 scrut extra bExpr wb)
  let some (some condE) := condE? | return none
  let some kCond ← certifyBoolCond ops subCtx fuel boolN trueN falseN condE | return none
  let eqs? ← runExtCertSubM 262144 do
    let dLogTy ← ops.isDefEq subCtx fuel [] (.const c []) (.const c []) (.forallE natExpr natExpr)
    let dGo ← ops.isDefEq subCtx fuel [] go go (natBinTy natExpr)
    let dLogEq ← ops.isDefEq subCtx fuel [natExpr]
      (.app (.const c []) (.bvar 0)) (natApp2 go (.bvar 0) (.bvar 0)) natExpr
    let dGo0 ← ops.isDefEq subCtx fuel [natExpr]
      (natApp2 go natZeroExpr (.bvar 0)) natZeroExpr natExpr
    let rhsGoS :=
      .app (.app (.app condE (natApp2 (.const bleN []) natTwoExpr (.bvar 0)))
        (.app natSuccExpr (natApp2 go (.bvar 1) (natApp2 (.const divN []) (.bvar 0) natTwoExpr))))
        natZeroExpr
    let dGoS ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (natApp2 go (.app natSuccExpr (.bvar 1)) (.bvar 0)) rhsGoS natExpr
    pure (dLogTy, dGo, dLogEq, dGo0, dGoS)
  match eqs? with
  | none => pure none
  | some (dLogTy, dGo, dLogEq, dGo0, dGoS) =>
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore [kDiv, kBle, kCond] [dLogTy, dGo, dLogEq, dGo0, dGoS] true
      if 3 + wfs.length > maxDirectWorldHyps then return none
      recordNatOpCert {
        key := .log2 c
        depKeys := [kDiv, kBle, kCond]
        dOpTy := dLogTy
        eqDerivs := [dGo, dLogEq, dGo0, dGoS]
        extraExprs := [condE, go]
        worldFacts := wfs
      }

/-- Try certifying `c : Nat → Nat → Nat` as `isNatDiv` (`isDiv = true`, `mkNatDiv`) or
`isNatMod` via `mkNatModCore` (`isDiv = false`, `certVariant = 0`). -/
def tryCertifyNatDivOrModCore (ops : ExtCertOps) (isDiv : Bool) (subCtx : ProjEnvCtx) (fuel : Nat)
    (c : Lean.Name) (dOpTy : ProjDeriv) (natBinCands cmpBinCands : List Lean.Name) :
    ProjReconM (Option NatOpCertKey) := do
  let top? ← runExtCertSubM 8192 do
    let (wTop, _, _) ← ops.whnf subCtx fuel [natExpr, natExpr] (natApp2 (.const c []) (.bvar 1) (.bvar 0))
    match extractBoolRecApp? subCtx.env wTop with
    | some (recN, uLvl, boolN, ctor0, ctor1, mot, m0, m1, scrut, some decProof) =>
        let some (R, _) := extractReflectsMotive? mot | return none
        if hasLooseBVarGe 0 R then return none
        let some decLtBody := remapFreeBVars [(0, 0)] decProof | return none
        let decLtR : Spec.Expr := .lam natExpr decLtBody
        return some (recN, uLvl, boolN, ctor0, ctor1, R, m0, m1, scrut, decLtR)
    | _ => return none
  let some (some (recN, uLvl, boolN, ctor0, ctor1, R, m0, m1, scrut, decLtR)) := top?
    | return none
  let cValHints := match subCtx.env.lookup c with
    | some (.defnInfo _ _ _ val _) => collectExprConsts val
    | _ => []
  let bleHints := cValHints ++ collectExprConsts scrut ++ collectExprConsts decLtR
  let some (kBle@(.ble bleN _ trueN falseN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands bleHints cmpBinCands)
      (fun k => match k with | .ble _ bN _ _ => bN == boolN | _ => false)
    | return none
  if !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
    return none
  let c0F := ctor0 == falseN
  let mTrue := if c0F then m1 else m0
  let .lam _ trueBody := mTrue | return none
  let (goHd, goArgs) := splitApp trueBody
  if goArgs.length < 5 then return none
  let go := mkAppList goHd (goArgs.take (goArgs.length - 5))
  if hasLooseBVarGe 0 go then return none
  let argLt := goArgs[goArgs.length - 1]!
  let some ltSuccBody := remapFreeBVars [(2, 0)] argLt | return none
  let ltSucc : Spec.Expr := .lam natExpr ltSuccBody
  -- Extract `ltP` from `go`'s 5th Pi binder type, then unfold `go y hy (succ f) x hf`.
  let goProbe? ← runExtCertSubM 262144 do
    let (goTy, _) ← ops.inferType subCtx fuel [] go
    let (_, b1, _) ← ops.ensurePiFast subCtx fuel [] goTy
    let (hyTy, b2, _) ← ops.ensurePiFast subCtx fuel [natExpr] b1
    let (_, b3, _) ← ops.ensurePiFast subCtx fuel [hyTy, natExpr] b2
    let (_, b4, _) ← ops.ensurePiFast subCtx fuel [natExpr, hyTy, natExpr] b3
    let (hfTyRaw, _, _) ← ops.ensurePiFast subCtx fuel [natExpr, natExpr, hyTy, natExpr] b4
    let some ltBody := remapFreeBVars [(0, 1), (1, 0)] hfTyRaw | return none
    let ltP : Spec.Expr := .lam natExpr (.lam natExpr ltBody)
    let trueE : Spec.Expr := .const trueN []
    let hyTyS := .app (.app R trueE) (natApp2 ltP natZeroExpr (.bvar 0))
    let hfTyS := natApp2 ltP (.bvar 0) (.app natSuccExpr (.bvar 1))
    let ΓGo : List Spec.Expr := [hfTyS, natExpr, natExpr, hyTyS, natExpr]
    let (wGo, _, _) ← ops.whnf subCtx fuel ΓGo
      (mkAppList go [.bvar 4, .bvar 3, .app natSuccExpr (.bvar 2), .bvar 1, .bvar 0])
    match extractBoolRecApp? subCtx.env wGo with
    | some (_, _, bN2, c2_0, c2_1, mot2, m2_0, m2_1, scrut2, some decProof2) =>
        if bN2 != boolN then return none
        let some (_, pYLeX) := extractReflectsMotive? mot2 | return none
        let some leBody := remapFreeBVars [(4, 1), (1, 0)] pYLeX | return none
        let leP : Spec.Expr := .lam natExpr (.lam natExpr leBody)
        let some decLeBody := remapFreeBVars [(4, 1), (1, 0)] decProof2 | return none
        let decLeR : Spec.Expr := .lam natExpr (.lam natExpr decLeBody)
        let m2True := if c2_0 == falseN && c2_1 == trueN then m2_1 else m2_0
        let .lam _ body2 := m2True | return none
        let recExpr :=
          if isDiv then
            let (_, bArgs) := splitApp body2
            if bArgs.length ≥ 2 then bArgs[bArgs.length - 2]!
            else if bArgs.length == 1 then bArgs[0]!
            else body2
          else body2
        let (_, rArgs) := splitApp recExpr
        if rArgs.isEmpty then return none
        let fuelProof := rArgs[rArgs.length - 1]!
        let hTyS := .app (.app R trueE) (natApp2 leP (.bvar 4) (.bvar 1))
        let fuelStep : Spec.Expr :=
          .lam natExpr (.lam hyTyS (.lam natExpr (.lam natExpr (.lam hfTyS (.lam hTyS fuelProof)))))
        if hasLooseBVarGe 0 fuelStep then return none
        return some (ltP, leP, decLeR, fuelStep, body2, scrut2)
    | _ => return none
  let some (some (ltP, leP, decLeR, fuelStep, body2, scrut2)) := goProbe? | return none
  let br := buildBranchExprFromBoolRec recN uLvl boolN trueN falseN R c0F
  let some kBr ← certifyBoolBranch ops subCtx fuel boolN trueN falseN R br | return none
  let bodyHints := collectExprConsts body2 ++ collectExprConsts fuelStep ++ collectExprConsts scrut2 ++ cValHints
  let pBins := prioritizeCands bodyHints natBinCands
  let some (kSub@(.sub subN)) ←
    findCertifiedCand ops subCtx fuel pBins (fun k => match k with | .sub _ => true | _ => false)
    | return none
  let addInfo? ←
    if isDiv then
      match ← findCertifiedCand ops subCtx fuel pBins (fun k => match k with | .add _ => true | _ => false) with
      | some (kAdd@(.add addN)) => pure (some (kAdd, addN))
      | _ => pure none
    else pure (some (kSub, subN))
  let some (kAdd, addN) := addInfo? | return none
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let propE : Spec.Expr := .sort .zero
  let relTy := natBinTy propE
  let decLtTy := .forallE natExpr (.app (.app R (natApp2 (.const bleN []) natOneExpr (.bvar 0))) (natApp2 ltP natZeroExpr (.bvar 0)))
  let decLeTy := .forallE natExpr (.forallE natExpr (.app (.app R (natApp2 (.const bleN []) (.bvar 1) (.bvar 0))) (natApp2 leP (.bvar 1) (.bvar 0))))
  let ltSuccTy := .forallE natExpr (natApp2 ltP (.bvar 0) (.app natSuccExpr (.bvar 0)))
  let hyTy := .app (.app R trueE) (natApp2 ltP natZeroExpr (.bvar 0))
  let hfTy := natApp2 ltP (.bvar 0) (.app natSuccExpr (.bvar 1))
  let hTy := .app (.app R trueE) (natApp2 leP (.bvar 4) (.bvar 1))
  let fuelStepTy :=
    .forallE natExpr (.forallE hyTy (.forallE natExpr (.forallE natExpr (.forallE hfTy (.forallE hTy
      (natApp2 ltP (natApp2 (.const subN []) (.bvar 2) (.bvar 5)) (.bvar 3)))))))
  let goTySpec :=
    .forallE natExpr (.forallE hyTy (.forallE natExpr (.forallE natExpr
      (.forallE (natApp2 ltP (.bvar 0) (.bvar 1)) natExpr))))
  let ΓGo : List Spec.Expr := [hfTy, natExpr, natExpr, hyTy, natExpr]
  let eqs? ← runExtCertSubM 524288 do
    let dLt ← ops.isDefEq subCtx fuel [] ltP ltP relTy
    let dLe ← ops.isDefEq subCtx fuel [] leP leP relTy
    let dDLt ← ops.isDefEq subCtx fuel [] decLtR decLtR decLtTy
    let dDLe ← ops.isDefEq subCtx fuel [] decLeR decLeR decLeTy
    let dLS ← ops.isDefEq subCtx fuel [] ltSucc ltSucc ltSuccTy
    let dFS ← ops.isDefEq subCtx fuel [] fuelStep fuelStep fuelStepTy
    let dGo ← ops.isDefEq subCtx fuel [] go go goTySpec
    let topElse := if isDiv then natZeroExpr else .bvar 2
    let topRhs := mkAppList br [
      natApp2 ltP natZeroExpr (.bvar 0),
      natApp2 (.const bleN []) natOneExpr (.bvar 0),
      .app decLtR (.bvar 0),
      .lam (.app (.app R trueE) (natApp2 ltP natZeroExpr (.bvar 0)))
        (mkAppList go [.bvar 1, .bvar 0, .app natSuccExpr (.bvar 2), .bvar 2, .app ltSucc (.bvar 2)]),
      .lam (.app (.app R falseE) (natApp2 ltP natZeroExpr (.bvar 0))) topElse]
    let dTopEq ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (natApp2 (.const c []) (.bvar 1) (.bvar 0)) topRhs natExpr
    let recCall := mkAppList go [
      .bvar 5, .bvar 4, .bvar 3,
      natApp2 (.const subN []) (.bvar 2) (.bvar 5),
      mkAppList fuelStep [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]]
    let stepThen := if isDiv then natApp2 (.const addN []) recCall natOneExpr else recCall
    let stepElse := if isDiv then natZeroExpr else .bvar 2
    let goRhs := mkAppList br [
      natApp2 leP (.bvar 4) (.bvar 1),
      natApp2 (.const bleN []) (.bvar 4) (.bvar 1),
      natApp2 decLeR (.bvar 4) (.bvar 1),
      .lam (.app (.app R trueE) (natApp2 leP (.bvar 4) (.bvar 1))) stepThen,
      .lam (.app (.app R falseE) (natApp2 leP (.bvar 4) (.bvar 1))) stepElse]
    let dGoEq ← ops.isDefEq subCtx fuel ΓGo
      (mkAppList go [.bvar 4, .bvar 3, .app natSuccExpr (.bvar 2), .bvar 1, .bvar 0]) goRhs natExpr
    pure (dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dTopEq, dGoEq)
  match eqs? with
  | none => pure none
  | some (dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dTopEq, dGoEq) =>
      let depKeys := if isDiv then [kAdd, kSub, kBle, kBr] else [kSub, kBle, kBr]
      let eqDerivs := [dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dTopEq, dGoEq]
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore depKeys (dOpTy :: eqDerivs) true
      if depKeys.length + wfs.length > maxDirectWorldHyps then return none
      recordNatOpCert {
        key := if isDiv then .div c else .mod c
        depKeys := depKeys
        dOpTy := dOpTy
        eqDerivs := eqDerivs
        extraExprs := [R, br, ltP, leP, decLtR, decLeR, ltSucc, fuelStep, go]
        certVariant := 0
        worldFacts := wfs
      }

/-- Try certifying `c : Nat → Nat → Nat` as `isNatMod` via `mkNatModWrap` (`certVariant = 1`). -/
def tryCertifyNatModWrap (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (c : Lean.Name) (dOpTy : ProjDeriv) (natBinCands cmpBinCands : List Lean.Name) :
    ProjReconM (Option NatOpCertKey) := do
  let dMod0? ← runExtCertSubM 4096 do
    ops.isDefEq subCtx fuel [natExpr] (natApp2 (.const c []) natZeroExpr (.bvar 0)) natZeroExpr natExpr
  let some dMod0 := dMod0? | return none
  let sx : Spec.Expr := .app natSuccExpr (.bvar 1)
  let probe? ← runExtCertSubM 8192 do
    let (wS, _, _) ← ops.whnf subCtx fuel [natExpr, natExpr] (natApp2 (.const c []) sx (.bvar 0))
    match extractBoolRecApp? subCtx.env wS with
    | some (recN, uLvl, boolN, ctor0, ctor1, mot, m0, m1, scrut, some decProof) =>
        let some (R, pYLeSx) := extractReflectsMotive? mot | return none
        if hasLooseBVarGe 0 R then return none
        let pTmp := abstractSubExpr sx 99 pYLeSx
        let dTmp := abstractSubExpr sx 99 decProof
        let some leBody := remapFreeBVars [(0, 1), (99, 0)] pTmp | return none
        let some decLeBody := remapFreeBVars [(0, 1), (99, 0)] dTmp | return none
        return some (recN, uLvl, boolN, ctor0, ctor1, R, .lam natExpr (.lam natExpr leBody),
          .lam natExpr (.lam natExpr decLeBody), m0, m1, scrut)
    | _ => return none
  let some (some (recN, uLvl, boolN, ctor0, ctor1, R, leP, decLeR, m0, m1, scrut)) := probe?
    | return none
  let cValHints := match subCtx.env.lookup c with
    | some (.defnInfo _ _ _ val _) => collectExprConsts val
    | _ => []
  let bleHints := cValHints ++ collectExprConsts scrut ++ collectExprConsts decLeR
  let some (kBle@(.ble bleN _ trueN falseN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands bleHints cmpBinCands)
      (fun k => match k with | .ble _ bN _ _ => bN == boolN | _ => false)
    | return none
  if !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
    return none
  let c0F := ctor0 == falseN
  let mTrue := if c0F then m1 else m0
  let .lam _ trueBody := mTrue | return none
  let coreHints := collectExprConsts trueBody ++ cValHints
  let some (kCore@(.mod modCoreN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands coreHints natBinCands)
      (fun k => match k with | .mod _ => true | _ => false)
    | return none
  let br := buildBranchExprFromBoolRec recN uLvl boolN trueN falseN R c0F
  let some kBr ← certifyBoolBranch ops subCtx fuel boolN trueN falseN R br | return none
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let propE : Spec.Expr := .sort .zero
  let decLeTy := .forallE natExpr (.forallE natExpr
    (.app (.app R (natApp2 (.const bleN []) (.bvar 1) (.bvar 0))) (natApp2 leP (.bvar 1) (.bvar 0))))
  let eqs? ← runExtCertSubM 262144 do
    let dLe ← ops.isDefEq subCtx fuel [] leP leP (natBinTy propE)
    let dDLe ← ops.isDefEq subCtx fuel [] decLeR decLeR decLeTy
    let sx1 : Spec.Expr := .app natSuccExpr (.bvar 2)
    let rhsS := mkAppList br [
      natApp2 leP (.bvar 0) sx,
      natApp2 (.const bleN []) (.bvar 0) sx,
      natApp2 decLeR (.bvar 0) sx,
      .lam (.app (.app R trueE) (natApp2 leP (.bvar 0) sx)) (natApp2 (.const modCoreN []) sx1 (.bvar 1)),
      .lam (.app (.app R falseE) (natApp2 leP (.bvar 0) sx)) sx1]
    let dModS ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (natApp2 (.const c []) sx (.bvar 0)) rhsS natExpr
    pure (dLe, dDLe, dModS)
  match eqs? with
  | none => pure none
  | some (dLe, dDLe, dModS) =>
      let depKeys := [kBle, kBr, kCore]
      let eqDerivs := [dLe, dDLe, dMod0, dModS]
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore depKeys (dOpTy :: eqDerivs) true
      if depKeys.length + wfs.length > maxDirectWorldHyps then return none
      recordNatOpCert {
        key := .mod c
        depKeys := depKeys
        dOpTy := dOpTy
        eqDerivs := eqDerivs
        extraExprs := [R, br, leP, decLeR]
        certVariant := 1
        worldFacts := wfs
      }

/-- Match an `eagerE` candidate for `mkNatGcd` (`isGcd = true`) or `mkNatBitwise` (`isGcd = false`). -/
def tryMatchEagerCand (ops : ExtCertOps) (isGcd : Bool) (subCtx : ProjEnvCtx) (fuel : Nat)
    (c addN : Lean.Name) (ltP ltSucc go : Spec.Expr) (ΓTop : List Spec.Expr)
    (beqInfo : NatOpCertKey × Lean.Name × Lean.Name × Lean.Name × Lean.Name)
    (cands : List Spec.Expr) :
    ProjReconM (Option (NatOpCertKey × Spec.Expr × ProjDeriv × ProjDeriv)) :=
  match cands with
  | [] => pure none
  | eCand :: rest => do
      match ← certifyNatEager ops subCtx fuel eCand (some beqInfo) with
      | some kEag =>
          let fuelInit1 := .app eCand (natApp2 (.const addN []) (.bvar 1) natOneExpr)
          let lsTy := .forallE natExpr (.forallE natExpr (natApp2 ltP (.bvar 1) fuelInit1))
          let chk? ← runExtCertSubM 131072 do
            let dLS ← ops.isDefEq subCtx fuel [] ltSucc ltSucc lsTy
            let dTopEq ←
              if isGcd then
                ops.isDefEq subCtx fuel ΓTop
                  (natApp2 (.const c []) (.bvar 1) (.bvar 0))
                  (mkAppList go [fuelInit1, .bvar 1, .bvar 0, natApp2 ltSucc (.bvar 1) (.bvar 0)])
                  natExpr
              else
                ops.isDefEq subCtx fuel ΓTop
                  (.app (.app (.app (.const c []) (.bvar 2)) (.bvar 1)) (.bvar 0))
                  (mkAppList go [.bvar 2, fuelInit1, .bvar 1, .bvar 0, natApp2 ltSucc (.bvar 1) (.bvar 0)])
                  natExpr
            pure (dLS, dTopEq)
          match chk? with
          | some (dLS, dTopEq) => pure (some (kEag, eCand, dLS, dTopEq))
          | none => tryMatchEagerCand ops isGcd subCtx fuel c addN ltP ltSucc go ΓTop beqInfo rest
      | none => tryMatchEagerCand ops isGcd subCtx fuel c addN ltP ltSucc go ΓTop beqInfo rest

/-- Try certifying `c : Nat → Nat → Nat` as `isNatGcd` (`mkNatGcd`). -/
def tryCertifyNatGcd (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (c : Lean.Name) (dOpTy : ProjDeriv) (predCands natBinCands cmpBinCands : List Lean.Name) :
    ProjReconM (Option NatOpCertKey) := do
  let fix? ← runExtCertSubM 32768 do
    extractFixGoOrNatRec? ops subCtx fuel [natExpr, natExpr] (natApp2 (.const c []) (.bvar 1) (.bvar 0))
  let some (some (_, goCore, mot, fuelArg, pairArg, ltProof)) := fix? | return none
  if hasLooseBVarGe 0 goCore || hasLooseBVarGe 0 mot then
    return none
  let .lam _ (.forallE _ (.forallE ltBody _)) := mot | return none
  let pairOf (a b : Spec.Expr) := substPair2 pairArg a b
  let ltP : Spec.Expr := .lam natExpr (.lam natExpr (ltBody.inst (pairOf (.bvar 1) natZeroExpr)))
  if hasLooseBVarGe 0 ltP then return none
  let ltSucc : Spec.Expr := .lam natExpr (.lam natExpr ltProof)
  if hasLooseBVarGe 0 ltSucc then return none
  let go : Spec.Expr :=
    .lam natExpr (.lam natExpr (.lam natExpr (.lam (natApp2 ltP (.bvar 1) (.bvar 2))
      (mkAppList goCore [.bvar 3, pairOf (.bvar 2) (.bvar 1), .bvar 0]))))
  let top? ← runExtCertSubM 131072 do
    let hfTyS := natApp2 ltP (.bvar 1) (.app natSuccExpr (.bvar 2))
    let ΓGo : List Spec.Expr := [hfTyS, natExpr, natExpr, natExpr]
    let (wGo, _, _) ← ops.whnf subCtx fuel ΓGo
      (mkAppList go [.app natSuccExpr (.bvar 3), .bvar 2, .bvar 1, .bvar 0])
    match extractBoolRecApp? subCtx.env wGo with
    | some (bRecN, bULvl, boolN, ctor0, ctor1, bMot, m0, m1, scrut, some decProof) =>
        let some (R, pMEq0) := extractReflectsMotive? bMot | return none
        if hasLooseBVarGe 0 R then return none
        let pTmp := abstractSubExpr natZeroExpr 99 pMEq0
        let some eqBody := remapFreeBVars [(2, 1), (99, 0)] pTmp | return none
        let eqP : Spec.Expr := .lam natExpr (.lam natExpr eqBody)
        let some decEqBody := remapFreeBVars [(2, 0)] decProof | return none
        let decEqR : Spec.Expr := .lam natExpr decEqBody
        return some (bRecN, bULvl, boolN, ctor0, ctor1, R, eqP, decEqR, m0, m1, scrut)
    | _ => return none
  let some (some (bRecN, bULvl, boolN, ctor0, ctor1, R, eqP, decEqR, m0, m1, scrut)) := top?
    | return none
  let hints := collectExprConsts go ++ collectExprConsts m0 ++ collectExprConsts m1 ++
    collectExprConsts scrut ++ collectExprConsts fuelArg
  let some (kBeq@(.beq beqN _ trueN falseN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands hints cmpBinCands)
      (fun k => match k with | .beq _ bN _ _ => bN == boolN | _ => false)
    | return none
  if !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
    return none
  let c0F := ctor0 == falseN
  let mFalse := if c0F then m0 else m1
  let .lam _ falseBodyRaw := mFalse | return none
  let falseBody := betaReducePure 16 falseBodyRaw
  let (_, fArgs) := splitApp falseBody
  if fArgs.isEmpty then return none
  let fuelProof := fArgs[fArgs.length - 1]!
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let hfTyS := natApp2 ltP (.bvar 1) (.app natSuccExpr (.bvar 2))
  let hFalseTy := .app (.app R falseE) (natApp2 eqP (.bvar 2) natZeroExpr)
  let fuelStep : Spec.Expr :=
    .lam natExpr (.lam natExpr (.lam natExpr (.lam hfTyS (.lam hFalseTy fuelProof))))
  if hasLooseBVarGe 0 fuelStep then return none
  let pBins := prioritizeCands hints natBinCands
  let some (kAdd@(.add addN)) ←
    findCertifiedCand ops subCtx fuel pBins (fun k => match k with | .add _ => true | _ => false)
    | return none
  let modHints := collectExprConsts falseBody ++ hints
  let some (kMod@(.mod modN)) ←
    findCertifiedCand ops subCtx fuel (prioritizeCands modHints natBinCands)
      (fun k => match k with | .mod _ => true | _ => false)
    | return none
  let br := buildBranchExprFromBoolRec bRecN bULvl boolN trueN falseN R c0F
  let some kBr ← certifyBoolBranch ops subCtx fuel boolN trueN falseN R br | return none
  let eagerCands : List Spec.Expr :=
    (prioritizeCands (collectExprConsts fuelArg ++ hints) predCands).map (.const · []) ++ [.lam natExpr (.bvar 0)]
  let some (kEag, eagerE, dLS, dGcdEq) ←
    tryMatchEagerCand ops true subCtx fuel c addN ltP ltSucc go [natExpr, natExpr]
      (kBeq, beqN, boolN, trueN, falseN) eagerCands
    | return none
  let propE : Spec.Expr := .sort .zero
  let decEqTy := .forallE natExpr
    (.app (.app R (natApp2 (.const beqN []) (.bvar 0) natZeroExpr)) (natApp2 eqP (.bvar 0) natZeroExpr))
  let fuelStepTy :=
    .forallE natExpr (.forallE natExpr (.forallE natExpr (.forallE hfTyS (.forallE hFalseTy
      (natApp2 ltP (natApp2 (.const modN []) (.bvar 2) (.bvar 3)) (.bvar 4))))))
  let goTySpec :=
    .forallE natExpr (.forallE natExpr (.forallE natExpr (.forallE (natApp2 ltP (.bvar 1) (.bvar 2)) natExpr)))
  let ΓGo : List Spec.Expr := [hfTyS, natExpr, natExpr, natExpr]
  let eqs? ← runExtCertSubM 524288 do
    let dLt ← ops.isDefEq subCtx fuel [] ltP ltP (natBinTy propE)
    let dEqP ← ops.isDefEq subCtx fuel [] eqP eqP (natBinTy propE)
    let dDEq ← ops.isDefEq subCtx fuel [] decEqR decEqR decEqTy
    let dFS ← ops.isDefEq subCtx fuel [] fuelStep fuelStep fuelStepTy
    let dGo ← ops.isDefEq subCtx fuel [] go go goTySpec
    let goRhs := mkAppList br [
      natApp2 eqP (.bvar 2) natZeroExpr,
      natApp2 (.const beqN []) (.bvar 2) natZeroExpr,
      .app decEqR (.bvar 2),
      .lam (.app (.app R trueE) (natApp2 eqP (.bvar 2) natZeroExpr)) (.bvar 2),
      .lam hFalseTy
        (mkAppList go [.bvar 4, natApp2 (.const modN []) (.bvar 2) (.bvar 3), .bvar 3,
          mkAppList fuelStep [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]])]
    let dGoEq ← ops.isDefEq subCtx fuel ΓGo
      (mkAppList go [.app natSuccExpr (.bvar 3), .bvar 2, .bvar 1, .bvar 0]) goRhs natExpr
    pure (dLt, dEqP, dDEq, dFS, dGo, dGoEq)
  match eqs? with
  | none => pure none
  | some (dLt, dEqP, dDEq, dFS, dGo, dGoEq) =>
      let depKeys := [kAdd, kMod, kBeq, kBr, kEag]
      let eqDerivs := [dLt, dEqP, dDEq, dLS, dFS, dGo, dGcdEq, dGoEq]
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore depKeys (dOpTy :: eqDerivs) true
      if depKeys.length + wfs.length > maxDirectWorldHyps then return none
      recordNatOpCert {
        key := .gcd c
        depKeys := depKeys
        dOpTy := dOpTy
        eqDerivs := eqDerivs
        extraExprs := [R, br, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go]
        worldFacts := wfs
      }

def exprMentionsConst (target : Lean.Name) : Spec.Expr → Bool
  | .const c _ => c == target
  | .app f a | .lam f a | .forallE f a => exprMentionsConst target f || exprMentionsConst target a
  | .letE A v b => exprMentionsConst target A || exprMentionsConst target v || exprMentionsConst target b
  | .proj _ _ s => exprMentionsConst target s
  | _ => false

/-- Shift all free de Bruijn indices down by `k` (at cutoff `d`), failing if any free index is `< d + k`. -/
def shiftDownExpr (k : Nat) (e : Spec.Expr) : Option Spec.Expr :=
  let rec go (d : Nat) : Spec.Expr → Option Spec.Expr
    | .bvar i =>
        if i < d then some (.bvar i)
        else if i ≥ d + k then some (.bvar (i - k))
        else none
    | .app f a => do return .app (← go d f) (← go d a)
    | .lam A b => do return .lam (← go d A) (← go (d + 1) b)
    | .forallE A B => do return .forallE (← go d A) (← go (d + 1) B)
    | .letE A v b => do return .letE (← go d A) (← go d v) (← go (d + 1) b)
    | .proj tn i s => do return .proj tn i (← go d s)
    | e => some e
  go 0 e

/-- Find the outermost recursive call subterm (either direct `Nat.rec ...` with ≥6 args, or a
`WellFounded.Nat.fix.go`-style `(λ y hy => Nat.rec ...) pair pf` redex) together with its binder depth. -/
def findNatRecCall? (natRecN : Lean.Name) (e : Spec.Expr) : Option (Nat × Spec.Expr) :=
  let rec isRecFunHead : Nat → Spec.Expr → Bool
    | 0, _ => false
    | k + 1, .lam _ b => isRecFunHead k b
    | _, t =>
        let (hd, args) := splitApp t
        match hd with
        | .const nm _ => nm == natRecN && args.length ≥ 4
        | _ => false
  let rec go (d : Nat) (t : Spec.Expr) : Option (Nat × Spec.Expr) :=
    let (hd, args) := splitApp t
    let isHit :=
      match hd with
      | .const nm _ => nm == natRecN && args.length ≥ 6
      | .lam _ _ => !args.isEmpty && isRecFunHead 4 hd
      | _ => false
    if isHit then some (d, t)
    else match t with
      | .app f a => (go d f).orElse fun _ => go d a
      | .lam _ b => go (d + 1) b
      | _ => none
  go 0 e

/-- Abstract every occurrence of `target` (shifted by binder depth `d`) into `.bvar d` while lifting
all other free variables by `+1`, so `(abstractAsBVar0 target e).inst target` is syntactically `e`. -/
def abstractAsBVar0 (target : Spec.Expr) : Spec.Expr → Spec.Expr :=
  let rec go (d : Nat) (e : Spec.Expr) : Spec.Expr :=
    if e.eqB (target.liftN d 0) then .bvar d
    else match e with
      | .bvar i => .bvar (if i ≥ d then i + 1 else i)
      | .app f a => .app (go d f) (go d a)
      | .lam A b => .lam (go d A) (go (d + 1) b)
      | .forallE A B => .forallE (go d A) (go (d + 1) B)
      | .letE A v b => .letE (go d A) (go d v) (go (d + 1) b)
      | .proj tn i s => .proj tn i (go d s)
      | _ => e
  go 0

/-- Try certifying a 3-arg `(Bool → Bool → Bool) → Nat → Nat → Nat` constant `bwN` as
`isNatBitwise` (`mkNatBitwise`). Cached under `bwN` in `certStore`. -/
def tryCertifyNatBitwise (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat) (bwN : Lean.Name)
    (predCands natBinCands cmpBinCands : List Lean.Name) : ProjReconM (Option NatOpCertKey) := do
  let ch0 ← getReconCache
  if let some hit := ch0.certStore.byName[bwN]? then
    return hit
  if subCtx.certifying.contains bwN then return none
  let some (.defnInfo c' 0 ty _ .safe) := subCtx.env.lookup bwN | return none
  if c' != bwN then return none
  let subCtx2 : ProjEnvCtx := { subCtx with certifying := bwN :: subCtx.certifying }
  let boolN? ← runExtCertSubM 32768 do
    let (gTy0, b1, _) ← ops.ensurePiFast subCtx2 fuel [] ty
    let (a1, gb1, _) ← ops.ensurePiFast subCtx2 fuel [] gTy0
    let (a1w, _, _) ← ops.whnf subCtx2 fuel [] a1
    let .const bN [] := a1w | return none
    let (a2, gb2, _) ← ops.ensurePiFast subCtx2 fuel [a1w] gb1
    let (a2w, _, _) ← ops.whnf subCtx2 fuel [a1w] a2
    let (rw, _, _) ← ops.whnf subCtx2 fuel [a2w, a1w] gb2
    if !a2w.eqB a1w || !rw.eqB a1w then return none
    let (n1, b2, _) ← ops.ensurePiFast subCtx2 fuel [gTy0] b1
    let (n1w, _, _) ← ops.whnf subCtx2 fuel [gTy0] n1
    let (n2, b3, _) ← ops.ensurePiFast subCtx2 fuel [natExpr, gTy0] b2
    let (n2w, _, _) ← ops.whnf subCtx2 fuel [natExpr, gTy0] n2
    let (retw, _, _) ← ops.whnf subCtx2 fuel [natExpr, natExpr, gTy0] b3
    if !n1w.eqB natExpr || !n2w.eqB natExpr || !retw.eqB natExpr then return none
    return some bN
  let some (some boolN) := boolN? | return ← recordNatOpReject bwN
  let boolE : Spec.Expr := .const boolN []
  let gTy : Spec.Expr := .forallE boolE (.forallE boolE boolE)
  let bwTy : Spec.Expr := .forallE gTy (.forallE natExpr (.forallE natExpr natExpr))
  let ΓTop : List Spec.Expr := [natExpr, natExpr, gTy]
  let top? ← runExtCertSubM 262144 do
    let some (natRecN, goCore, mot, fuelArg, pairArg, ltProof) ←
      extractFixGoOrNatRec? ops subCtx2 fuel ΓTop
        (.app (.app (.app (.const bwN []) (.bvar 2)) (.bvar 1)) (.bvar 0))
      | return none
    let some goCoreG := remapFreeBVars [(2, 4)] goCore | return none
    let .lam _ (.forallE _ (.forallE ltBody _)) := mot | return none
    if hasLooseBVarGe 2 ltBody then return none
    let pairOf (a b : Spec.Expr) := substPair2 pairArg a b
    let ltP : Spec.Expr := .lam natExpr (.lam natExpr (ltBody.inst (pairOf (.bvar 1) natZeroExpr)))
    if hasLooseBVarGe 0 ltP then return none
    let some ltSuccBody := remapFreeBVars [(1, 1), (0, 0)] ltProof | return none
    let ltSucc : Spec.Expr := .lam natExpr (.lam natExpr ltSuccBody)
    if hasLooseBVarGe 0 ltSucc then return none
    let go : Spec.Expr :=
      .lam gTy (.lam natExpr (.lam natExpr (.lam natExpr (.lam (natApp2 ltP (.bvar 1) (.bvar 2))
        (mkAppList goCoreG [.bvar 3, pairOf (.bvar 2) (.bvar 1), .bvar 0])))))
    let hfTyS := natApp2 ltP (.bvar 1) (.app natSuccExpr (.bvar 2))
    let ΓGo : List Spec.Expr := [hfTyS, natExpr, natExpr, natExpr, gTy]
    let (wGo, _, _) ← ops.whnf subCtx2 fuel ΓGo
      (mkAppList go [.bvar 4, .app natSuccExpr (.bvar 3), .bvar 2, .bvar 1, .bvar 0])
    match extractBoolRecApp? subCtx2.env wGo with
    | some (bRecN, bULvl, bN1, ctor0, ctor1, bMot, m0, m1, scrut, some decProof) =>
        if bN1 != boolN then return none
        let some (R, pNEq0) := extractReflectsMotive? bMot | return none
        if hasLooseBVarGe 0 R then return none
        let pTmp := abstractSubExpr natZeroExpr 99 pNEq0
        let some eqBody := remapFreeBVars [(2, 1), (99, 0)] pTmp | return none
        let eqP : Spec.Expr := .lam natExpr (.lam natExpr eqBody)
        let some decEqBody := remapFreeBVars [(2, 0)] decProof | return none
        let decEqR : Spec.Expr := .lam natExpr decEqBody
        return some (ltP, ltSucc, go, fuelArg, bRecN, bULvl, ctor0, ctor1, R, eqP, decEqR, m0, m1, scrut, natRecN)
    | _ => return none
  let some (some (ltP, ltSucc, go, fuelArg, bRecN, bULvl, ctor0, ctor1, R, eqP, decEqR, m0, m1, scrut, natRecN)) := top?
    | return ← recordNatOpReject bwN
  let hints := collectExprConsts go ++ collectExprConsts m0 ++ collectExprConsts m1 ++
    collectExprConsts scrut ++ collectExprConsts fuelArg
  let some (kBeq@(.beq beqN _ trueN falseN)) ←
    findCertifiedCand ops subCtx2 fuel (prioritizeCands hints cmpBinCands)
      (fun k => match k with | .beq _ bN _ _ => bN == boolN | _ => false)
    | return ← recordNatOpReject bwN
  if !((ctor0 == falseN && ctor1 == trueN) || (ctor0 == trueN && ctor1 == falseN)) then
    return ← recordNatOpReject bwN
  let c0F := ctor0 == falseN
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let mTrue := if c0F then m1 else m0
  let mFalse := if c0F then m0 else m1
  let .lam hTrueTy trueBody := mTrue | return ← recordNatOpReject bwN
  let .lam hFalseTy falseBody := mFalse | return ← recordNatOpReject bwN
  let hfTyS := natApp2 ltP (.bvar 1) (.app natSuccExpr (.bvar 2))
  let ΓGo : List Spec.Expr := [hfTyS, natExpr, natExpr, natExpr, gTy]
  let innerProbe? ← runExtCertSubM 262144 do
    let (wT, _, _) ← ops.whnf subCtx2 fuel (hTrueTy :: ΓGo) trueBody
    let gFT := .app (.app (.bvar 5) falseE) trueE
    let (wgFT, _, _) ← ops.whnf subCtx2 fuel (hTrueTy :: ΓGo) gFT
    let condE? : Option Spec.Expr :=
      match extractBoolRecApp? subCtx2.env wT with
      | some (cRecN, cULvl, bN, c0, c1, cMot, cm0, cm1, cScrut, cExtra?) =>
          if bN != boolN then none
          else
            let c0F' := c0 == falseN && c1 == trueN
            match cExtra? with
            | none => buildCondExprFromAnyBoolRec? cRecN cULvl boolN c0F' cScrut gFT wgFT
            | some cExtra => buildIteCondExpr? cRecN cULvl boolN c0F' cMot cm0 cm1 cScrut cExtra gFT wgFT
      | none => none
    let some condE := condE? | return none
    let (wF, _, _) ← ops.whnf subCtx2 fuel (hFalseTy :: ΓGo) falseBody
    match extractBoolRecApp? subCtx2.env wF with
    | some (_, _, bN2, c2_0, c2_1, _, m2_0, m2_1, _, some _) =>
        if bN2 != boolN then return none
        let m2False := if c2_0 == falseN && c2_1 == trueN then m2_0 else m2_1
        let .lam h2Ty body2Raw := m2False | return none
        let body2 := betaReducePure 16 body2Raw
        let (wB2, _, _) ← ops.whnf subCtx2 fuel (h2Ty :: hFalseTy :: ΓGo) body2
        let recHit? :=
          findFirstAppWhereDepth (fun hd => match hd with | .const nm _ => nm == natRecN | _ => false) 6 body2
          |>.orElse fun _ =>
            findFirstAppWhereDepth (fun hd => match hd with | .const nm _ => nm == natRecN | _ => false) 6 (betaReducePure 16 wB2)
        let some (lamD, rHd, rArgs) := recHit? | return none
        let rLHS? : Option Spec.Expr :=
          (findNatRecCall? natRecN body2Raw).bind (fun (dRaw, rRaw) => shiftDownExpr dRaw rRaw)
          |>.orElse fun _ => shiftDownExpr lamD (mkAppList rHd rArgs)
        let fuelProofRaw := rArgs[5]!
        let some fsBody := remapFreeBVars
          [(5 + lamD, 4), (4 + lamD, 3), (3 + lamD, 2), (2 + lamD, 1), (1 + lamD, 0)] fuelProofRaw
          | return none
        let hFalseN := .app (.app R falseE) (natApp2 eqP (.bvar 2) natZeroExpr)
        let fuelStep : Spec.Expr :=
          .lam natExpr (.lam natExpr (.lam natExpr (.lam hfTyS (.lam hFalseN fsBody))))
        if hasLooseBVarGe 0 fuelStep then return none
        return some (condE, fuelStep, body2, h2Ty, body2Raw, rLHS?)
    | _ => return none
  let some (some (condE, fuelStep, body2, h2Ty, body2Raw, rLHS?)) := innerProbe? | return ← recordNatOpReject bwN
  let br := buildBranchExprFromBoolRec bRecN bULvl boolN trueN falseN R c0F
  let some kCond ← certifyBoolCond ops subCtx2 fuel boolN trueN falseN condE | return ← recordNatOpReject bwN
  let some kBr ← certifyBoolBranch ops subCtx2 fuel boolN trueN falseN R br | return ← recordNatOpReject bwN
  let b2Hints := collectExprConsts body2 ++ collectExprConsts fuelStep ++ hints
  let pBins2 := prioritizeCands b2Hints natBinCands
  let some (kAdd@(.add addN)) ←
    findCertifiedCand ops subCtx2 fuel pBins2 (fun k => match k with | .add _ => true | _ => false)
    | return ← recordNatOpReject bwN
  let some (kDiv@(.div divN)) ←
    findCertifiedCand ops subCtx2 fuel pBins2 (fun k => match k with | .div _ => true | _ => false)
    | return ← recordNatOpReject bwN
  let some (kMod@(.mod modN)) ←
    findCertifiedCand ops subCtx2 fuel pBins2 (fun k => match k with | .mod _ => true | _ => false)
    | return ← recordNatOpReject bwN
  let eagerCands : List Spec.Expr :=
    (prioritizeCands (collectExprConsts fuelArg ++ hints) predCands).map (.const · []) ++ [.lam natExpr (.bvar 0)]
  let some (kEag, eagerE, dLS, dBwEq) ←
    tryMatchEagerCand ops false subCtx2 fuel bwN addN ltP ltSucc go ΓTop
      (kBeq, beqN, boolN, trueN, falseN) eagerCands
    | return ← recordNatOpReject bwN
  let propE : Spec.Expr := .sort .zero
  let decEqTy := .forallE natExpr
    (.app (.app R (natApp2 (.const beqN []) (.bvar 0) natZeroExpr)) (natApp2 eqP (.bvar 0) natZeroExpr))
  let hFalseN := .app (.app R falseE) (natApp2 eqP (.bvar 2) natZeroExpr)
  let fuelStepTy :=
    .forallE natExpr (.forallE natExpr (.forallE natExpr (.forallE hfTyS (.forallE hFalseN
      (natApp2 ltP (natApp2 (.const divN []) (.bvar 3) natTwoExpr) (.bvar 4))))))
  let goTySpec :=
    .forallE gTy (.forallE natExpr (.forallE natExpr (.forallE natExpr
      (.forallE (natApp2 ltP (.bvar 1) (.bvar 2)) natExpr))))
  let eqs? ← runExtCertSubM 524288 do
    let dBwTy ← ops.isDefEq subCtx2 fuel [] (.const bwN []) (.const bwN []) bwTy
    let dLt ← ops.isDefEq subCtx2 fuel [] ltP ltP (natBinTy propE)
    let dEqP ← ops.isDefEq subCtx2 fuel [] eqP eqP (natBinTy propE)
    let dDEq ← ops.isDefEq subCtx2 fuel [] decEqR decEqR decEqTy
    let dFS ← ops.isDefEq subCtx2 fuel [] fuelStep fuelStep fuelStepTy
    let dGo ← ops.isDefEq subCtx2 fuel [] go go goTySpec
    let rRec := mkAppList go [
      .bvar 6, .bvar 5,
      natApp2 (.const divN []) (.bvar 4) natTwoExpr,
      natApp2 (.const divN []) (.bvar 3) natTwoExpr,
      mkAppList fuelStep [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1]]
    let gBit := natApp2 (.bvar 6)
      (natApp2 (.const beqN []) (natApp2 (.const modN []) (.bvar 4) natTwoExpr) natOneExpr)
      (natApp2 (.const beqN []) (natApp2 (.const modN []) (.bvar 3) natTwoExpr) natOneExpr)
    let innerStep := .app (.app (.app condE gBit)
      (natApp2 (.const addN []) (natApp2 (.const addN []) rRec rRec) natOneExpr))
      (natApp2 (.const addN []) rRec rRec)
    let h2FalseN := .app (.app R falseE) (natApp2 eqP (.bvar 2) natZeroExpr)
    let br2Prefix := mkAppList br [
      natApp2 eqP (.bvar 2) natZeroExpr,
      natApp2 (.const beqN []) (.bvar 2) natZeroExpr,
      .app decEqR (.bvar 2),
      .lam (.app (.app R trueE) (natApp2 eqP (.bvar 2) natZeroExpr))
        (.app (.app (.app condE (natApp2 (.bvar 6) trueE falseE)) (.bvar 4)) natZeroExpr)]
    let rhs2 := .app br2Prefix (.lam h2FalseN innerStep)
    let br1Prefix := mkAppList br [
      natApp2 eqP (.bvar 2) natZeroExpr,
      natApp2 (.const beqN []) (.bvar 2) natZeroExpr,
      .app decEqR (.bvar 2),
      .lam (.app (.app R trueE) (natApp2 eqP (.bvar 2) natZeroExpr))
        (.app (.app (.app condE (natApp2 (.bvar 5) falseE trueE)) (.bvar 2)) natZeroExpr)]
    let goRhs := .app br1Prefix (.lam hFalseN rhs2)
    let lhsGo := mkAppList go [.bvar 4, .app natSuccExpr (.bvar 3), .bvar 2, .bvar 1, .bvar 0]
    -- Factored proof of `dGoEq`: abstract the recursive call `rLHS` out of `body2Raw`/`body2` and
    -- `rRec` out of `innerStep` via two `.beta` steps, so `dite`/`condE`/`HAdd` are compared once
    -- on tiny `.bvar 0` terms and `rLHS ≡ rRec` is proved ONCE instead of 4×. Falls back cleanly.
    let tryFactoredGoEq : ProjReconM ProjDeriv := do
      let some rLHS := rLHS? | throw (.err "could not extract unlifted bitwise recursive call")
      let ΓF1 : List Spec.Expr := hFalseTy :: ΓGo
      let ΓInner : List Spec.Expr := h2Ty :: ΓF1
      let m2False : Spec.Expr := .lam h2Ty body2Raw
      let fRHSBody : Spec.Expr := .app (.app (.app condE gBit.lift)
        (natApp2 (.const addN []) (natApp2 (.const addN []) (.bvar 0) (.bvar 0)) natOneExpr))
        (natApp2 (.const addN []) (.bvar 0) (.bvar 0))
      if !(fRHSBody.inst rRec).eqB innerStep then
        throw (.err "factored bitwise beta mismatch on RHS")
      let buildBetaBridge (targetBody : Spec.Expr) : ProjReconM ProjDeriv := do
        let fLHSBody := abstractAsBVar0 rLHS targetBody
        if !(fLHSBody.inst rLHS).eqB targetBody || exprMentionsConst natRecN fLHSBody then
          throw (.err "factored bitwise abstraction did not eliminate recursive call")
        let dFLHSBody ← ops.isDefEq subCtx2 fuel (natExpr :: ΓInner) fLHSBody fLHSBody natExpr
        let dRLHS ← ops.isDefEq subCtx2 fuel ΓInner rLHS rLHS natExpr
        let dBetaL : ProjDeriv :=
          .symm (.app (.lam natExpr fLHSBody) rLHS) targetBody natExpr
            (.beta natExpr fLHSBody rLHS natExpr dFLHSBody dRLHS)
        let dFun ← ops.isDefEq subCtx2 fuel ΓInner
          (.lam natExpr fLHSBody) (.lam natExpr fRHSBody) (.forallE natExpr natExpr)
        let dRec ← ops.isDefEq subCtx2 fuel ΓInner rLHS rRec natExpr
        let dFRHSBody ← ops.isDefEq subCtx2 fuel (natExpr :: ΓInner) fRHSBody fRHSBody natExpr
        let dRecR ← ops.isDefEq subCtx2 fuel ΓInner rRec rRec natExpr
        let dApp : ProjDeriv :=
          .appDF (.lam natExpr fLHSBody) (.lam natExpr fRHSBody) rLHS rRec natExpr natExpr dFun dRec
        let dBetaR : ProjDeriv := .beta natExpr fRHSBody rRec natExpr dFRHSBody dRecR
        pure (.trans targetBody (.app (.lam natExpr fLHSBody) rLHS) innerStep natExpr dBetaL
          (.trans (.app (.lam natExpr fLHSBody) rLHS) (.app (.lam natExpr fRHSBody) rRec) innerStep natExpr dApp dBetaR))
      let dInner ←
        if (abstractAsBVar0 rLHS body2Raw |>.inst rLHS).eqB body2Raw &&
            !exprMentionsConst natRecN (abstractAsBVar0 rLHS body2Raw) then
          buildBetaBridge body2Raw
        else
          -- Peel outer non-recursive beta redexes (e.g. `dite` continuation) to reach `body2`.
          let rec peelOuter (stepsLeft : Nat) (cur : Spec.Expr) (acc? : Option ProjDeriv) :
              ProjReconM (Option ProjDeriv × Spec.Expr) := do
            let fCand := abstractAsBVar0 rLHS cur
            if (fCand.inst rLHS).eqB cur && !exprMentionsConst natRecN fCand then
              return (acc?, cur)
            match stepsLeft, cur with
            | 0, _ => throw (.err "outer beta peel exhausted before isolating bitwise recursion")
            | steps' + 1, .app (.lam A b) v =>
                let dv ← ops.isDefEq subCtx2 fuel ΓInner v v A
                let db ← ops.isDefEq subCtx2 fuel (A :: ΓInner) b b natExpr
                let next := b.inst v
                let dStep : ProjDeriv := .beta A b v natExpr db dv
                let acc' := match acc? with
                  | none => some dStep
                  | some dPrev => some (.trans body2Raw cur next natExpr dPrev dStep)
                peelOuter steps' next acc'
            | _, _ => throw (.err "cannot peel non-redex in bitwise inner body")
          let (dPre?, curBody) ← peelOuter 8 body2Raw none
          let dFromCur ← buildBetaBridge curBody
          pure (match dPre? with
            | none => dFromCur
            | some dPre => .trans body2Raw curBody innerStep natExpr dPre dFromCur)
      let dDom2 ← ops.isDefEq subCtx2 fuel ΓF1 h2Ty h2FalseN propE
      let dLam2Raw : ProjDeriv := .lamDF h2Ty h2FalseN body2Raw innerStep natExpr .zero dDom2 dInner
      let dLam2 : ProjDeriv :=
        if h2Ty.eqB h2FalseN then dLam2Raw
        else
          let dNatS : ProjDeriv := .constDF Spec.natName 0 (.sort (.succ .zero)) [] []
          let dPi2 : ProjDeriv := .forallEDF h2Ty h2FalseN natExpr natExpr .zero (.succ .zero) dDom2 dNatS
          .defeqDF (.forallE h2Ty natExpr) (.forallE h2FalseN natExpr)
            m2False (.lam h2FalseN innerStep) (.imax .zero (.succ .zero)) dPi2 dLam2Raw
      let dMid1 ← ops.isDefEq subCtx2 fuel ΓF1 falseBody (.app br2Prefix m2False) natExpr
      let dBr2Prefix ← ops.isDefEq subCtx2 fuel ΓF1 br2Prefix br2Prefix (.forallE (.forallE h2FalseN natExpr) natExpr)
      let dMid2 : ProjDeriv :=
        .appDF br2Prefix br2Prefix m2False (.lam h2FalseN innerStep) (.forallE h2FalseN natExpr) natExpr dBr2Prefix dLam2
      let dFalseBody : ProjDeriv := .trans falseBody (.app br2Prefix m2False) rhs2 natExpr dMid1 dMid2
      let dDom1 ← ops.isDefEq subCtx2 fuel ΓGo hFalseTy hFalseN propE
      let dLam1Raw : ProjDeriv := .lamDF hFalseTy hFalseN falseBody rhs2 natExpr .zero dDom1 dFalseBody
      let dLam1 : ProjDeriv :=
        if hFalseTy.eqB hFalseN then dLam1Raw
        else
          let dNatS : ProjDeriv := .constDF Spec.natName 0 (.sort (.succ .zero)) [] []
          let dPi1 : ProjDeriv := .forallEDF hFalseTy hFalseN natExpr natExpr .zero (.succ .zero) dDom1 dNatS
          .defeqDF (.forallE hFalseTy natExpr) (.forallE hFalseN natExpr)
            mFalse (.lam hFalseN rhs2) (.imax .zero (.succ .zero)) dPi1 dLam1Raw
      let dOuter1 ← ops.isDefEq subCtx2 fuel ΓGo lhsGo (.app br1Prefix mFalse) natExpr
      let dBr1Prefix ← ops.isDefEq subCtx2 fuel ΓGo br1Prefix br1Prefix (.forallE (.forallE hFalseN natExpr) natExpr)
      let dOuter2 : ProjDeriv :=
        .appDF br1Prefix br1Prefix mFalse (.lam hFalseN rhs2) (.forallE hFalseN natExpr) natExpr dBr1Prefix dLam1
      pure (.trans lhsGo (.app br1Prefix mFalse) goRhs natExpr dOuter1 dOuter2)
    let dGoEq ← match ← tryCachedBranch tryFactoredGoEq with
      | some d => pure d
      | none => ops.isDefEq subCtx2 fuel ΓGo lhsGo goRhs natExpr
    pure (dBwTy, dLt, dEqP, dDEq, dFS, dGo, dGoEq)
  match eqs? with
  | none => recordNatOpReject bwN
  | some (dBwTy, dLt, dEqP, dDEq, dFS, dGo, dGoEq) =>
      let depKeys := [kAdd, kDiv, kMod, kBeq, kCond, kBr, kEag]
      let eqDerivs := [dLt, dEqP, dDEq, dLS, dFS, dGo, dBwEq, dGoEq]
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx2.litMode (allHistoryWorldFacts subCtx2)
        ch1.certStore depKeys (dBwTy :: eqDerivs) true
      if depKeys.length + wfs.length > maxDirectWorldHyps then return ← recordNatOpReject bwN
      recordNatOpCert {
        key := .bitwise bwN boolN trueN falseN
        depKeys := depKeys
        dOpTy := dBwTy
        eqDerivs := eqDerivs
        extraExprs := [R, br, condE, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go]
        worldFacts := wfs
      }

/-- Try certifying `c : Nat → Nat → Nat` as `isNatLand` / `isNatLor` / `isNatXor` via
`mkNatLand` / `mkNatLor` / `mkNatXor`. -/
def tryCertifyNatBitwiseWrapper (ops : ExtCertOps) (subCtx : ProjEnvCtx) (fuel : Nat)
    (c : Lean.Name) (dOpTy : ProjDeriv) (predCands natBinCands cmpBinCands : List Lean.Name) :
    ProjReconM (Option NatOpCertKey) := do
  let some (.defnInfo _ 0 _ val .safe) := subCtx.env.lookup c | return none
  let bwAndG? : Option (Lean.Name × Spec.Expr) :=
    match val with
    | .app (.const bwN []) g =>
        if !hasLooseBVarGe 0 g then some (bwN, g) else none
    | .lam _ (.lam _ (.app (.app (.app (.const bwN []) g) (.bvar 1)) (.bvar 0))) =>
        match remapFreeBVars [] g with
        | some gClosed => some (bwN, gClosed)
        | none => none
    | _ => none
  let some (bwN, g) := bwAndG? | return none
  let some (kBw@(.bitwise _ boolN trueN falseN)) ←
    tryCertifyNatBitwise ops subCtx fuel bwN predCands natBinCands cmpBinCands
    | return none
  let boolE : Spec.Expr := .const boolN []
  let trueE : Spec.Expr := .const trueN []
  let falseE : Spec.Expr := .const falseN []
  let gTy : Spec.Expr := .forallE boolE (.forallE boolE boolE)
  let eval? ← runExtCertSubM 65536 do
    let (wFF, _, _) ← ops.whnf subCtx fuel [] (natApp2 g falseE falseE)
    let (wFT, _, _) ← ops.whnf subCtx fuel [] (natApp2 g falseE trueE)
    let (wTF, _, _) ← ops.whnf subCtx fuel [] (natApp2 g trueE falseE)
    let (wTT, _, _) ← ops.whnf subCtx fuel [] (natApp2 g trueE trueE)
    let kind? : Option Nat :=
      if wFF.eqB falseE && wFT.eqB falseE && wTF.eqB falseE && wTT.eqB trueE then some 0 -- land
      else if wFF.eqB falseE && wFT.eqB trueE && wTF.eqB trueE && wTT.eqB trueE then some 1 -- lor
      else if wFF.eqB falseE && wFT.eqB trueE && wTF.eqB trueE && wTT.eqB falseE then some 2 -- xor
      else none
    let some kind := kind? | return none
    let ftE := if kind == 0 then falseE else trueE
    let tfE := if kind == 0 then falseE else trueE
    let ttE := if kind == 2 then falseE else trueE
    let dGTy ← ops.isDefEq subCtx fuel [] g g gTy
    let dFF ← ops.isDefEq subCtx fuel [] (natApp2 g falseE falseE) falseE boolE
    let dFT ← ops.isDefEq subCtx fuel [] (natApp2 g falseE trueE) ftE boolE
    let dTF ← ops.isDefEq subCtx fuel [] (natApp2 g trueE falseE) tfE boolE
    let dTT ← ops.isDefEq subCtx fuel [] (natApp2 g trueE trueE) ttE boolE
    let dOpEq ← ops.isDefEq subCtx fuel [natExpr, natExpr]
      (natApp2 (.const c []) (.bvar 1) (.bvar 0))
      (.app (.app (.app (.const bwN []) g) (.bvar 1)) (.bvar 0)) natExpr
    return some (kind, dGTy, dFF, dFT, dTF, dTT, dOpEq)
  match eval? with
  | some (some (kind, dGTy, dFF, dFT, dTF, dTT, dOpEq)) =>
      let key : NatOpCertKey :=
        if kind == 0 then .land c else if kind == 1 then .lor c else .xor c
      let eqDerivs := [dGTy, dFF, dFT, dTF, dTT, dOpEq]
      let ch1 ← getReconCache
      let wfs := pruneCertWorldFacts subCtx.litMode (allHistoryWorldFacts subCtx)
        ch1.certStore [kBw] (dOpTy :: eqDerivs) false
      if 1 + wfs.length > maxDirectWorldHyps then return none
      recordNatOpCert {
        key := key
        depKeys := [kBw]
        dOpTy := dOpTy
        eqDerivs := eqDerivs
        extraExprs := [g]
        worldFacts := wfs
      }
  | _ => pure none

set_option maxHeartbeats 1600000 in
mutual

/-- Reduce an expression `e` of type `Nat` to a compact literal `.lit (.natVal n)`,
peeling at most `succFuel` outer `Nat.succ` constructors and converting `Nat.zero` → `0`.
Returns `none` if `e` does not reduce to a closed numeral. -/
def reduceToNatLit (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr)
    (succFuel : Nat := 64) : ProjReconM (Option (Nat × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "reduceToNatLit"
  | fuel' + 1 => do
      match e with
      | .lit (.natVal n) => pure (some (n, .natLitRefl n))
      | _ =>
          let (w, Tw, dw) ← whnf ctx fuel' Γ e
          match w with
          | .lit (.natVal n) =>
              let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
              pure (some (n, dw'))
          | .const c [] =>
              if c == Spec.natZeroName then
                let dw' ← convertToType ctx fuel' Γ e natZeroExpr Tw natExpr dw
                let d0 : ProjDeriv := .symm (.lit (.natVal 0)) natZeroExpr natExpr .natLitZero
                pure (some (0, .trans e natZeroExpr (.lit (.natVal 0)) natExpr dw' d0))
              else pure none
          | .app (.const c []) inner =>
              if c == Spec.natSuccName && succFuel > 0 then
                match ← reduceToNatLit ctx fuel' Γ inner (succFuel - 1) with
                | none => pure none
                | some (k, dInner) =>
                    let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                    let dSucc : ProjDeriv := .constDF Spec.natSuccName 0 (.forallE natExpr natExpr) [] []
                    let dApp : ProjDeriv :=
                      .appDF natSuccExpr natSuccExpr inner (.lit (.natVal k)) natExpr natExpr dSucc dInner
                    let dFold : ProjDeriv :=
                      .symm (.lit (.natVal (k + 1))) (.app natSuccExpr (.lit (.natVal k))) natExpr (.natLitSucc k)
                    let dAll := .trans e w (.lit (.natVal (k + 1))) natExpr dw'
                      (.trans w (.app natSuccExpr (.lit (.natVal k))) (.lit (.natVal (k + 1))) natExpr dApp dFold)
                    pure (some (k + 1, dAll))
              else pure none
          | _ => pure none
termination_by fuel

/-- Official Lean 4.36 guard for `Nat.beq` / `Nat.ble`: when `c ∈ {`Nat.beq, `Nat.ble}` is applied
to two arguments, verify that `c`'s declared codomain reduces (via `whnf`) to `Bool`; otherwise
decline immediately (neither certify nor delta-unfold) to match official Lean 4.36's kernel. -/
def checkNatCmpCodomainBool (ctx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name) (ty : Spec.Expr) :
    ProjReconM Unit :=
  match fuel with
  | 0 => throwDepthExhausted "checkNatCmpCodomainBool"
  | fuel' + 1 => do
      let subCtx : ProjEnvCtx := { ctx with U := 0, allowNatOpReduce := false }
      let ok? ← runCertSubM 8192 do
        let (A1, B1, _) ← ensurePiFast subCtx fuel' [] ty
        let (A1w, _, _) ← whnf subCtx fuel' [] A1
        if !A1w.eqB natExpr then return false
        let (A2, B2, _) ← ensurePiFast subCtx fuel' [natExpr] B1
        let (A2w, _, _) ← whnf subCtx fuel' [natExpr] A2
        if !A2w.eqB natExpr then return false
        let (Rw, _, _) ← whnf subCtx fuel' [natExpr, natExpr] B2
        return Rw.eqB (.const `Bool [])
      match ok? with
      | some true => pure ()
      | _ =>
          throw (.sizeBudgetExhausted s!"'{c}' codomain does not reduce to Bool (declined to match official Lean 4.36 kernel)")
termination_by fuel

/-- Try matching candidate helper constants in `cands` for a dependent `Nat` op (`kind`:
0 = `sub` via `pred`, 1 = `shl` via `mul`, 2 = `mul` via `add`, 3 = `pow` via `mul`). -/
def tryCertDepCands (kind : Nat) (subCtx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name)
    (cands : List Lean.Name) : ProjReconM (Option (NatOpCertKey × NatOpCertKey × ProjDeriv)) :=
  match fuel, cands with
  | 0, _ | _, [] => pure none
  | fuel' + 1, depN :: rest => do
      let depKey? ← tryCertifyNatOp subCtx fuel' depN
      let matched? : Option (NatOpCertKey × NatOpCertKey × Spec.Expr) :=
        match kind, depKey? with
        | 0, some (.pred pN) =>
            some (.sub c, .pred pN, .app (.const pN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)))
        | 1, some (.mul mN) =>
            some (.shl c, .mul mN, natApp2 (.const c []) (natApp2 (.const mN []) (.lit (.natVal 2)) (.bvar 1)) (.bvar 0))
        | 2, some (.add aN) =>
            some (.mul c, .add aN, natApp2 (.const aN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)) (.bvar 1))
        | 3, some (.mul mN) =>
            some (.pow c, .mul mN, natApp2 (.const mN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)) (.bvar 1))
        | _, _ => none
      match matched? with
      | some (opKey, depKey, rhsS) =>
          let dS? ← runCertSubM 8192 do
            isDefEq subCtx fuel' [natExpr, natExpr]
              (natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0))) rhsS natExpr
          match dS? with
          | some dS => pure (some (opKey, depKey, dS))
          | none => tryCertDepCands kind subCtx fuel' c rest
      | none => tryCertDepCands kind subCtx fuel' c rest
termination_by fuel

/-- Name-agnostic self-certification of a safe `uvars == 0` constant `c` against `natlit.mm0`'s
open defining equations (`mkNatAdd` .. `mkNatBle`) at `U = 0` with `allowNatOpReduce := false`.
Results (both certified keys and negative rejections) are cached in `cache.certStore` for the
entire file so each constant is tested at most once. -/
def tryCertifyNatOp (ctx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name) :
    ProjReconM (Option NatOpCertKey) :=
  match fuel with
  | 0 => pure none
  | fuel' + 1 => do
      let cache0 ← getReconCache
      if let some hit := cache0.certStore.byName[c]? then
        return hit
      if ctx.certifying.contains c then
        return none
      let some (.defnInfo c' 0 ty val .safe) := ctx.env.lookup c
        | return none
      if c' != c then return none
      let cValHints := collectExprConsts val
      let subCtx : ProjEnvCtx := {
        ctx with
        U := 0
        allowNatOpReduce := false
        certifying := c :: ctx.certifying
      }
      let extOps : ExtCertOps := {
        whnf := fun c' f Γ e => whnf c' (min f fuel') Γ e
        whnfCore := fun c' f Γ e => whnfCore c' (min f fuel') Γ e
        unfoldDeltaHead := fun c' f Γ e => unfoldDeltaHead c' (min f fuel') Γ e
        isDefEq := fun c' f Γ e1 e2 T => isDefEq c' (min f fuel') Γ e1 e2 T
        inferType := fun c' f Γ e => inferType c' (min f fuel') Γ e
        ensurePiFast := fun c' f Γ T => ensurePiFast c' (min f fuel') Γ T
        tryCertifyNatOp := fun c' f nm => tryCertifyNatOp c' (min f fuel') nm
      }
      let citedRev := collectCitedProjRevWith ctx.litMode
        [c, Spec.natName, Spec.natZeroName, Spec.natSuccName] ctx.hist.reverse
      let wfList := citedRev.reverse.flatMap (ProjAdmittedEntry.factsWith ctx.litMode)
      let shape? ← runCertSubM 8192 do
        let (A1, B1, _) ← ensurePiFast subCtx fuel' [] ty
        let (A1w, _, _) ← whnf subCtx fuel' [] A1
        if !A1w.eqB natExpr then throw (.err "arg1 not Nat")
        let (B1w, _, _) ← whnf subCtx fuel' [natExpr] B1
        match B1w with
        | .const rNm [] =>
            if rNm == Spec.natName then pure (Sum.inl ())
            else throw (.err "unary return not Nat")
        | .forallE A2 B2 =>
            let (A2w, _, _) ← whnf subCtx fuel' [natExpr] A2
            if !A2w.eqB natExpr then throw (.err "arg2 not Nat")
            let (Rw, _, _) ← whnf subCtx fuel' [natExpr, natExpr] B2
            match Rw with
            | .const retC [] => pure (Sum.inr retC)
            | _ => throw (.err "binary return not 0-arg const")
        | _ => throw (.err "unsupported Nat op type shape")
      match shape? with
      | none => recordNatOpReject c
      | some (.inl ()) =>
          let predRes? ← runOptCertSubM ctx.allowExtNatOps 4096 do
            let dOpTy ← isDefEq subCtx fuel' [] (.const c []) (.const c []) (.forallE natExpr natExpr)
            let d0 ← isDefEq subCtx fuel' [] (.app (.const c []) natZeroExpr) (.lit (.natVal 0)) natExpr
            let d1 ← isDefEq subCtx fuel' [natExpr]
              (.app (.const c []) (.app natSuccExpr (.bvar 0))) (.bvar 0) natExpr
            pure (dOpTy, d0, d1)
          match predRes? with
          | some (dOpTy, d0, d1) =>
              recordNatOpCert { key := .pred c, dOpTy := dOpTy, eqDerivs := [d0, d1], worldFacts := wfList }
          | none =>
              if ctx.allowExtNatOps then
                let (_, natBinCands, cmpBinCands) := collectCertCands c citedRev
                match ← tryCertifyNatLog2 extOps subCtx fuel' c natBinCands cmpBinCands with
                | some k => pure (some k)
                | none => recordNatOpReject c
              else
                recordNatOpReject c
      | some (.inr retC) =>
          if retC == Spec.natName then
            let opTy? ← runOptCertSubM ctx.allowExtNatOps 4096 do
              isDefEq subCtx fuel' [] (.const c []) (.const c []) (natBinTy natExpr)
            match opTy? with
            | none => recordNatOpReject c
            | some dOpTy =>
                let (predCands, natBinCands, cmpBinCands) := collectCertCands c citedRev
                -- Fast 0-step syntactic check for bitwise wrappers (`Nat.land`/`lor`/`xor := Nat.bitwise g`)
                -- so they never waste steps probing `c x 0 ≡ x / 0 / 1`.
                if ctx.allowExtNatOps then
                  if let some kBwWrap ← tryCertifyNatBitwiseWrapper extOps subCtx fuel' c dOpTy predCands natBinCands cmpBinCands then
                    return some kBwWrap
                let stepHints : ProjReconM (List Lean.Name) := do
                  let r? ← runOptCertSubM ctx.allowExtNatOps 4096 do
                    let (wS, _, _) ← whnf subCtx fuel' [natExpr, natExpr]
                      (natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)))
                    pure (collectExprConsts wS)
                  pure (r?.getD [] ++ cValHints)
                -- Group 1: `[x : Nat] ⊢ c x 0 ≡ x : Nat` (`add`, `sub`, `shl`, `shr`)
                let d0X? ← runOptCertSubM ctx.allowExtNatOps 4096 do
                  isDefEq subCtx fuel' [natExpr] (natApp2 (.const c []) (.bvar 0) natZeroExpr) (.bvar 0) natExpr
                match d0X? with
                | some d0X =>
                    let dAddS? ← runOptCertSubM ctx.allowExtNatOps 8192 do
                      isDefEq subCtx fuel' [natExpr, natExpr]
                        (natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)))
                        (.app natSuccExpr (natApp2 (.const c []) (.bvar 1) (.bvar 0))) natExpr
                    match dAddS? with
                    | some dAddS =>
                        recordNatOpCert { key := .add c, dOpTy := dOpTy, eqDerivs := [d0X, dAddS], worldFacts := wfList }
                    | none =>
                        let sHints ← stepHints
                        let pPreds := prioritizeCands sHints predCands
                        let pBins := prioritizeCands sHints natBinCands
                        match ← tryCertDepCands 0 subCtx fuel' c pPreds with
                        | some (opKey, depKey, dSubS) =>
                            recordNatOpCert { key := opKey, depKey? := some depKey, dOpTy := dOpTy, eqDerivs := [d0X, dSubS], worldFacts := wfList }
                        | none =>
                            match ← tryCertDepCands 1 subCtx fuel' c pBins with
                            | some (opKey, depKey, dShlS) =>
                                recordNatOpCert { key := opKey, depKey? := some depKey, dOpTy := dOpTy, eqDerivs := [d0X, dShlS], worldFacts := wfList }
                            | none =>
                                if ctx.allowExtNatOps then
                                  match ← tryCertifyNatShr extOps subCtx fuel' c dOpTy d0X pBins with
                                  | some k => pure (some k)
                                  | none =>
                                      match ← tryCertifyNatModWrap extOps subCtx fuel' c dOpTy natBinCands cmpBinCands with
                                      | some k => pure (some k)
                                      | none =>
                                          match ← tryCertifyNatDivOrModCore extOps false subCtx fuel' c dOpTy natBinCands cmpBinCands with
                                          | some k => pure (some k)
                                          | none =>
                                              match ← tryCertifyNatGcd extOps subCtx fuel' c dOpTy predCands natBinCands cmpBinCands with
                                              | some k => pure (some k)
                                              | none => recordNatOpReject c
                                else
                                  recordNatOpReject c
                | none =>
                    -- Group 2: `[x : Nat] ⊢ c x 0 ≡ 0 : Nat` (`mul`, `div`, `land`)
                    let d0Z? ← runOptCertSubM ctx.allowExtNatOps 4096 do
                      isDefEq subCtx fuel' [natExpr] (natApp2 (.const c []) (.bvar 0) natZeroExpr) (.lit (.natVal 0)) natExpr
                    match d0Z? with
                    | some d0Z =>
                        let sHints ← stepHints
                        let pBins := prioritizeCands sHints natBinCands
                        match ← tryCertDepCands 2 subCtx fuel' c pBins with
                        | some (opKey, depKey, dMulS) =>
                            recordNatOpCert { key := opKey, depKey? := some depKey, dOpTy := dOpTy, eqDerivs := [d0Z, dMulS], worldFacts := wfList }
                        | none =>
                            if ctx.allowExtNatOps then
                              match ← tryCertifyNatDivOrModCore extOps true subCtx fuel' c dOpTy natBinCands cmpBinCands with
                              | some k => pure (some k)
                              | none => recordNatOpReject c
                            else
                              recordNatOpReject c
                    | none =>
                        -- Group 3: `[x : Nat] ⊢ c x 0 ≡ 1 : Nat` (`pow`)
                        let d01? ← runOptCertSubM ctx.allowExtNatOps 4096 do
                          isDefEq subCtx fuel' [natExpr] (natApp2 (.const c []) (.bvar 0) natZeroExpr) (.lit (.natVal 1)) natExpr
                        match d01? with
                        | some d01 =>
                            let sHints ← stepHints
                            let pBins := prioritizeCands sHints natBinCands
                            match ← tryCertDepCands 3 subCtx fuel' c pBins with
                            | some (opKey, depKey, dPowS) =>
                                recordNatOpCert { key := opKey, depKey? := some depKey, dOpTy := dOpTy, eqDerivs := [d01, dPowS], worldFacts := wfList }
                            | none => recordNatOpReject c
                        | none =>
                            if ctx.allowExtNatOps then
                              match ← tryCertifyNatDivOrModCore extOps true subCtx fuel' c dOpTy natBinCands cmpBinCands with
                              | some k => pure (some k)
                              | none =>
                                  match ← tryCertifyNatModWrap extOps subCtx fuel' c dOpTy natBinCands cmpBinCands with
                                  | some k => pure (some k)
                                  | none =>
                                      match ← tryCertifyNatDivOrModCore extOps false subCtx fuel' c dOpTy natBinCands cmpBinCands with
                                      | some k => pure (some k)
                                      | none =>
                                          match ← tryCertifyNatGcd extOps subCtx fuel' c dOpTy predCands natBinCands cmpBinCands with
                                          | some k => pure (some k)
                                          | none => recordNatOpReject c
                            else
                              recordNatOpReject c
          else
            let retE : Spec.Expr := .const retC []
            let cmpRes? ← runOptCertSubM ctx.allowExtNatOps 49152 do
              let dOpTy ← isDefEq subCtx fuel' [] (.const c []) (.const c []) (natBinTy retE)
              let (w00, _, _) ← whnf subCtx fuel' [] (natApp2 (.const c []) natZeroExpr natZeroExpr)
              let .const trueC [] := w00 | throw (.err "cmp(0,0) not a 0-arg const")
              let (w10, _, _) ← whnf subCtx fuel' [natExpr]
                (natApp2 (.const c []) (.app natSuccExpr (.bvar 0)) natZeroExpr)
              let .const falseC [] := w10 | throw (.err "cmp(succ x,0) not a 0-arg const")
              if trueC == falseC then throw (.err "cmp constant function")
              let trueE : Spec.Expr := .const trueC []
              let falseE : Spec.Expr := .const falseC []
              let d00 ← isDefEq subCtx fuel' [] (natApp2 (.const c []) natZeroExpr natZeroExpr) trueE retE
              let d10 ← isDefEq subCtx fuel' [natExpr]
                (natApp2 (.const c []) (.app natSuccExpr (.bvar 0)) natZeroExpr) falseE retE
              let d11 ← isDefEq subCtx fuel' [natExpr, natExpr]
                (natApp2 (.const c []) (.app natSuccExpr (.bvar 1)) (.app natSuccExpr (.bvar 0)))
                (natApp2 (.const c []) (.bvar 1) (.bvar 0)) retE
              match ← tryCachedBranch (isDefEq subCtx fuel' [natExpr]
                  (natApp2 (.const c []) natZeroExpr (.app natSuccExpr (.bvar 0))) falseE retE) with
              | some d01 =>
                  pure (NatOpCertKey.beq c retC trueC falseC, dOpTy, [d00, d01, d10, d11])
              | none =>
                  let d01 ← isDefEq subCtx fuel' [natExpr]
                    (natApp2 (.const c []) natZeroExpr (.app natSuccExpr (.bvar 0))) trueE retE
                  pure (NatOpCertKey.ble c retC trueC falseC, dOpTy, [d00, d01, d10, d11])
            match cmpRes? with
            | some (key, dOpTy, eqs) =>
                recordNatOpCert { key := key, dOpTy := dOpTy, eqDerivs := eqs, worldFacts := wfList }
            | none => recordNatOpReject c
termination_by fuel

/-- Attempt to self-certify the per-file `isStrLit` readiness certificate (`mkStrLit`) at `U = 0, Γ = []`
from `natInduct`, `has E String`, and the 7 Prelude constant typing derivations. Never licensed as a
world axiom; cached positively for the file and negatively per `ctx.hist.length`. -/
def tryCertifyStrLit (ctx : ProjEnvCtx) (fuel : Nat) : ProjReconM (Option StrLitCert) :=
  match fuel with
  | 0 => pure none
  | fuel' + 1 => do
      if !ctx.litMode.allowsCompactStr || !ctx.hasNatInduct then
        return none
      let cache0 ← getReconCache
      if let some cert := cache0.certStore.strCert? then
        return some cert
      if cache0.certStore.strCertFailedAtLen == some ctx.hist.length then
        return none
      let markFail : ProjReconM (Option StrLitCert) := do
        modifyReconCache fun c =>
          { c with certStore := { c.certStore with strCertFailedAtLen := some ctx.hist.length } }
        return none
      let some strCi := ctx.env.lookup Spec.stringName | return ← markFail
      if !Spec.constAllowed .safe strCi then return ← markFail
      let some hasStrFact := projHasApartWith ctx.litMode Spec.stringName strCi.uvars strCi.type
        | return ← markFail
      -- Quick existence check for the 7 required constants before spinning up sub-reconstructions.
      let reqNames := [Spec.natZeroName, Spec.natSuccName, Spec.charName, Spec.charOfNatName,
        Spec.listName, Spec.listNilName, Spec.listConsName, Spec.stringOfListName]
      if !reqNames.all (fun nm => match ctx.env.lookup nm with
          | some ci => Spec.constAllowed .safe ci
          | none => false) then
        return ← markFail
      let subCtx : ProjEnvCtx := { ctx with U := 0, allowNatOpReduce := false }
      let listNilTy0 : Spec.Expr :=
        .forallE (.sort (.succ .zero)) (.app (.const Spec.listName [.zero]) (.bvar 0))
      let listConsTy0 : Spec.Expr :=
        .forallE (.sort (.succ .zero))
          (.forallE (.bvar 0)
            (.forallE (.app (.const Spec.listName [.zero]) (.bvar 1))
              (.app (.const Spec.listName [.zero]) (.bvar 2))))
      let ofListTy0 : Spec.Expr := .forallE listCharExpr strExpr
      let res? ← runCertSubM 32768 do
        let dZero ← isDefEq subCtx fuel' [] natZeroExpr natZeroExpr natExpr
        let dSucc ← isDefEq subCtx fuel' [] natSuccExpr natSuccExpr (.forallE natExpr natExpr)
        let dChar ← isDefEq subCtx fuel' [] charExpr charExpr (.sort (.succ .zero))
        let dCharOfNat ← isDefEq subCtx fuel' []
          (.const Spec.charOfNatName []) (.const Spec.charOfNatName []) (.forallE natExpr charExpr)
        let dNil ← isDefEq subCtx fuel' []
          (.const Spec.listNilName [.zero]) (.const Spec.listNilName [.zero]) listNilTy0
        let dCons ← isDefEq subCtx fuel' []
          (.const Spec.listConsName [.zero]) (.const Spec.listConsName [.zero]) listConsTy0
        let dOfList ← isDefEq subCtx fuel' []
          (.const Spec.stringOfListName []) (.const Spec.stringOfListName []) ofListTy0
        pure (dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList)
      match res? with
      | none => markFail
      | some (dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList) =>
          let wfList := collectDerivWorldFactsList ctx.litMode
            [dZero, dSucc, dChar, dCharOfNat, dNil, dCons, dOfList]
            [natLitNatInductApart, hasStrFact]
          let citedRev := collectCitedProjRevWith ctx.litMode
            (Spec.stringName :: Spec.natName :: reqNames) ctx.hist.reverse
          let allowedFacts := citedRev.reverse.flatMap (ProjAdmittedEntry.factsWith ctx.litMode)
          if wfList.length ≤ maxDirectWorldHyps && wfList.all (fun wf => allowedFacts.contains wf) then
            let cert : StrLitCert := {
              strU := strCi.uvars
              strTy := strCi.type
              dZero := dZero
              dSucc := dSucc
              dChar := dChar
              dCharOfNat := dCharOfNat
              dNil := dNil
              dCons := dCons
              dOfList := dOfList
              worldFacts := wfList
            }
            modifyReconCache fun c =>
              { c with certStore := { c.certStore with strCert? := some cert } }
            return some cert
          else
            markFail
termination_by fuel

/-- Expand a compact string literal `.lit (.strVal s)` into `Spec.strLitToConstructor s : String`.
Uses the fast O(1) `strLitExpand` rule when the per-file `isStrLit` certificate holds, and falls
back transparently to direct `strLitExpandDirect` (`Spec.TypedDefEq.strLitDF`) for non-standard
lookalike environments (e.g. non-standard `List`/`Char` universes or empty string without `Nat`). -/
def expandStrLit (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (s : String) :
    ProjReconM (Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "expandStrLit"
  | fuel' + 1 => do
      if !ctx.litMode.allowsCompactStr then
        throw (.err "string literal requires compact strlit mode")
      let exp := Spec.strLitToConstructor s
      match ← tryCertifyStrLit ctx fuel' with
      | some _ => pure (exp, .strLitExpand s)
      | none =>
          let some strCi := ctx.env.lookup Spec.stringName
            | throw (.err "string literal requires declared String constant")
          if !Spec.constAllowed .safe strCi then
            throw (.err "String constant is not allowed at safe level")
          let (TExp, dExp0) ← inferType ctx fuel' Γ exp
          let dExp ← convertToType ctx fuel' Γ exp exp TExp strExpr dExp0
          pure (exp, .strLitExpandDirect strCi.uvars strCi.type s dExp)
termination_by fuel

/-- Attempt self-certified compact binary `Nat` literal arithmetic reduction on `e = c a` or
`e = c a b` BEFORE general delta unfolding. Returns `none` when `c` is not a certified `Nat` op
or its arguments do not reduce to closed numerals; throws `.sizeBudgetExhausted` immediately when
the 4096-bit result cap is exceeded or `Nat.beq`/`Nat.ble` targets a non-`Bool` codomain. -/
def tryReduceNatLitOp (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (c : Lean.Name) (ty : Spec.Expr) (args : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "tryReduceNatLitOp"
  | fuel' + 1 => do
      if !ctx.compactNatLit || !ctx.hasNatInduct || !ctx.allowNatOpReduce then
        return none
      if args.length != 1 && args.length != 2 then
        return none
      -- Official Lean 4.36 rejects or declines `Nat.beq`/`Nat.ble` with non-`Bool` codomain.
      if args.length == 2 && (c == `Nat.beq || c == `Nat.ble) then
        checkNatCmpCodomainBool ctx fuel' c ty
      let cache0 ← getReconCache
      if let some none := cache0.certStore.byName[c]? then
        return none
      -- Fast arity filter from `ty` (or `whnf` only if not syntactic Pi) to avoid testing non-Nat defs.
      let mightMatchArity : Bool :=
        match args.length, ty with
        | 1, .forallE _ (.forallE _ _) => false
        | 1, .forallE _ _ => true
        | 2, .forallE _ (.forallE _ _) => true
        | _, .const _ _ => true
        | _, _ => false
      if !mightMatchArity && !cache0.certStore.byName.contains c then
        return none
      match args with
      | [a] => do
          match ← reduceToNatLit ctx fuel' Γ a with
          | none => pure none
          | some (na, dA) =>
              match ← tryCertifyNatOp ctx fuel' c with
              | some (.pred opN) =>
                  let (resE, dLit) : Spec.Expr × ProjDeriv :=
                    if na == 0 then (.lit (.natVal 0), .natPred0 opN)
                    else (.lit (.natVal (na - 1)), .natPredSucc opN (na - 1))
                  if a.eqB (.lit (.natVal na)) then
                    pure (some (resE, natExpr, dLit))
                  else
                    let dC0 : ProjDeriv := .constDF c 0 ty [] []
                    let dC ← convertToType ctx fuel' Γ (.const c []) (.const c []) ty (.forallE natExpr natExpr) dC0
                    let dApp : ProjDeriv := .appDF (.const c []) (.const c []) a (.lit (.natVal na)) natExpr natExpr dC dA
                    pure (some (resE, natExpr, .trans e (.app (.const c []) (.lit (.natVal na))) resE natExpr dApp dLit))
              | some (.log2 opN) =>
                  if na > 1 && natBitLen na > maxNatLitResultBits then
                    throw (.sizeBudgetExhausted s!"Nat literal log2 operand exceeds bit-length limit ({maxNatLitResultBits} bits)")
                  let (resE, dLit) : Spec.Expr × ProjDeriv := (.lit (.natVal na.log2), .natLog2Eq opN na)
                  if a.eqB (.lit (.natVal na)) then
                    pure (some (resE, natExpr, dLit))
                  else
                    let dC0 : ProjDeriv := .constDF c 0 ty [] []
                    let dC ← convertToType ctx fuel' Γ (.const c []) (.const c []) ty (.forallE natExpr natExpr) dC0
                    let dApp : ProjDeriv := .appDF (.const c []) (.const c []) a (.lit (.natVal na)) natExpr natExpr dC dA
                    pure (some (resE, natExpr, .trans e (.app (.const c []) (.lit (.natVal na))) resE natExpr dApp dLit))
              | _ => pure none
      | [a, b] => do
          match ← reduceToNatLit ctx fuel' Γ a with
          | none => pure none
          | some (na, dA) =>
              match ← reduceToNatLit ctx fuel' Γ b with
              | none => pure none
              | some (nb, dB) =>
                  match ← tryCertifyNatOp ctx fuel' c with
                  | some key =>
                      match key with
                      | .pred _ | .log2 _ | .boolCond .. | .boolBranch .. | .natEager .. | .bitwise .. => pure none
                      | _ =>
                          let (resE, resTy, dLit) ← evalCertifiedNatBinOp key na nb
                          let litA : Spec.Expr := .lit (.natVal na)
                          let litB : Spec.Expr := .lit (.natVal nb)
                          if a.eqB litA && b.eqB litB then
                            pure (some (resE, resTy, dLit))
                          else
                            let dC0 : ProjDeriv := .constDF c 0 ty [] []
                            let dC ← convertToType ctx fuel' Γ (.const c []) (.const c []) ty (natBinTy resTy) dC0
                            let dApp1 : ProjDeriv :=
                              .appDF (.const c []) (.const c []) a litA natExpr (.forallE natExpr resTy) dC dA
                            let dApp2 : ProjDeriv :=
                              .appDF (.app (.const c []) a) (.app (.const c []) litA) b litB natExpr resTy dApp1 dB
                            pure (some (resE, resTy,
                              .trans e (natApp2 (.const c []) litA litB) resE resTy dApp2 dLit))
                  | none => pure none
      | _ => pure none
termination_by fuel

/-- Convert `d : Γ ⊢ a ≡ b : TFrom` to type `TTo`, skipping all work when `TFrom.eqB TTo`. -/
def convertToType (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (a b TFrom TTo : Spec.Expr) (d : ProjDeriv) : ProjReconM ProjDeriv :=
  if TFrom.eqB TTo then pure d
  else if let some dS := convertSortDirect? ctx.U TFrom TTo a b d then pure dS
  else
    match fuel with
    | 0 => throwDepthExhausted "convertToType"
    | fuel' + 1 => do
        let (uTo, _) ← ensureSort ctx fuel' Γ TTo
        let dConv ← isDefEq ctx fuel' Γ TFrom TTo (.sort uTo)
        pure (.defeqDF TFrom TTo a b uTo dConv d)
termination_by fuel

/-- Type each of `args` at its domain along `T`, walked literally: at each argument `T` is a
product `∀ D, B`, the argument is typed at `D`, and the walk goes on at `B` instantiated by the
argument. One derivation `Γ ⊢ a ≡ a : D` per argument (the argument typings of `projBeta`). -/
def typeArgsAlong (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (T : Spec.Expr)
    (args : List Spec.Expr) : ProjReconM (List ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "typeArgsAlong"
  | fuel' + 1 => do
      let mut cur := T
      let mut ds : Array ProjDeriv := #[]
      for a in args do
        match cur with
        | .forallE D B =>
            let (Ta, da0) ← inferType ctx fuel' Γ a
            ds := ds.push (← convertToType ctx fuel' Γ a a Ta D da0)
            checkSpecInstSize "typeArgsAlong" B a
            cur := B.inst a
        | _ => throw (.err "constructor type is not literally a telescope over its arguments")
      pure ds.toList
termination_by fuel

/-- Apply `args` to a function equality `d0 : Γ ⊢ l0 ≡ r0 : T0`, returning
`(l0.appN args, r0.appN args, TOut, dOut)`. -/
def applyArgsToDeriv (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (l0 r0 T0 : Spec.Expr) (d0 : ProjDeriv) (args : List Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "applyArgsToDeriv"
  | fuel' + 1 => do
      chargeCachedStep "applyArgsToDeriv"
      let mut curL := l0
      let mut curR := r0
      let mut curT := T0
      let mut dCur := d0
      for arg in args do
        let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
        let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
        let (Ta, da0) ← inferType ctx fuel' Γ arg
        let da ← convertToType ctx fuel' Γ arg arg Ta A da0
        dCur := .appDF curL curR arg arg A B dFun da
        curL := .app curL arg
        curR := .app curR arg
        checkSpecInstSize "applyArgsToDeriv" B arg
        curT := B.inst arg
      pure (curL, curR, curT, dCur)
termination_by fuel

/-- O(k) inside-out beta reduction of leading `.lam` binders of `f` against `args`.
Applies each argument one at a time and immediately fires `.beta` before applying the next,
avoiding O(k²) `appDF` steps over unreduced multi-binder lambdas. -/
def betaReduceLeadingLams (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (f : Spec.Expr) (args : List Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "betaReduceLeadingLams"
  | fuel' + 1 => do
      chargeCachedStep "betaReduceLeadingLams"
      match f, args with
      | _, [] =>
          let (T, d) ← inferType ctx fuel' Γ f
          pure (f, T, d)
      | .lam A0 b0, a0 :: rest =>
          let (Ta0, da0) ← inferType ctx fuel' Γ a0
          let da0' ← convertToType ctx fuel' Γ a0 a0 Ta0 A0 da0
          let (B0, db0) ← inferType ctx fuel' (A0 :: Γ) b0
          checkSpecInstSize "betaReduceLeadingLams.body" b0 a0
          checkSpecInstSize "betaReduceLeadingLams.ty" B0 a0
          let mut curL : Spec.Expr := .app (.lam A0 b0) a0
          let mut curR : Spec.Expr := b0.inst a0
          let mut curT : Spec.Expr := B0.inst a0
          let mut dCur : ProjDeriv := .beta A0 b0 a0 B0 db0 da0'
          for arg in rest do
            let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
            let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
            let (Ta, daRaw) ← inferType ctx fuel' Γ arg
            let da ← convertToType ctx fuel' Γ arg arg Ta A daRaw
            checkSpecInstSize "betaReduceLeadingLams.nextT" B arg
            let nextT := B.inst arg
            let nextL := .app curL arg
            let midR := .app curR arg
            let dApp : ProjDeriv := .appDF curL curR arg arg A B dFun da
            match curR with
            | .lam Ab body =>
                let daB ← convertToType ctx fuel' Γ arg arg Ta Ab daRaw
                let (Bb, db) ← inferType ctx fuel' (Ab :: Γ) body
                checkSpecInstSize "betaReduceLeadingLams.stepBody" body arg
                checkSpecInstSize "betaReduceLeadingLams.stepTy" Bb arg
                let rNext := body.inst arg
                let dBeta0 : ProjDeriv := .beta Ab body arg Bb db daB
                let dBeta ← convertToType ctx fuel' Γ midR rNext (Bb.inst arg) nextT dBeta0
                dCur := .trans nextL midR rNext nextT dApp dBeta
                curL := nextL
                curR := rNext
                curT := nextT
            | _ =>
                dCur := dApp
                curL := nextL
                curR := midR
                curT := nextT
          pure (curR, curT, dCur)
      | _, _ :: _ =>
          let (Tf, df) ← inferType ctx fuel' Γ f
          let (_, res, TOut, dOut) ← applyArgsToDeriv ctx fuel' Γ f f Tf df args
          pure (res, TOut, dOut)
termination_by fuel

/-- Wrap an open derivation `doms.reverse ⊢ lhs ≡ rhs : bodyTy` in `doms.length` `.lamDF`
binders to produce a closed (`Γ = []`) `ClosedLamEq` that `ProjSharedFacts` automatically hoists
once per file. -/
def buildClosedLamEqAux (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (remDoms : List Spec.Expr) (lhs rhs bodyTy : Spec.Expr) (dBody : ProjDeriv) :
    ProjReconM ClosedLamEq :=
  match fuel, remDoms with
  | 0, _ => throwDepthExhausted "buildClosedLamEqAux"
  | _, [] => pure { lamL := lhs, lamR := rhs, piT := bodyTy, deriv := dBody }
  | fuel' + 1, A :: rest => do
      let (uA, dA) ← ensureSort ctx fuel' Γ A
      let inner ← buildClosedLamEqAux ctx fuel' (A :: Γ) rest lhs rhs bodyTy dBody
      pure {
        lamL := .lam A inner.lamL
        lamR := .lam A inner.lamR
        piT := .forallE A inner.piT
        deriv := .lamDF A A inner.lamL inner.lamR inner.piT uA dA inner.deriv
      }
termination_by fuel

/-- Instantiate a closed (`Γ = []`) `ClosedLamEq` on concrete `args` in arbitrary context `Γ`
using O(args.length) tiny `.beta` steps on the small equation body instead of re-unfolding
`brecOn` / `Nat.rec`. -/
def instantiateClosedLamEq (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (eq : ClosedLamEq) (args : List Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "instantiateClosedLamEq"
  | fuel' + 1 => do
      let (appL, appR, appTy, dApp) ←
        applyArgsToDeriv ctx fuel' Γ eq.lamL eq.lamR eq.piT eq.deriv args
      let (lhsInst, TL, dBetaL) ← betaReduceLeadingLams ctx fuel' Γ eq.lamL args
      let dBetaL' ← convertToType ctx fuel' Γ appL lhsInst TL appTy dBetaL
      let (rhsInst, TR, dBetaR) ← betaReduceLeadingLams ctx fuel' Γ eq.lamR args
      let dBetaR' ← convertToType ctx fuel' Γ appR rhsInst TR appTy dBetaR
      let dStep : ProjDeriv :=
        .trans lhsInst appL rhsInst appTy
          (.symm appL lhsInst appTy dBetaL')
          (.trans appL appR rhsInst appTy dApp dBetaR')
      pure (lhsInst, rhsInst, appTy, dStep)
termination_by fuel

/-- Decompose a `Nat` argument `e` into `Nat.zero` (`none`) or `Nat.succ y` (`some y`), returning
the equality proof `Γ ⊢ e ≡ ctorE : Nat`. Fast-exits on `.bvar` without calling `whnf`. -/
def decomposeNatArg? (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Option Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "decomposeNatArg?"
  | fuel' + 1 => do
      match e with
      | .bvar _ => pure none
      | .const c [] =>
          if c == Spec.natZeroName then
            pure (some (none, natZeroExpr, .constDF Spec.natZeroName 0 natExpr [] []))
          else
            let (w, Tw, dw) ← whnf ctx fuel' Γ e
            match w with
            | .const wc [] =>
                if wc == Spec.natZeroName then
                  let dw' ← convertToType ctx fuel' Γ e natZeroExpr Tw natExpr dw
                  pure (some (none, natZeroExpr, dw'))
                else pure none
            | .app (.const wc []) y =>
                if wc == Spec.natSuccName then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  pure (some (some y, w, dw'))
                else pure none
            | .lit (.natVal 0) =>
                if ctx.compactNatLit && ctx.hasNatInduct then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  pure (some (none, natZeroExpr, .trans e w natZeroExpr natExpr dw' .natLitZero))
                else pure none
            | .lit (.natVal (k + 1)) =>
                if ctx.compactNatLit && ctx.hasNatInduct then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  let sE := .app natSuccExpr (.lit (.natVal k))
                  pure (some (some (.lit (.natVal k)), sE, .trans e w sE natExpr dw' (.natLitSucc k)))
                else pure none
            | _ => pure none
      | .app (.const c []) y =>
          if c == Spec.natSuccName then
            let (T, d) ← inferType ctx fuel' Γ e
            let d' ← convertToType ctx fuel' Γ e e T natExpr d
            pure (some (some y, e, d'))
          else
            let (w, Tw, dw) ← whnf ctx fuel' Γ e
            match w with
            | .const wc [] =>
                if wc == Spec.natZeroName then
                  let dw' ← convertToType ctx fuel' Γ e natZeroExpr Tw natExpr dw
                  pure (some (none, natZeroExpr, dw'))
                else pure none
            | .app (.const wc []) y' =>
                if wc == Spec.natSuccName then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  pure (some (some y', w, dw'))
                else pure none
            | .lit (.natVal 0) =>
                if ctx.compactNatLit && ctx.hasNatInduct then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  pure (some (none, natZeroExpr, .trans e w natZeroExpr natExpr dw' .natLitZero))
                else pure none
            | .lit (.natVal (k + 1)) =>
                if ctx.compactNatLit && ctx.hasNatInduct then
                  let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                  let sE := .app natSuccExpr (.lit (.natVal k))
                  pure (some (some (.lit (.natVal k)), sE, .trans e w sE natExpr dw' (.natLitSucc k)))
                else pure none
            | _ => pure none
      | .lit (.natVal 0) =>
          if ctx.compactNatLit && ctx.hasNatInduct then
            pure (some (none, natZeroExpr, .natLitZero))
          else pure none
      | .lit (.natVal (k + 1)) =>
          if ctx.compactNatLit && ctx.hasNatInduct then
            pure (some (some (.lit (.natVal k)), .app natSuccExpr (.lit (.natVal k)), .natLitSucc k))
          else pure none
      | _ =>
          let (w, Tw, dw) ← whnf ctx fuel' Γ e
          match w with
          | .const wc [] =>
              if wc == Spec.natZeroName then
                let dw' ← convertToType ctx fuel' Γ e natZeroExpr Tw natExpr dw
                pure (some (none, natZeroExpr, dw'))
              else pure none
          | .app (.const wc []) y =>
              if wc == Spec.natSuccName then
                let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                pure (some (some y, w, dw'))
              else pure none
          | .lit (.natVal 0) =>
              if ctx.compactNatLit && ctx.hasNatInduct then
                let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                pure (some (none, natZeroExpr, .trans e w natZeroExpr natExpr dw' .natLitZero))
              else pure none
          | .lit (.natVal (k + 1)) =>
              if ctx.compactNatLit && ctx.hasNatInduct then
                let dw' ← convertToType ctx fuel' Γ e w Tw natExpr dw
                let sE := .app natSuccExpr (.lit (.natVal k))
                pure (some (some (.lit (.natVal k)), sE, .trans e w sE natExpr dw' (.natLitSucc k)))
              else pure none
          | _ => pure none
termination_by fuel

/-- Fetch or construct a closed (`Γ = []`) `ClosedLamEq` for one defining equation of a
certified `Nat` op (`slot` indexes the equation in `cert.eqDerivs`), cached in `certStore`. -/
def getOrBuildSymNatLam (ctx : ProjEnvCtx) (fuel : Nat) (c : Lean.Name) (slot : Nat)
    (doms : List Spec.Expr) (lhs rhs bodyTy : Spec.Expr) (dBody : ProjDeriv) :
    ProjReconM (Option ClosedLamEq) :=
  match fuel with
  | 0 => pure none
  | fuel' + 1 => do
      let ch ← getReconCache
      if let some hit := ch.certStore.symNatLams[(c, slot)]? then
        return some hit
      let subCtx : ProjEnvCtx := { ctx with U := 0, allowNatOpReduce := false }
      let built? ← runCertSubM 16384 do
        buildClosedLamEqAux subCtx fuel' [] doms lhs rhs bodyTy dBody
      match built? with
      | none => pure none
      | some cl =>
          modifyReconCache fun ch' =>
            { ch' with certStore := { ch'.certStore with symNatLams := ch'.certStore.symNatLams.insert (c, slot) cl } }
          pure (some cl)
termination_by fuel

/-- Symbolic one-step reduction for certified `Nat` ops (`pred`, `add`, `sub`, `mul`, `ble`, `beq`)
when at least one argument is symbolic (not both closed literals) and the recursion argument
decomposes to `Nat.zero` or `Nat.succ y`. Reuses the already-proved closed `cert.eqDerivs` via
`ClosedLamEq` so `Nat.add n 1`, `Nat.sub n (succ m)`, `Nat.ble (succ x) (succ y)` never re-unfold
`Nat.brecOn`. -/
def tryReduceSymbolicNatOp (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (c : Lean.Name) (args : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "tryReduceSymbolicNatOp"
  | fuel' + 1 => do
      if !ctx.compactNatLit || !ctx.hasNatInduct || !ctx.allowNatOpReduce then
        return none
      if args.length != 1 && args.length != 2 then
        return none
      let cache0 ← getReconCache
      if let some none := cache0.certStore.byName[c]? then
        return none
      if !cache0.certStore.byName.contains c && !isStdSymbolicNatOp c then
        return none
      match args with
      | [a] => do
          let some (aDec, aCtor, dA) ← decomposeNatArg? ctx fuel' Γ a | return none
          let some key ← tryCertifyNatOp ctx fuel' c | return none
          let cache1 ← getReconCache
          let some cert := cache1.certStore.certMap[key]? | return none
          match key, cert.eqDerivs with
          | .pred _, [d0, d1] =>
              let (resE, dCore) ← match aDec with
                | none => pure (.lit (.natVal 0), d0)
                | some x =>
                    let some cl ← getOrBuildSymNatLam ctx fuel' c 1 [natExpr]
                      (.app (.const c []) (.app natSuccExpr (.bvar 0))) (.bvar 0) natExpr d1 | return none
                    let (_, r, _, d) ← instantiateClosedLamEq ctx fuel' Γ cl [x]
                    pure (r, d)
              if a.eqB aCtor then
                return some (resE, natExpr, dCore)
              else
                let dApp : ProjDeriv := .appDF (.const c []) (.const c []) a aCtor natExpr natExpr cert.dOpTy dA
                return some (resE, natExpr, .trans e (.app (.const c []) aCtor) resE natExpr dApp dCore)
          | _, _ => return none
      | [a, b] => do
          let isCmpHint : Bool :=
            match cache0.certStore.byName[c]? with
            | some (some (.beq ..)) | some (some (.ble ..)) => true
            | some (some _) => false
            | _ => c == `Nat.ble || c == `Nat.beq
          if isCmpHint then
            let some (aDec, aCtor, dA) ← decomposeNatArg? ctx fuel' Γ a | return none
            let some (bDec, bCtor, dB) ← decomposeNatArg? ctx fuel' Γ b | return none
            let some key ← tryCertifyNatOp ctx fuel' c | return none
            let cache1 ← getReconCache
            let some cert := cache1.certStore.certMap[key]? | return none
            match key, cert.eqDerivs with
            | .beq _ retC trueC falseC, [d00, d01, d10, d11]
            | .ble _ retC trueC falseC, [d00, d01, d10, d11] =>
                let retE : Spec.Expr := .const retC []
                let trueE : Spec.Expr := .const trueC []
                let falseE : Spec.Expr := .const falseC []
                let isBle := match key with | .ble .. => true | _ => false
                let (resE, dCore) ← match aDec, bDec with
                  | none, none => pure (trueE, d00)
                  | none, some y =>
                      let rhs01 := if isBle then trueE else falseE
                      let some cl ← getOrBuildSymNatLam ctx fuel' c 1 [natExpr]
                        (natApp2 (.const c []) natZeroExpr (.app natSuccExpr (.bvar 0))) rhs01 retE d01 | return none
                      let (_, r, _, d) ← instantiateClosedLamEq ctx fuel' Γ cl [y]
                      pure (r, d)
                  | some x, none =>
                      let some cl ← getOrBuildSymNatLam ctx fuel' c 2 [natExpr]
                        (natApp2 (.const c []) (.app natSuccExpr (.bvar 0)) natZeroExpr) falseE retE d10 | return none
                      let (_, r, _, d) ← instantiateClosedLamEq ctx fuel' Γ cl [x]
                      pure (r, d)
                  | some x, some y =>
                      let some cl ← getOrBuildSymNatLam ctx fuel' c 3 [natExpr, natExpr]
                        (natApp2 (.const c []) (.app natSuccExpr (.bvar 1)) (.app natSuccExpr (.bvar 0)))
                        (natApp2 (.const c []) (.bvar 1) (.bvar 0)) retE d11 | return none
                      let (_, r, _, d) ← instantiateClosedLamEq ctx fuel' Γ cl [x, y]
                      pure (r, d)
                if a.eqB aCtor && b.eqB bCtor then
                  return some (resE, retE, dCore)
                else
                  let dApp1 : ProjDeriv :=
                    .appDF (.const c []) (.const c []) a aCtor natExpr (.forallE natExpr retE) cert.dOpTy dA
                  let dApp2 : ProjDeriv :=
                    .appDF (.app (.const c []) a) (.app (.const c []) aCtor) b bCtor natExpr retE dApp1 dB
                  return some (resE, retE, .trans e (natApp2 (.const c []) aCtor bCtor) resE retE dApp2 dCore)
            | _, _ => return none
          else
            let some (bDec, bCtor, dB) ← decomposeNatArg? ctx fuel' Γ b | return none
            let some key ← tryCertifyNatOp ctx fuel' c | return none
            let cache1 ← getReconCache
            let some cert := cache1.certStore.certMap[key]? | return none
            let (slot, doms, lhsBody, rhsBody, dEq, instArgs) ← match key, cert.eqDerivs, bDec with
              | .add _, [d0, _], none =>
                  pure (0, [natExpr], natApp2 (.const c []) (.bvar 0) natZeroExpr, .bvar 0, d0, [a])
              | .add _, [_, dS], some y =>
                  pure (1, [natExpr, natExpr],
                    natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)),
                    .app natSuccExpr (natApp2 (.const c []) (.bvar 1) (.bvar 0)), dS, [a, y])
              | .sub _, [d0, _], none =>
                  pure (0, [natExpr], natApp2 (.const c []) (.bvar 0) natZeroExpr, .bvar 0, d0, [a])
              | .sub _, [_, dS], some y =>
                  match cert.depKey? with
                  | some (.pred pN) =>
                      pure (1, [natExpr, natExpr],
                        natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)),
                        .app (.const pN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)), dS, [a, y])
                  | _ => return none
              | .mul _, [d0, _], none =>
                  pure (0, [natExpr], natApp2 (.const c []) (.bvar 0) natZeroExpr, .lit (.natVal 0), d0, [a])
              | .mul _, [_, dS], some y =>
                  match cert.depKey? with
                  | some (.add aN) =>
                      pure (1, [natExpr, natExpr],
                        natApp2 (.const c []) (.bvar 1) (.app natSuccExpr (.bvar 0)),
                        natApp2 (.const aN []) (natApp2 (.const c []) (.bvar 1) (.bvar 0)) (.bvar 1), dS, [a, y])
                  | _ => return none
              | _, _, _ => return none
            let some cl ← getOrBuildSymNatLam ctx fuel' c slot doms lhsBody rhsBody natExpr dEq | return none
            let (_, resE, _, dCore) ← instantiateClosedLamEq ctx fuel' Γ cl instArgs
            if b.eqB bCtor then
              return some (resE, natExpr, dCore)
            else
              let (Ta, da0) ← inferType ctx fuel' Γ a
              let da ← convertToType ctx fuel' Γ a a Ta natExpr da0
              let dApp1 : ProjDeriv :=
                .appDF (.const c []) (.const c []) a a natExpr (.forallE natExpr natExpr) cert.dOpTy da
              let dApp2 : ProjDeriv :=
                .appDF (.app (.const c []) a) (.app (.const c []) a) b bCtor natExpr natExpr dApp1 dB
              return some (resE, natExpr, .trans e (natApp2 (.const c []) a bCtor) resE natExpr dApp2 dCore)
      | _ => return none
termination_by fuel

/-- Parametric closed-lemma shortcut for `Nat.brecOn.{u} motive Nat.zero F` and
`Nat.brecOn.{u} motive (Nat.succ k) F`: proves the parametric reduction ONCE per `(U, u, isSucc)`
via `whnf` (with `allowBrecShortcut := false`) and instantiates it with O(1) tiny `.beta` steps. -/
def tryReduceBrecOn (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (c : Lean.Name) (ls : List VLevel) (ty : Spec.Expr) (args : List Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "tryReduceBrecOn"
  | fuel' + 1 => do
      if !ctx.allowBrecShortcut || c != `Nat.brecOn || ls.length != 1 || args.length < 3 then
        return none
      let u := ls[0]!
      let motive := args[0]!
      let major := args[1]!
      let F := args[2]!
      let rest := args.drop 3
      let (isSucc, instArgs) ← match major with
        | .const mc [] =>
            if mc == Spec.natZeroName then pure (false, [motive, F])
            else return none
        | .app (.const mc []) k =>
            if mc == Spec.natSuccName then pure (true, [motive, k, F])
            else return none
        | _ => return none
      let bkey : BrecLamKey := ⟨ctx.U, u, isSucc⟩
      let ch0 ← getReconCache
      let clOpt? ← match ch0.certStore.brecLams[bkey]? with
        | some cached => pure cached
        | none =>
            let tyI := ty.instL ls
            match tyI with
            | .forallE domM (.forallE domT (.forallE domF _)) =>
                if !domT.eqB natExpr then
                  modifyReconCache fun ch => { ch with certStore := { ch.certStore with brecLams := ch.certStore.brecLams.insert bkey none } }
                  pure none
                else
                  let subCtx : ProjEnvCtx := { ctx with allowBrecShortcut := false }
                  let built? ← runCertSubM 49152 do
                    if !isSucc then
                      let domF0 := domF.inst natZeroExpr
                      let lhs0 := (Spec.Expr.const c ls).appN [.bvar 1, natZeroExpr, .bvar 0]
                      let (rhs0, T0, d0) ← whnf subCtx fuel' [domF0, domM] lhs0
                      if rhs0.eqB lhs0 then throw (.err "brecOn zero did not reduce")
                      buildClosedLamEqAux subCtx fuel' [] [domM, domF0] lhs0 rhs0 T0 d0
                    else
                      let domFS := (domF.liftN 1 1).inst (.app natSuccExpr (.bvar 0))
                      let lhsS := (Spec.Expr.const c ls).appN [.bvar 2, .app natSuccExpr (.bvar 1), .bvar 0]
                      let (rhsS, TS, dS) ← whnf subCtx fuel' [domFS, natExpr, domM] lhsS
                      if rhsS.eqB lhsS then throw (.err "brecOn succ did not reduce")
                      buildClosedLamEqAux subCtx fuel' [] [domM, natExpr, domFS] lhsS rhsS TS dS
                  modifyReconCache fun ch => { ch with certStore := { ch.certStore with brecLams := ch.certStore.brecLams.insert bkey built? } }
                  pure built?
            | _ =>
                modifyReconCache fun ch => { ch with certStore := { ch.certStore with brecLams := ch.certStore.brecLams.insert bkey none } }
                pure none
      match clOpt? with
      | none => return none
      | some cl =>
          let (lhsInst, rhsInst, appTy, dStep) ← instantiateClosedLamEq ctx fuel' Γ cl instArgs
          if rest.isEmpty then
            return some (rhsInst, appTy, dStep)
          else
            let (_, res, TOut, dOut) ← applyArgsToDeriv ctx fuel' Γ lhsInst rhsInst appTy dStep rest
            return some (res, TOut, dOut)
termination_by fuel

/-- O(k) inside-out delta unfolding of ONE top-level definition at the head of `e`:
immediately beta-reduces each leading lambda as arguments are applied, never materializing
or typing an unreduced multi-binder lambda spine. -/
def unfoldDeltaHead (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "unfoldDeltaHead"
  | fuel' + 1 => do
      chargeCachedStep "unfoldDeltaHead"
      checkSpecExprSize "unfoldDeltaHead" e
      let (hd, args) := splitApp e
      match hd with
      | .const c ls =>
          match ctx.env.lookup c with
          | some (.defnInfo c' k ty val .safe) =>
              if c' == c && ls.length == k && ls.all (levelWF ctx.U) then
                -- Compact binary `Nat` literal arithmetic reduction (self-certified, before general delta).
                if k == 0 && ctx.compactNatLit && ctx.hasNatInduct && ctx.allowNatOpReduce then
                  if let some litRes ← tryReduceNatLitOp ctx fuel' Γ c ty args e then
                    return some litRes
                  if let some symRes ← tryReduceSymbolicNatOp ctx fuel' Γ c args e then
                    return some symRes
                -- Parametric closed-lemma reduction for `Nat.brecOn.{u}` on `zero`/`succ`.
                if ctx.allowBrecShortcut && c == `Nat.brecOn then
                  if let some brecRes ← tryReduceBrecOn ctx fuel' Γ c ls ty args then
                    return some brecRes
                let mut curL : Spec.Expr := .const c ls
                let mut curR : Spec.Expr := val.instL ls
                let mut curT : Spec.Expr := ty.instL ls
                let mut dCur : ProjDeriv := .equation k (.const c (VLevel.params k)) val ty ls
                for arg in args do
                  let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
                  let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
                  let (Ta, daRaw) ← inferType ctx fuel' Γ arg
                  let da ← convertToType ctx fuel' Γ arg arg Ta A daRaw
                  checkSpecInstSize "unfoldDeltaHead.nextT" B arg
                  let nextT := B.inst arg
                  let nextL := .app curL arg
                  let midR := .app curR arg
                  let dApp : ProjDeriv := .appDF curL curR arg arg A B dFun da
                  match curR with
                  | .lam Ab body =>
                      let daB ← convertToType ctx fuel' Γ arg arg Ta Ab daRaw
                      let (Bb, db) ← inferType ctx fuel' (Ab :: Γ) body
                      checkSpecInstSize "unfoldDeltaHead.body" body arg
                      checkSpecInstSize "unfoldDeltaHead.ty" Bb arg
                      let rNext := body.inst arg
                      let dBeta0 : ProjDeriv := .beta Ab body arg Bb db daB
                      let dBeta ← convertToType ctx fuel' Γ midR rNext (Bb.inst arg) nextT dBeta0
                      dCur := .trans nextL midR rNext nextT dApp dBeta
                      curL := nextL
                      curR := rNext
                      curT := nextT
                  | _ =>
                      dCur := dApp
                      curL := nextL
                      curR := midR
                      curT := nextT
                pure (some (curR, curT, dCur))
              else pure none
          | _ => pure none
      | .proj tn i s =>
          match ← unfoldDeltaHead ctx fuel' Γ s with
          | none => pure none
          | some (s', Ts, dS) =>
              let (fieldTy, dProj) ← buildProjEq ctx fuel' Γ tn i s s' (some (Ts, dS))
              if args.isEmpty then
                pure (some (.proj tn i s', fieldTy, dProj))
              else
                let (_, res, TOut, dOut) ←
                  applyArgsToDeriv ctx fuel' Γ (.proj tn i s) (.proj tn i s') fieldTy dProj args
                pure (some (res, TOut, dOut))
      | _ => pure none
termination_by fuel

/-- Weak-head single step WITHOUT top-level delta unfolding:
- Multi-arg beta spine when head is `.lam`.
- Head reduction on `.app f a` without unfolding delta on `f`.
- Indexed recursor `iota` (using full memoized `whnf` on major premise, lifting directly via `dMaj`).
- Projection reduction (direct `projBeta` if receiver is constructor app, else full memoized `whnf`
  on receiver). -/
def whnfCoreStep (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "whnfCoreStep"
  | fuel' + 1 => do
      chargeCachedStep "whnfCoreStep"
      checkSpecExprSize "whnfCoreStep" e
      match e with
      | .app f a => do
          let (hd, args) := splitApp e
          match hd with
          | .lam _ _ =>
              let (res, TRes, dBeta) ← betaReduceLeadingLams ctx fuel' Γ hd args
              pure (some (res, TRes, dBeta))
          | _ =>
              match ← whnfCoreStep ctx fuel' Γ f with
              | some (f', Tf, df0) =>
                  let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tf
                  let df := defeqPiIfNeeded Tf A B f f' piConv? df0
                  let (Ta, da0) ← inferType ctx fuel' Γ a
                  let da ← convertToType ctx fuel' Γ a a Ta A da0
                  checkSpecInstSize "whnfCoreStep.appTy" B a
                  pure (some (.app f' a, B.inst a, .appDF f f' a a A B df da))
              | none =>
                  match hd with
                  | .const recNm ls =>
                      tryIota ctx fuel' Γ recNm ls args e
                  | _ => pure none
      | .proj tn i s => do
          match ctx.lookupStruct? tn with
          | none => pure none
          | some r =>
              let (sHd, sArgs) := splitApp s
              let isDirectCtor :=
                match sHd with
                | .const cNm _ => cNm == r.ctor && i < r.nF && sArgs.length == r.nP + r.nF
                | _ => false
              if isDirectCtor then
                match sHd, sArgs[r.nP + i]? with
                | .const _ ls, some val =>
                    if ls.length != r.nL || !ls.all (levelWF ctx.U) then pure none
                    else
                      let (fieldTy, dProj) ← inferType ctx fuel' Γ e
                      let (valTy, dVal0) ← inferType ctx fuel' Γ val
                      let dVal ← convertToType ctx fuel' Γ val val valTy fieldTy dVal0
                      let dArgs ← typeArgsAlong ctx fuel' Γ (r.ctorTy.instL ls) sArgs
                      pure (some (val, fieldTy,
                        .projBeta r i ls (sArgs.take r.nP) (sArgs.drop r.nP) val fieldTy
                          (dArgs.take r.nP) (dArgs.drop r.nP) dProj dVal))
                | _, _ => pure none
              else
                -- Reduce receiver `s` by `whnfCore` only (never eager delta; lazy delta handles
                -- delta-headed receivers in `unfoldDeltaHead` / `isDefEqLazyDelta`).
                let (sW, Ts, ds) ← whnfCore ctx fuel' Γ s
                if !(s.eqB sW) then
                  let (fieldTy, dProj) ← buildProjEq ctx fuel' Γ tn i s sW (some (Ts, ds))
                  pure (some (.proj tn i sW, fieldTy, dProj))
                else if ctx.litMode.allowsCompactStr then
                  match s with
                  | .lit (.strVal str) =>
                      let (exp, dExp) ← expandStrLit ctx fuel' Γ str
                      let (fieldTy, dProj) ← buildProjEq ctx fuel' Γ tn i s exp (some (strExpr, dExp))
                      pure (some (.proj tn i exp, fieldTy, dProj))
                  | _ => pure none
                else
                  pure none
      | _ => pure none
termination_by fuel

/-- Non-looping argument-by-argument congruence proving `Γ ⊢ targetE ≡ lhsApp : appTy` for an iota
rule whose `recNm ls` head and first `numPrefixArgs` arguments are syntactically identical between
`targetE` and `lhsApp`. Compares only the remaining arguments (`args.drop numPrefixArgs`, e.g. the
index `b` vs `a` and major premise in `Eq.rec`) without ever calling `whnfCore` on `targetE`. -/
def matchIotaLhsArgs (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (recNm : Lean.Name) (ls : List VLevel) (args lhsArgs : List Spec.Expr)
    (numPrefixArgs : Nat) (targetE lhsApp appTy : Spec.Expr) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "matchIotaLhsArgs"
  | fuel' + 1 => do
      chargeCachedStep "matchIotaLhsArgs"
      if args.length != lhsArgs.length || numPrefixArgs > args.length then
        throw (.err "iota LHS arity mismatch")
      let pfxArgs := args.take numPrefixArgs
      let lhsPfx := lhsArgs.take numPrefixArgs
      if !(eqSpecExprList pfxArgs lhsPfx) then
        throw (.err "iota LHS prefix mismatch")
      let pfx := (Spec.Expr.const recNm ls).appN pfxArgs
      let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfx
      let mut curL := pfx
      let mut curR := pfx
      let mut curT := Tpfx
      let mut dCur := dpfx
      for (aAct, aLhs) in (args.drop numPrefixArgs).zip (lhsArgs.drop numPrefixArgs) do
        let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
        let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
        let da ←
          if aAct.eqB aLhs then
            let (Ta, da0) ← inferType ctx fuel' Γ aAct
            convertToType ctx fuel' Γ aAct aAct Ta A da0
          else
            isDefEq ctx fuel' Γ aAct aLhs A
        dCur := .appDF curL curR aAct aLhs A B dFun da
        curL := .app curL aAct
        curR := .app curR aLhs
        checkSpecInstSize "matchIotaLhsArgs" B aAct
        curT := B.inst aAct
      convertToType ctx fuel' Γ targetE lhsApp curT appTy dCur
termination_by fuel

/-- Indexed recursor iota step for `e = (.const recNm ls).appN args`.
Fires only at the exact major-premise application (`args.length == bArgs.length`), matching
`BoundedReconstruct.tryIotaOrMajorB`:
1. First checks for a direct syntactic constructor head on the major premise (zero extra `whnf`!),
   matching any index differences via `matchIotaLhsArgs` without re-invoking `whnfCore` on `e`.
2. Otherwise reduces the major premise via memoized full `whnf` and lifts ONE step directly via `appDF`.
3. Finally tries K-rule (1-ctor, 0-field Prop inductives like `Eq`) and 0-field structure eta (`PUnit`). -/
def tryIota (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (recNm : Lean.Name) (ls : List VLevel) (args : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Option (Spec.Expr × Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "tryIota"
  | fuel' + 1 => do
      chargeCachedStep "tryIota"
      let rules := ctx.iotaMap.getD recNm []
      if rules.isEmpty then return none
      -- Fast pass 1: check if `actMajor` ALREADY has a matching constructor head syntactically
      let mut majorIdxOpt : Option Nat := none
      for df in rules do
        if ls.length == df.uvars && ls.all (levelWF ctx.U) then
          let lhsI := df.lhs.instL ls
          let (doms, body) := peelLams lhsI
          let (_, bArgs) := splitApp body
          if args.length == bArgs.length && bArgs.length > 0 then
            let majIdx := bArgs.length - 1
            if majorIdxOpt.isNone then majorIdxOpt := some majIdx
            match bArgs.getLast?, args[majIdx]? with
            | some patMajor, some actMajor =>
                let (patCtorHd, patCtorArgs) := splitApp patMajor
                let (actCtorHd, actCtorArgs) := splitApp actMajor
                match patCtorHd, actCtorHd with
                | .const pC _, .const aC _ =>
                    if pC == aC && patCtorArgs.length == actCtorArgs.length then
                      let nFields := countTrailingFieldBvarsSpec patCtorArgs
                      if doms.length ≥ nFields && actCtorArgs.length ≥ nFields then
                        let numPrefixArgs := doms.length - nFields
                        let prefixArgs := args.take numPrefixArgs
                        let ctorFieldArgs := actCtorArgs.drop (actCtorArgs.length - nFields)
                        let instArgs := prefixArgs ++ ctorFieldArgs
                        if instArgs.length == doms.length then
                          let rhsI := df.rhs.instL ls
                          let tyI := df.type.instL ls
                          match ← tryCachedBranch (applyEquationToArgs ctx fuel' Γ df ls instArgs lhsI rhsI tyI) with
                          | none => pure ()
                          | some (lhsApp, rhsApp, appTy, dEq) =>
                              let dStep0? : Option ProjDeriv ←
                                if e.eqB lhsApp then
                                  pure (some dEq)
                                else
                                  let (lhsHd, lhsArgs) := splitApp lhsApp
                                  match lhsHd with
                                  | .const lC _ =>
                                      if lC == recNm then
                                        match ← tryCachedBranch (matchIotaLhsArgs ctx fuel' Γ recNm ls args lhsArgs numPrefixArgs e lhsApp appTy) with
                                        | none => pure none
                                        | some dMatch => pure (some (.trans e lhsApp rhsApp appTy dMatch dEq))
                                      else pure none
                                  | _ => pure none
                              match dStep0? with
                              | none => pure ()
                              | some dStep0 => return some (rhsApp, appTy, dStep0)
                | _, _ => pure ()
            | _, _ => pure ()
      -- Pass 2: no direct constructor head yet -> reduce the major premise ONCE via memoized `whnf`
      -- and lift the step directly via `appDF`
      match majorIdxOpt with
      | none => return none
      | some majIdx =>
          match args[majIdx]? with
          | none => return none
          | some actMajor =>
              let (majW, TMaj, dMaj) ← whnf ctx fuel' Γ actMajor
              if !(actMajor.eqB majW) then
                let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                let dMajA ← convertToType ctx fuel' Γ actMajor majW TMaj A dMaj
                checkSpecInstSize "tryIota.liftMajor" B actMajor
                let dAppMaj : ProjDeriv := .appDF pfxApp pfxApp actMajor majW A B dFun dMajA
                return some (.app pfxApp majW, B.inst actMajor, dAppMaj)
              else
                -- Pass 2a: compact `Nat` literal major premise (`0 ↦ Nat.zero`, `k+1 ↦ Nat.succ k`)
                if ctx.compactNatLit && ctx.hasNatInduct then
                  if let .lit (.natVal n) := actMajor then
                    let (ctorE, dLitCtor) : Spec.Expr × ProjDeriv :=
                      if n == 0 then (natZeroExpr, .natLitZero)
                      else (.app natSuccExpr (.lit (.natVal (n - 1))), .natLitSucc (n - 1))
                    let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                    let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                    let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                    let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                    let dLitA ← convertToType ctx fuel' Γ actMajor ctorE natExpr A dLitCtor
                    checkSpecInstSize "tryIota.natLitMajor" B actMajor
                    let dAppLit : ProjDeriv := .appDF pfxApp pfxApp actMajor ctorE A B dFun dLitA
                    return some (.app pfxApp ctorE, B.inst actMajor, dAppLit)
                -- Pass 2a': compact `String` literal major premise (`s ↦ String.ofList [...]`)
                if ctx.litMode.allowsCompactStr then
                  if let .lit (.strVal str) := actMajor then
                    let (exp, dStrExp) ← expandStrLit ctx fuel' Γ str
                    let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                    let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                    let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                    let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                    let dStrA ← convertToType ctx fuel' Γ actMajor exp strExpr A dStrExp
                    checkSpecInstSize "tryIota.strLitMajor" B actMajor
                    let dAppStr : ProjDeriv := .appDF pfxApp pfxApp actMajor exp A B dFun dStrA
                    return some (.app pfxApp exp, B.inst actMajor, dAppStr)
                -- Pass 2b: theorem-headed major premise (e.g. `Acc.rec ... thmName`): since a
                -- theorem lives in `Prop`, `proofIrrel` directly witnesses `thmName ≡ thmVal`
                -- without any extra delta axiom, exposing a constructor head for Pass 1.
                let (majHd, majArgs) := splitApp actMajor
                let thmRes? ←
                  match majHd with
                  | .const thmNm thmLs =>
                      let thmInfo? : Option (Lean.Name × Nat × Spec.Expr × Spec.Expr) :=
                        match ctx.env.lookup thmNm with
                        | some (.thmInfo c' k ty val) => some (c', k, ty, val)
                        | some (.opaqueInfo c' k ty val _) => some (c', k, ty, val)
                        | _ => none
                      match thmInfo? with
                      | some (c', k, ty, val) =>
                          if c' == thmNm && thmLs.length == k && thmLs.all (levelWF ctx.U) then
                            let tryThmUnfold : ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) := do
                              let tyI := ty.instL thmLs
                              let valI := val.instL thmLs
                              let (uTy, dTy) ← ensureSort ctx fuel' Γ tyI
                              if !isLevelEquiv ctx.U uTy .zero then
                                throw (.err "theorem major premise type is not in Prop")
                              let dProp := defeqIfNeeded (.sort uTy) (.sort .zero) tyI tyI (.succ uTy) (.sortDF uTy .zero) dTy
                              let dConst : ProjDeriv := .constDF thmNm k ty thmLs thmLs
                              let (Tv, dVal0) ← inferType ctx fuel' Γ valI
                              let dVal ← convertToType ctx fuel' Γ valI valI Tv tyI dVal0
                              let dHead : ProjDeriv := .proofIrrel tyI (Spec.Expr.const thmNm thmLs) valI dProp dConst dVal
                              let (majUnfolded, TMajU, dMajU) ←
                                if majArgs.isEmpty then pure (valI, tyI, dHead)
                                else
                                  let (_, rFull, TFull, dFull) ←
                                    applyArgsToDeriv ctx fuel' Γ (Spec.Expr.const thmNm thmLs) valI tyI dHead majArgs
                                  pure (rFull, TFull, dFull)
                              if actMajor.eqB majUnfolded then
                                throw (.err "theorem unfold made no progress")
                              let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                              let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                              let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                              let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                              let dMajA ← convertToType ctx fuel' Γ actMajor majUnfolded TMajU A dMajU
                              checkSpecInstSize "tryIota.thmUnfold" B actMajor
                              let dAppThm : ProjDeriv := .appDF pfxApp pfxApp actMajor majUnfolded A B dFun dMajA
                              pure (.app pfxApp majUnfolded, B.inst actMajor, dAppThm)
                            tryCachedBranch tryThmUnfold
                          else pure none
                      | _ => pure none
                  | _ => pure none
                if thmRes?.isSome then return thmRes?
                -- Pass 3a: K-rule for 1-constructor, 0-field Prop inductives (e.g. `Eq.rec`, `HEq.rec`)
                let kRes? ← match rules with
                | [df] =>
                    if ls.length == df.uvars && ls.all (levelWF ctx.U) then
                      let lhsI := df.lhs.instL ls
                      let (_, body) := peelLams lhsI
                      let (_, bArgs) := splitApp body
                      match bArgs.getLast? with
                      | some patMajor =>
                          let (patCtorHd, patCtorArgs) := splitApp patMajor
                          let nFields := countTrailingFieldBvarsSpec patCtorArgs
                          match patCtorHd with
                          | .const ctorNm ctorLs =>
                              if nFields == 0 && args.length == bArgs.length then
                                let ctorApp := (Spec.Expr.const ctorNm ctorLs).appN (args.take patCtorArgs.length)
                                if !(ctorApp.eqB actMajor) then
                                  let tryK : ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) := do
                                    let (Ta, da) ← inferType ctx fuel' Γ actMajor
                                    let (uMaj, dTa) ← ensureSort ctx fuel' Γ Ta
                                    if !isLevelEquiv ctx.U uMaj .zero then
                                      throw (.err "K-rule major premise type is not in Prop")
                                    let dProp := defeqIfNeeded (.sort uMaj) (.sort .zero) Ta Ta (.succ uMaj) (.sortDF uMaj .zero) dTa
                                    let (TCtor, dCtor0) ← inferType ctx fuel' Γ ctorApp
                                    let dCtor ← convertToType ctx fuel' Γ ctorApp ctorApp TCtor Ta dCtor0
                                    let dK : ProjDeriv := .proofIrrel Ta actMajor ctorApp dProp da dCtor
                                    let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                                    let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                                    let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                                    let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                                    let dKA ← convertToType ctx fuel' Γ actMajor ctorApp Ta A dK
                                    checkSpecInstSize "tryIota.kRule" B actMajor
                                    let dAppK : ProjDeriv := .appDF pfxApp pfxApp actMajor ctorApp A B dFun dKA
                                    pure (.app pfxApp ctorApp, B.inst actMajor, dAppK)
                                  tryCachedBranch tryK
                                else pure none
                              else pure none
                          | _ => pure none
                      | none => pure none
                    else pure none
                | _ => pure none
                match kRes? with
                | some res => return some res
                | none =>
                    -- Pass 3b: 0-field structure eta on major premise (e.g. `PUnit.rec ... x`)
                    let tryZeroEta : ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) := do
                      let (Ta, da0) ← inferType ctx fuel' Γ actMajor
                      let (TaW, _, _) ← whnf ctx fuel' Γ Ta
                      let (sHd, sParams) := splitApp TaW
                      match sHd with
                      | .const sNm sLs =>
                          match ctx.lookupStruct? sNm with
                          | some r =>
                              if r.etaEligible && r.nF == 0 && sParams.length == r.nP &&
                                  sLs.length == r.nL && sLs.all (levelWF ctx.U) then
                                let ctorApp := (Spec.Expr.const r.ctor sLs).appN sParams
                                if ctorApp.eqB actMajor then
                                  throw (.err "0-field eta target already matches major premise")
                                let dE ← convertToType ctx fuel' Γ actMajor actMajor Ta TaW da0
                                let (Tca, dCA0) ← inferType ctx fuel' Γ ctorApp
                                let dCA ← convertToType ctx fuel' Γ ctorApp ctorApp Tca TaW dCA0
                                let dEta : ProjDeriv := .structEta r sLs sParams actMajor dE dCA
                                let pfxApp := (Spec.Expr.const recNm ls).appN (args.take majIdx)
                                let (Tpfx, dpfx) ← inferType ctx fuel' Γ pfxApp
                                let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ Tpfx
                                let dFun := defeqPiIfNeeded Tpfx A B pfxApp pfxApp piConv? dpfx
                                let dEtaA ← convertToType ctx fuel' Γ actMajor ctorApp TaW A dEta
                                checkSpecInstSize "tryIota.zeroEta" B actMajor
                                let dAppEta : ProjDeriv := .appDF pfxApp pfxApp actMajor ctorApp A B dFun dEtaA
                                pure (.app pfxApp ctorApp, B.inst actMajor, dAppEta)
                              else throw (.err "not a 0-field eta structure")
                          | none => throw (.err "not a structure")
                      | _ => throw (.err "major premise type not inductive")
                    tryCachedBranch tryZeroEta
termination_by fuel

/-- O(k) inside-out instantiation of a recursor equation `df` on `instArgs`:
applies each argument and immediately beta-reduces LHS and RHS lambdas before the next argument,
skipping `convertToType` whenever types already match syntactically. -/
def applyEquationToArgs (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (df : Spec.Equation) (ls : List VLevel) (instArgs : List Spec.Expr)
    (lhsI rhsI tyI : Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "applyEquationToArgs"
  | fuel' + 1 => do
      chargeCachedStep "applyEquationToArgs"
      let mut curL := lhsI
      let mut curR := rhsI
      let mut curT := tyI
      let mut dCur : ProjDeriv := .equation df.uvars df.lhs df.rhs df.type ls
      for arg in instArgs do
        let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
        let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
        let (Ta, da0) ← inferType ctx fuel' Γ arg
        let da ← convertToType ctx fuel' Γ arg arg Ta A da0
        checkSpecInstSize "applyEquationToArgs.nextT" B arg
        let nextT := B.inst arg
        let nextL := .app curL arg
        let nextR := .app curR arg
        let dApp : ProjDeriv := .appDF curL curR arg arg A B dFun da
        let (lFinal, dL?) ← match curL with
          | .lam A_l b_l =>
              let daL ← convertToType ctx fuel' Γ arg arg Ta A_l da0
              let (Bl, dbL) ← inferType ctx fuel' (A_l :: Γ) b_l
              checkSpecInstSize "applyEquationToArgs.Bl" Bl arg
              checkSpecInstSize "applyEquationToArgs.bl" b_l arg
              let lNext := b_l.inst arg
              let dBetaL : ProjDeriv := .beta A_l b_l arg Bl dbL daL
              let dBetaL' ← convertToType ctx fuel' Γ nextL lNext (Bl.inst arg) nextT dBetaL
              pure (lNext, some dBetaL')
          | _ => pure (nextL, none)
        let (rFinal, dR?) ← match curR with
          | .lam A_r b_r =>
              let daR ← convertToType ctx fuel' Γ arg arg Ta A_r da0
              let (Br, dbR) ← inferType ctx fuel' (A_r :: Γ) b_r
              checkSpecInstSize "applyEquationToArgs.Br" Br arg
              checkSpecInstSize "applyEquationToArgs.br" b_r arg
              let rNext := b_r.inst arg
              let dBetaR : ProjDeriv := .beta A_r b_r arg Br dbR daR
              let dBetaR' ← convertToType ctx fuel' Γ nextR rNext (Br.inst arg) nextT dBetaR
              pure (rNext, some dBetaR')
          | _ => pure (nextR, none)
        let dStep1 := match dL? with
          | none => dApp
          | some dL => ProjDeriv.trans lFinal nextL nextR nextT (.symm nextL lFinal nextT dL) dApp
        dCur := match dR? with
          | none => dStep1
          | some dR => ProjDeriv.trans lFinal nextR rFinal nextT dStep1 dR
        curL := lFinal
        curR := rFinal
        curT := nextT
      pure (curL, curR, curT, dCur)
termination_by fuel

/-- Left-associative `whnfCore` loop maintaining a SINGLE fixed type `curT`:
`dAcc : Γ ⊢ orig ≡ cur : curT`. Stops immediately without re-inferring `cur` on termination. -/
def whnfCoreLoop (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (orig cur curT : Spec.Expr) (dAcc : ProjDeriv) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "whnfCore"
  | fuel' + 1 => do
      chargeCachedStep "whnfCoreLoop"
      let cache ← getReconCache
      match cache.whnfCore.get? ⟨Γ, cur⟩ with
      | some (eW, TW, dW) =>
          if eW.eqB cur then
            pure (cur, curT, dAcc)
          else
            let dW' ← convertToType ctx fuel' Γ cur eW TW curT dW
            pure (eW, curT, .trans orig cur eW curT dAcc dW')
      | none =>
          match ← whnfCoreStep ctx fuel' Γ cur with
          | none => pure (cur, curT, dAcc)
          | some (next, TStep, dStep0) =>
              let dStep ← convertToType ctx fuel' Γ cur next TStep curT dStep0
              whnfCoreLoop ctx fuel' Γ orig next curT (.trans orig cur next curT dAcc dStep)
termination_by fuel

/-- Weak-head normalization WITHOUT top-level delta unfolding (memoized per minimal closed `(Γ', e)`). -/
def whnfCore (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) := do
  let Γ' := trimCtx1 Γ e
  let cache ← getReconCache
  if let some hit := cache.whnfCore.get? ⟨Γ', e⟩ then
    return hit
  match fuel with
  | 0 => throwDepthExhausted "whnfCore"
  | fuel' + 1 => do
      chargeCachedStep "whnfCore"
      let res ← match ← whnfCoreStep ctx fuel' Γ' e with
        | none =>
            let (T, d) ← inferType ctx fuel' Γ' e
            pure (e, T, d)
        | some (e1, T1, d1) =>
            whnfCoreLoop ctx fuel' Γ' e e1 T1 d1
      modifyReconCache fun c => { c with whnfCore := c.whnfCore.insert ⟨Γ', e⟩ res }
      return res
termination_by fuel

/-- Left-associative full `whnf` loop (`whnfCore` + `unfoldDeltaHead`) preserving a SINGLE type `curT`. -/
def whnfLoop (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (orig cur curT : Spec.Expr) (dAcc : ProjDeriv) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "whnf"
  | fuel' + 1 => do
      chargeCachedStep "whnfLoop"
      let cache ← getReconCache
      match cache.whnf.get? ⟨Γ, cur⟩ with
      | some (eW, TW, dW) =>
          if eW.eqB cur then
            pure (cur, curT, dAcc)
          else
            let dW' ← convertToType ctx fuel' Γ cur eW TW curT dW
            pure (eW, curT, .trans orig cur eW curT dAcc dW')
      | none =>
          let (w, Tw, dCore0) ← whnfCore ctx fuel' Γ cur
          let (cur', dAcc') ←
            if cur.eqB w then pure (cur, dAcc)
            else
              let dCore ← convertToType ctx fuel' Γ cur w Tw curT dCore0
              pure (w, .trans orig cur w curT dAcc dCore)
          match ← unfoldDeltaHead ctx fuel' Γ cur' with
          | none => pure (cur', curT, dAcc')
          | some (next, TStep, dDelta0) =>
              let dDelta ← convertToType ctx fuel' Γ cur' next TStep curT dDelta0
              whnfLoop ctx fuel' Γ orig next curT (.trans orig cur' next curT dAcc' dDelta)
termination_by fuel

/-- Full weak-head normalization (memoized per minimal closed `(Γ', e)`, keeping ONE type along reduction). -/
def whnf (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × ProjDeriv) := do
  let Γ' := trimCtx1 Γ e
  let cache ← getReconCache
  if let some hit := cache.whnf.get? ⟨Γ', e⟩ then
    return hit
  match fuel with
  | 0 => throwDepthExhausted "whnf"
  | fuel' + 1 => do
      chargeCachedStep "whnf"
      let (w0, T0, d0) ← whnfCore ctx fuel' Γ' e
      let res ← match ← unfoldDeltaHead ctx fuel' Γ' w0 with
        | none => pure (w0, T0, d0)
        | some (next, TStep, dDelta0) =>
            if e.eqB w0 then
              whnfLoop ctx fuel' Γ' e next TStep dDelta0
            else
              let dDelta ← convertToType ctx fuel' Γ' w0 next TStep T0 dDelta0
              whnfLoop ctx fuel' Γ' e next T0 (.trans e w0 next T0 d0 dDelta)
      modifyReconCache fun c => { c with whnf := c.whnf.insert ⟨Γ', e⟩ res }
      return res
termination_by fuel

/-- Reduce `A`'s type to `.sort u`: proves `Γ ⊢ A ≡ A : .sort u` (memoized per minimal closed `(Γ', A)`). -/
def ensureSort (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (A : Spec.Expr) :
    ProjReconM (VLevel × ProjDeriv) := do
  let Γ' := trimCtx1 Γ A
  let cache ← getReconCache
  if let some hit := cache.sort.get? ⟨Γ', A⟩ then
    return hit
  match fuel with
  | 0 => throwDepthExhausted "ensureSort"
  | fuel' + 1 => do
      chargeCachedStep "ensureSort"
      let (TA, dA) ← inferType ctx fuel' Γ' A
      let res ← match TA with
        | .sort u => pure (u, dA)
        | _ =>
            let (Tw, TTw, dTw) ← whnf ctx fuel' Γ' TA
            match Tw with
            | .sort u =>
                match TTw with
                | .sort uTop => pure (u, .defeqDF TA (.sort u) A A uTop dTw dA)
                | _ =>
                    let (uTop, _) ← ensureSort ctx fuel' Γ' TA
                    let dTw' ← convertToType ctx fuel' Γ' TA (.sort u) TTw (.sort uTop) dTw
                    pure (u, .defeqDF TA (.sort u) A A uTop dTw' dA)
            | _ => throw (.err "expected a type (Sort u)")
      modifyReconCache fun c => { c with sort := c.sort.insert ⟨Γ', A⟩ res }
      return res
termination_by fuel

/-- O(1) fast path for reducing `T` to `.forallE A B` when a reflexivity proof for already-Pi `T`
is not needed (matches `BoundedReconstruct.ensurePiEqB`, avoiding redundant `ensureSort` traversals
on every curried function application). -/
def ensurePiFast (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (T : Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × Option (VLevel × ProjDeriv)) :=
  match T with
  | .forallE A B => pure (A, B, none)
  | _ =>
      match fuel with
      | 0 => throwDepthExhausted "ensurePiFast"
      | fuel' + 1 => do
          let (A, B, u, d) ← ensurePi ctx fuel' Γ T
          pure (A, B, some (u, d))
termination_by fuel

/-- Reduce a type `T` to `.forallE A B`: returns `(A, B, u, d : Γ ⊢ T ≡ .forallE A B : .sort u)`
(memoized per `(Γ, T)`). Used when a reflexivity proof of `T : Sort u` is needed (e.g. `buildProjEq`). -/
def ensurePi (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (T : Spec.Expr) :
    ProjReconM (Spec.Expr × Spec.Expr × VLevel × ProjDeriv) := do
  let Γ' := trimCtx1 Γ T
  let cache ← getReconCache
  if let some hit := cache.pi.get? ⟨Γ', T⟩ then
    return hit
  match fuel with
  | 0 => throwDepthExhausted "ensurePi"
  | fuel' + 1 => do
      chargeCachedStep "ensurePi"
      let res ← match T with
        | .forallE A B =>
            let (u, dT) ← ensureSort ctx fuel' Γ' T
            pure (A, B, u, dT)
        | _ =>
            let (Tw, TTw, dTw) ← whnf ctx fuel' Γ' T
            match Tw with
            | .forallE A B =>
                match TTw with
                | .sort u => pure (A, B, u, dTw)
                | _ =>
                    let (u, _) ← ensureSort ctx fuel' Γ' T
                    let dTw' ← convertToType ctx fuel' Γ' T Tw TTw (.sort u) dTw
                    pure (A, B, u, dTw')
            | _ => throw (.err "expected a Pi type")
      modifyReconCache fun c => { c with pi := c.pi.insert ⟨Γ', T⟩ res }
      return res
termination_by fuel

/-- Build a `projEq` or `projEqProp` derivation for
`Γ ⊢ .proj tn i s1 ≡ .proj tn i s2 : fieldTy`: the structure type is typed at its type
former's declared sort `r.lT.inst ls`, and the constructor's declared type is walked literally
over the parameters and the earlier projections (each step a product, as the record's literal
telescope guarantees). -/
def buildProjEq (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (tn : Lean.Name) (i : Nat) (s1 s2 : Spec.Expr)
    (dSOpt : Option (Spec.Expr × ProjDeriv)) :
    ProjReconM (Spec.Expr × ProjDeriv) :=
  match fuel with
  | 0 => throwDepthExhausted "buildProjEq"
  | fuel' + 1 => do
      chargeCachedStep "buildProjEq"
      let some r := ctx.lookupStruct? tn
        | throw (.err s!"projection on non-structure or undeclared inductive '{tn}'")
      if i ≥ r.nF then
        throw (.err s!"projection index {i} out of range for '{tn}' (nF={r.nF})")
      let (Ts, dS0) ← match dSOpt with
        | some p => pure p
        | none =>
            if s1.eqB s2 then inferType ctx fuel' Γ s1
            else
              let (T1, _) ← inferType ctx fuel' Γ s1
              let d12 ← isDefEq ctx fuel' Γ s1 s2 T1
              pure (T1, d12)
      -- Reduce Ts to `(.const tn ls).appN (params ++ indices)`
      let (structTy, structSort, dTsW) ← whnf ctx fuel' Γ Ts
      let (stHd, stArgs) := splitApp structTy
      let (ls, params, indices) ← match stHd with
        | .const cNm ls =>
            if cNm != tn then
              throw (.err s!"projection structure mismatch: expected '{tn}', got '{cNm}'")
            else if ls.length != r.nL || !ls.all (levelWF ctx.U) then
              throw (.err s!"projection universe arity mismatch for '{tn}'")
            else if stArgs.length != r.nP + r.nI then
              throw (.err s!"projection argument count mismatch for '{tn}'")
            else
              pure (ls, stArgs.take r.nP, stArgs.drop r.nP)
        | _ => throw (.err s!"projection target does not have inductive head '{tn}'")
      -- The structure type at its former's declared sort, as the kernel infers it.
      let structLvl := r.lT.inst ls
      let (structLvl0, dStructTy0) ← ensureSort ctx fuel' Γ structTy
      let dStructTy ← convertToType ctx fuel' Γ structTy structTy (.sort structLvl0)
        (.sort structLvl) dStructTy0
      let dS ←
        if Ts.eqB structTy then pure dS0
        else
          let uConv ← match structSort with
            | .sort u => pure u
            | _ => pure structLvl0
          let dTsW' ← convertToType ctx fuel' Γ Ts structTy structSort (.sort uConv) dTsW
          pure (.defeqDF Ts structTy s1 s2 uConv dTsW' dS0)
      -- A literal step of the constructor's declared type: a product.
      let litStep (cur : Spec.Expr) : ProjReconM (Spec.Expr × Spec.Expr) :=
        match cur with
        | .forallE D B => pure (D, B)
        | _ => throw (.err s!"projection '{tn}.{i}': constructor type is not a literal telescope")
      -- Walk `r.nP` parameters along `r.ctorTy.instL ls`
      let mut cur := r.ctorTy.instL ls
      for p in params do
        let (_, B) ← litStep cur
        checkSpecInstSize "buildProjEq.param" B p
        cur := B.inst p
      match buildNeverZero? structLvl with
      | some nz =>
          -- Unrestricted non-Prop structure (`projEq`)
          for j in [:i] do
            let (_, B) ← litStep cur
            checkSpecInstSize "buildProjEq.field" B (.proj tn j s1)
            cur := B.inst (.proj tn j s1)
          let (fieldTy, finalBody) ← litStep cur
          let (fieldLvl, dFieldTy) ← ensureSort ctx fuel' Γ fieldTy
          pure (fieldTy, .projEq r i ls params indices s1 s2 fieldLvl fieldTy finalBody
            dStructTy dS dFieldTy nz)
      | none =>
          -- Guarded potentially-Prop structure (`projEqProp`)
          let mut props : Array (Option ProjDeriv) := #[]
          for j in [:i] do
            let (D, B) ← litStep cur
            if !B.hasLooseBVar 0 then
              props := props.push none
            else
              let (uD, dD) ← ensureSort ctx fuel' Γ D
              if !isLevelEquiv ctx.U uD .zero then
                throw (.err s!"Prop-structure projection '{tn}.{i}' depends on non-Prop field {j}")
              props := props.push
                (some (defeqIfNeeded (.sort uD) (.sort .zero) D D (.succ uD) (.sortDF uD .zero) dD))
            checkSpecInstSize "buildProjEq.propField" B (.proj tn j s1)
            cur := B.inst (.proj tn j s1)
          let (fieldTy, finalBody) ← litStep cur
          let (fieldLvl, dFieldTy) ← ensureSort ctx fuel' Γ fieldTy
          if !isLevelEquiv ctx.U fieldLvl .zero then
            throw (.err s!"Prop-structure projection '{tn}.{i}' produces non-Prop field")
          pure (fieldTy, .projEqProp r i ls params indices s1 s2 fieldLvl fieldTy finalBody
            dStructTy dS props.toList dFieldTy)
termination_by fuel

/-- Infer type `T` and build reflexivity derivation `Γ ⊢ e ≡ e : T` (memoized per minimal closed `(Γ', e)`). -/
def inferType (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e : Spec.Expr) :
    ProjReconM (Spec.Expr × ProjDeriv) := do
  match e with
  | .bvar i =>
      chargeCachedStep "inferType"
      match lookupCtx Γ i with
      | some ty => return (ty, .bvar i ty)
      | none => throw (.err s!"unbound variable {i} at depth {Γ.length}")
  | .sort l =>
      chargeCachedStep "inferType"
      if levelWF ctx.U l then return (.sort (.succ l), .sortDF l l)
      else throw (.err "universe level out of scope")
  | _ =>
      let Γ' := trimCtx1 Γ e
      let cache ← getReconCache
      if let some hit := cache.infer.get? ⟨Γ', e⟩ then
        return hit
      match fuel with
      | 0 => throwDepthExhausted "inferType"
      | fuel' + 1 => do
        chargeCachedStep "inferType"
        checkSpecExprSize "inferType" e
        let res ← match e with
          | .bvar i =>
              match lookupCtx Γ' i with
              | some ty => pure (ty, .bvar i ty)
              | none => throw (.err s!"unbound variable {i} at depth {Γ'.length}")
          | .sort l =>
              if levelWF ctx.U l then pure (.sort (.succ l), .sortDF l l)
              else throw (.err "universe level out of scope")
          | .const c ls =>
              match ctx.env.lookup c with
              | none => throw (.err s!"undeclared constant '{c}'")
              | some ci =>
                  if !Spec.constAllowed .safe ci then
                    throw (.err s!"disallowed constant '{c}'")
                  else if ls.length != ci.uvars || !ls.all (levelWF ctx.U) then
                    throw (.err s!"universe arity/scope mismatch for '{c}'")
                  else
                    pure (ci.type.instL ls, .constDF c ci.uvars ci.type ls ls)
          | .app f a => do
              let (Tf, df0) ← inferType ctx fuel' Γ' f
              let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ' Tf
              let df := defeqPiIfNeeded Tf A B f f piConv? df0
              let (Ta, da0) ← inferType ctx fuel' Γ' a
              let da ← convertToType ctx fuel' Γ' a a Ta A da0
              checkSpecInstSize "inferType.app" B a
              pure (B.inst a, .appDF f f a a A B df da)
          | .lam A b => do
              let (uA, dA) ← ensureSort ctx fuel' Γ' A
              let (B, db) ← inferType ctx fuel' (A :: Γ') b
              pure (.forallE A B, .lamDF A A b b B uA dA db)
          | .forallE A b => do
              let (uA, dA) ← ensureSort ctx fuel' Γ' A
              let (vB, db) ← ensureSort ctx fuel' (A :: Γ') b
              pure (.sort (.imax uA vB), .forallEDF A A b b uA vB dA db)
          | .proj tn i s =>
              buildProjEq ctx fuel' Γ' tn i s s none
          | .letE _ _ _ => throw (.err "unsupported letE in proj reconstructor")
          | .lit (.natVal n) =>
              if ctx.compactNatLit && ctx.hasNatInduct then
                pure (natExpr, .natLitRefl n)
              else
                throw (.err "Nat literal requires Prelude Nat inductive in compact natlit mode")
          | .lit (.strVal s) =>
              if ctx.litMode.allowsCompactStr then
                match ← tryCertifyStrLit ctx fuel' with
                | some _ => pure (strExpr, .strLitRefl s)
                | none =>
                    let (exp, dE) ← expandStrLit ctx fuel' Γ s
                    pure (strExpr, .trans (.lit (.strVal s)) exp (.lit (.strVal s)) strExpr
                      dE (.symm (.lit (.strVal s)) exp strExpr dE))
              else
                throw (.err "unsupported string literal in proj reconstructor")
        modifyReconCache fun c => { c with infer := c.infer.insert ⟨Γ', e⟩ res }
        return res
termination_by fuel

/-- Speculatively prove `Γ ⊢ w1 ≡ w2 : T` by comparing arguments of the exact same constant head
without unfolding it (e.g. `Nat.add n (OfNat.ofNat Nat 1 _) =?= Nat.add n 1`). -/
def compareSameHeadArgs (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (w1 w2 T : Spec.Expr) (uT : VLevel) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "compareSameHeadArgs"
  | fuel' + 1 => do
      chargeCachedStep "compareSameHeadArgs"
      let (hd1, args1) := splitApp w1
      let (hd2, args2) := splitApp w2
      match hd1, hd2 with
      | .const c1 ls1, .const c2 ls2 =>
          if c1 == c2 && args1.length == args2.length && levelsEquiv ctx.U ls1 ls2 then
            match ctx.env.lookup c1 with
            | some ci =>
                if Spec.constAllowed .safe ci && ls1.length == ci.uvars then
                  let mut curL : Spec.Expr := .const c1 ls1
                  let mut curR : Spec.Expr := .const c2 ls2
                  let mut curT : Spec.Expr := ci.type.instL ls1
                  let mut dCur : ProjDeriv := .constDF c1 ci.uvars ci.type ls1 ls2
                  for (a1, a2) in args1.zip args2 do
                    let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
                    let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
                    let da ← isDefEq ctx fuel' Γ a1 a2 A
                    dCur := .appDF curL curR a1 a2 A B dFun da
                    curL := .app curL a1
                    curR := .app curR a2
                    checkSpecInstSize "compareSameHeadArgs" B a1
                    curT := B.inst a1
                  if curT.eqB T then pure dCur
                  else
                    let dConv ← isDefEq ctx fuel' Γ curT T (.sort uT)
                    pure (.defeqDF curT T w1 w2 uT dConv dCur)
                else throw (.err s!"constant '{c1}' mismatch")
            | none => throw (.err s!"undeclared constant '{c1}'")
          else throw (.err "different heads in compareSameHeadArgs")
      | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
          if tn1 == tn2 && i1 == i2 && args1.length == args2.length then
            let (Ts1, dS1) ← inferType ctx fuel' Γ s1
            let dS ← if s1.eqB s2 then pure dS1 else isDefEq ctx fuel' Γ s1 s2 Ts1
            let (fieldTy, dProj) ← buildProjEq ctx fuel' Γ tn1 i1 s1 s2 (some (Ts1, dS))
            let mut curL : Spec.Expr := .proj tn1 i1 s1
            let mut curR : Spec.Expr := .proj tn2 i2 s2
            let mut curT : Spec.Expr := fieldTy
            let mut dCur : ProjDeriv := dProj
            for (a1, a2) in args1.zip args2 do
              let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ curT
              let dFun := defeqPiIfNeeded curT A B curL curR piConv? dCur
              let da ← isDefEq ctx fuel' Γ a1 a2 A
              dCur := .appDF curL curR a1 a2 A B dFun da
              curL := .app curL a1
              curR := .app curR a2
              checkSpecInstSize "compareSameHeadArgs.proj" B a1
              curT := B.inst a1
            if curT.eqB T then pure dCur
            else
              let dConv ← isDefEq ctx fuel' Γ curT T (.sort uT)
              pure (.defeqDF curT T w1 w2 uT dConv dCur)
          else throw (.err "different proj heads in compareSameHeadArgs")
      | _, _ => throw (.err "non-constant heads in compareSameHeadArgs")
termination_by fuel

/-- Compose a side reduction step `dStep : Γ ⊢ cur ≡ next : TStep` onto an optional accumulated
chain `chain? : Option (TPrev × (Γ ⊢ orig ≡ cur : TPrev))`, preserving `TPrev` without converting
to the outer `isDefEq` target type at intermediate steps. -/
def composeSideChain (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (orig cur next TStep : Spec.Expr) (chain? : Option (Spec.Expr × ProjDeriv))
    (dStep : ProjDeriv) : ProjReconM (Option (Spec.Expr × ProjDeriv)) :=
  match fuel with
  | 0 => throwDepthExhausted "composeSideChain"
  | fuel' + 1 =>
      match chain? with
      | none => pure (some (TStep, dStep))
      | some (TPrev, dPrev) => do
          let dStep' ← convertToType ctx fuel' Γ cur next TStep TPrev dStep
          pure (some (TPrev, .trans orig cur next TPrev dPrev dStep'))
termination_by fuel

/-- Stitch optional left/right side chains (each at its own type `T1` / `T2`) around
`dMid : Γ ⊢ w1 ≡ w2 : T`, converting each side chain to `T` at most ONCE. -/
def stitchSideChains (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (e1 w1 w2 e2 T : Spec.Expr) (uT : VLevel)
    (c1? : Option (Spec.Expr × ProjDeriv)) (dMid : ProjDeriv)
    (c2? : Option (Spec.Expr × ProjDeriv)) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "stitchSideChains"
  | fuel' + 1 => do
      let dLeft ← match c1? with
        | none => pure dMid
        | some (T1, d1) =>
            let d1T ← if T1.eqB T then pure d1
              else if let some dS := convertSortDirect? ctx.U T1 T e1 w1 d1 then pure dS
              else
                let dC ← isDefEq ctx fuel' Γ T1 T (.sort uT)
                pure (.defeqDF T1 T e1 w1 uT dC d1)
            pure (.trans e1 w1 w2 T d1T dMid)
      match c2? with
      | none => pure dLeft
      | some (T2, d2) =>
          let d2T ← if T2.eqB T then pure d2
            else if let some dS := convertSortDirect? ctx.U T2 T e2 w2 d2 then pure dS
            else
              let dC ← isDefEq ctx fuel' Γ T2 T (.sort uT)
              pure (.defeqDF T2 T e2 w2 uT dC d2)
          pure (.trans e1 w2 e2 T dLeft (.symm e2 w2 T d2T))
termination_by fuel

/-- Unified Lean-kernel lazy-delta loop driving `isDefEq` via `ReconBudget.decideLazyDelta`.
Maintains independent side chains `c1? : Option (T1 × (Γ ⊢ e1 ≡ cur1 : T1))` and
`c2? : Option (T2 × (Γ ⊢ e2 ≡ cur2 : T2))` (matching `BoundedReconstruct.SideChain`), converting
to the target type `T` ONLY ONCE at the end instead of on every intermediate step. -/
def isDefEqLazyDelta (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (e1 e2 T : Spec.Expr) (uT : VLevel)
    (cur1 cur2 : Spec.Expr)
    (c1? c2? : Option (Spec.Expr × ProjDeriv)) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "isDefEqLazyDelta"
  | fuel' + 1 => do
      chargeCachedStep "isDefEqLazyDelta"
      -- 1. Reduce both sides by `whnfCore` ONLY (no top-level delta unfolding)
      let (w1, Tw1, dw1) ← whnfCore ctx fuel' Γ cur1
      let c1?' ←
        if cur1.eqB w1 then pure c1?
        else composeSideChain ctx fuel' Γ e1 cur1 w1 Tw1 c1? dw1
      let (w2, Tw2, dw2) ← whnfCore ctx fuel' Γ cur2
      let c2?' ←
        if cur2.eqB w2 then pure c2?
        else composeSideChain ctx fuel' Γ e2 cur2 w2 Tw2 c2? dw2
      -- 2. Syntactic match after `whnfCore`
      if w1.eqB w2 then
        match c1?', c2?' with
        | some (T1, d1), none =>
            if T1.eqB T then return d1
            if let some d := convertSortDirect? ctx.U T1 T e1 e2 d1 then return d
            let dC ← isDefEq ctx fuel' Γ T1 T (.sort uT)
            return .defeqDF T1 T e1 e2 uT dC d1
        | none, some (T2, d2) =>
            let dSym := ProjDeriv.symm e2 e1 T2 d2
            if T2.eqB T then return dSym
            if let some d := convertSortDirect? ctx.U T2 T e1 e2 dSym then return d
            let dC ← isDefEq ctx fuel' Γ T2 T (.sort uT)
            return .defeqDF T2 T e1 e2 uT dC dSym
        | some (T1, d1), some (T2, d2) =>
            let d1T ← if T1.eqB T then pure d1
              else if let some dS := convertSortDirect? ctx.U T1 T e1 w1 d1 then pure dS
              else
                let dC ← isDefEq ctx fuel' Γ T1 T (.sort uT)
                pure (.defeqDF T1 T e1 w1 uT dC d1)
            let d2T ← if T2.eqB T then pure d2
              else if let some dS := convertSortDirect? ctx.U T2 T e2 w1 d2 then pure dS
              else
                let dC ← isDefEq ctx fuel' Γ T2 T (.sort uT)
                pure (.defeqDF T2 T e2 w1 uT dC d2)
            return .trans e1 w1 e2 T d1T (.symm e2 w1 T d2T)
        | none, none =>
            let (T1, d1) ← inferType ctx fuel' Γ e1
            if let some d := convertSortDirect? ctx.U T1 T e1 e2 d1 then return d
            let dConv ← isDefEq ctx fuel' Γ T1 T (.sort uT)
            return .defeqDF T1 T e1 e2 uT dConv d1
      -- 2b. Compact string literal vs `String.ofList ...`: expand the literal BEFORE delta-unfolding
      -- `String.ofList` so `compareSameHeadArgs` can compare character lists directly without
      -- triggering UTF-8 ByteArray unfolding in Prelude `String.ofList`.
      if ctx.litMode.allowsCompactStr then
        match w1, w2 with
        | .lit (.strVal s), _ =>
            if (splitApp w2).1 == .const Spec.stringOfListName [] then
              let (exp, dExp) ← expandStrLit ctx fuel' Γ s
              let c1Next? ← composeSideChain ctx fuel' Γ e1 w1 exp strExpr c1?' dExp
              return ← isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT exp w2 c1Next? c2?'
        | _, .lit (.strVal s) =>
            if (splitApp w1).1 == .const Spec.stringOfListName [] then
              let (exp, dExp) ← expandStrLit ctx fuel' Γ s
              let c2Next? ← composeSideChain ctx fuel' Γ e2 w2 exp strExpr c2?' dExp
              return ← isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT w1 exp c1?' c2Next?
        | _, _ => pure ()
      -- 3. Unified lazy-delta decision (preferring struct-projection heads and immediate
      -- non-recursive case-splitters on ctors over regular definitions)
      let left? := ctx.deltaHeadInfo? w1
      let right? := ctx.deltaHeadInfo? w2
      let same := ctx.sameConstArityLevels w1 w2
      let rawDecision := decideLazyDelta left? right? same
      let isFastDelta (e : Spec.Expr) : Bool :=
        (match (splitApp e).1 with | .proj _ _ _ => true | _ => false) ||
        ctx.isNonRecElimOnCtor e
      let decision : Option DeltaChoice :=
        match rawDecision with
        | some .unfoldLeft =>
            if right?.isSome && isFastDelta w2 && !isFastDelta w1 then
              some .unfoldRight
            else rawDecision
        | some .unfoldRight =>
            if left?.isSome && isFastDelta w1 && !isFastDelta w2 then
              some .unfoldLeft
            else rawDecision
        | _ => rawDecision
      match decision with
      | none =>
          -- Neither side has a delta head -> structural comparison + eta/structEta
          let dMid ← isDefEqWHNF ctx fuel' Γ w1 w2 T uT
          stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
      | some .tryArgsThenUnfoldBoth =>
          -- Same delta constant head: try comparing arguments FIRST under a bounded speculative cap
          match ← tryCachedBranchCapped defaultSpeculativeArgBudget (compareSameHeadArgs ctx fuel' Γ w1 w2 T uT) with
          | some dMid =>
              stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
          | none =>
              -- Arguments not directly equal -> unfold BOTH sides one step and repeat
              let (next1, c1Next?) ← match ← unfoldDeltaHead ctx fuel' Γ w1 with
                | some (n1, Tn1, dn1) =>
                    let cn ← composeSideChain ctx fuel' Γ e1 w1 n1 Tn1 c1?' dn1
                    pure (n1, cn)
                | none => pure (w1, c1?')
              let (next2, c2Next?) ← match ← unfoldDeltaHead ctx fuel' Γ w2 with
                | some (n2, Tn2, dn2) =>
                    let cn ← composeSideChain ctx fuel' Γ e2 w2 n2 Tn2 c2?' dn2
                    pure (n2, cn)
                | none => pure (w2, c2?')
              if next1.eqB w1 && next2.eqB w2 then
                let dMid ← isDefEqWHNF ctx fuel' Γ w1 w2 T uT
                stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
              else
                isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT next1 next2 c1Next? c2Next?
      | some .unfoldLeft =>
          match ← unfoldDeltaHead ctx fuel' Γ w1 with
          | some (n1, Tn1, dn1) =>
              let c1Next? ← composeSideChain ctx fuel' Γ e1 w1 n1 Tn1 c1?' dn1
              isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT n1 w2 c1Next? c2?'
          | none =>
              let dMid ← isDefEqWHNF ctx fuel' Γ w1 w2 T uT
              stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
      | some .unfoldRight =>
          match ← unfoldDeltaHead ctx fuel' Γ w2 with
          | some (n2, Tn2, dn2) =>
              let c2Next? ← composeSideChain ctx fuel' Γ e2 w2 n2 Tn2 c2?' dn2
              isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT w1 n2 c1?' c2Next?
          | none =>
              let dMid ← isDefEqWHNF ctx fuel' Γ w1 w2 T uT
              stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
      | some .unfoldBoth =>
          let (next1, c1Next?) ← match ← unfoldDeltaHead ctx fuel' Γ w1 with
            | some (n1, Tn1, dn1) =>
                let cn ← composeSideChain ctx fuel' Γ e1 w1 n1 Tn1 c1?' dn1
                pure (n1, cn)
            | none => pure (w1, c1?')
          let (next2, c2Next?) ← match ← unfoldDeltaHead ctx fuel' Γ w2 with
            | some (n2, Tn2, dn2) =>
                let cn ← composeSideChain ctx fuel' Γ e2 w2 n2 Tn2 c2?' dn2
                pure (n2, cn)
            | none => pure (w2, c2?')
          if next1.eqB w1 && next2.eqB w2 then
            let dMid ← isDefEqWHNF ctx fuel' Γ w1 w2 T uT
            stitchSideChains ctx fuel' Γ e1 w1 w2 e2 T uT c1?' dMid c2?'
          else
            isDefEqLazyDelta ctx fuel' Γ e1 e2 T uT next1 next2 c1Next? c2Next?
termination_by fuel

/-- Build `Γ ⊢ e1 ≡ e2 : T` where `T` is expected to be the common type
(memoized on success over the minimal closed context prefix `Γ'`). -/
def isDefEq (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr) (e1 e2 T : Spec.Expr) :
    ProjReconM ProjDeriv := do
  let Γ' := trimCtx3 Γ e1 e2 T
  let cache ← getReconCache
  let dkey : ProjDefEqKey := ⟨Γ', e1, e2, T⟩
  if let some hit := cache.defEq.get? dkey then
    return hit
  match fuel with
  | 0 => throwDepthExhausted "isDefEq"
  | fuel' + 1 => do
      chargeCachedStep "isDefEq"
      checkSpecExprSize "isDefEq.lhs" e1
      checkSpecExprSize "isDefEq.rhs" e2
      let res ← do
        -- Fast path: syntactically equal terms
        if e1.eqB e2 then
          let (T1, d1) ← inferType ctx fuel' Γ' e1
          if let some d := convertSortDirect? ctx.U T1 T e1 e2 d1 then pure d
          else
            let (uT, _) ← ensureSort ctx fuel' Γ' T
            let dConv ← isDefEq ctx fuel' Γ' T1 T (.sort uT)
            pure (.defeqDF T1 T e1 e2 uT dConv d1)
        else
          -- Fast path: two sorts with equivalent levels
          match e1, e2 with
          | .sort l1, .sort l2 =>
              if isLevelEquiv ctx.U l1 l2 then
                let dS : ProjDeriv := .sortDF l1 l2
                if let some d := convertSortDirect? ctx.U (.sort (.succ l1)) T e1 e2 dS then pure d
                else
                  let (uT, _) ← ensureSort ctx fuel' Γ' T
                  let dConv ← isDefEq ctx fuel' Γ' (.sort (.succ l1)) T (.sort uT)
                  pure (.defeqDF (.sort (.succ l1)) T e1 e2 uT dConv dS)
              else throw (.err "unequal universe levels")
          | _, _ =>
              -- Compute `ensureSort T` ONCE (memoized!) and check early proof irrelevance before unfolding
              let (uT, dT) ← ensureSort ctx fuel' Γ' T
              let mayBeProof : Bool :=
                (match e1 with | .sort _ | .forallE _ _ => false | _ => true) &&
                (match e2 with | .sort _ | .forallE _ _ => false | _ => true)
              let piRes? ←
                if mayBeProof && isLevelEquiv ctx.U uT .zero then
                  match ← tryCachedBranch (inferType ctx fuel' Γ' e1) with
                  | some (T1, d10) =>
                      match ← tryCachedBranch (inferType ctx fuel' Γ' e2) with
                      | some (T2, d20) =>
                          let dTProp := defeqIfNeeded (.sort uT) (.sort .zero) T T (.succ uT) (.sortDF uT .zero) dT
                          let d1 ← if T1.eqB T then pure d10
                                   else
                                     let dC ← isDefEq ctx fuel' Γ' T1 T (.sort uT)
                                     pure (.defeqDF T1 T e1 e1 uT dC d10)
                          let d2 ← if T2.eqB T then pure d20
                                   else
                                     let dC ← isDefEq ctx fuel' Γ' T2 T (.sort uT)
                                     pure (.defeqDF T2 T e2 e2 uT dC d20)
                          pure (some (.proofIrrel T e1 e2 dTProp d1 d2))
                      | none => pure none
                  | none => pure none
                else pure none
              match piRes? with
              | some d => pure d
              | none =>
                  -- Lazy-delta comparison (whnfCore -> same-head args -> height-ordered unfolding -> structural)
                  isDefEqLazyDelta ctx fuel' Γ' e1 e2 T uT e1 e2 none none
      modifyReconCache fun c => { c with defEq := c.defEq.insert dkey res }
      return res
termination_by fuel

/-- Compare two already-WHNF expressions `w1, w2` (neither delta-headed) at type `T : Sort uT`. -/
def isDefEqWHNF (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (w1 w2 T : Spec.Expr) (uT : VLevel) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "isDefEqWHNF"
  | fuel' + 1 => do
      chargeCachedStep "isDefEqWHNF"
      match w1, w2 with
      | .sort l1, .sort l2 =>
          if isLevelEquiv ctx.U l1 l2 then
            let dS : ProjDeriv := .sortDF l1 l2
            if let some d := convertSortDirect? ctx.U (.sort (.succ l1)) T w1 w2 dS then return d
            let dConv ← isDefEq ctx fuel' Γ (.sort (.succ l1)) T (.sort uT)
            return defeqIfNeeded (.sort (.succ l1)) T w1 w2 uT dConv dS
          else throw (.err "unequal universe levels")
      | .const c1 ls1, .const c2 ls2 =>
          if c1 == c2 && levelsEquiv ctx.U ls1 ls2 then
            match ctx.env.lookup c1 with
            | some ci =>
                if Spec.constAllowed .safe ci && ls1.length == ci.uvars then
                  let dC : ProjDeriv := .constDF c1 ci.uvars ci.type ls1 ls2
                  if (ci.type.instL ls1).eqB T then return dC
                  let dConv ← isDefEq ctx fuel' Γ (ci.type.instL ls1) T (.sort uT)
                  return .defeqDF (ci.type.instL ls1) T w1 w2 uT dConv dC
                else throw (.err s!"constant '{c1}' mismatch")
            | none => throw (.err s!"undeclared constant '{c1}'")
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .app f1 a1, .app f2 a2 =>
          -- Fast spine check when heads are equal non-delta constants
          if ctx.sameConstArityLevels w1 w2 then
            match ← tryCachedBranch (compareSameHeadArgs ctx fuel' Γ w1 w2 T uT) with
            | some d => return d
            | none => tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
          else
            match ← tryCachedBranch (inferType ctx fuel' Γ f1) with
            | some (Tf1, _) =>
                match ← tryCachedBranch (ensurePiFast ctx fuel' Γ Tf1) with
                | some (A, B, _) =>
                    match ← tryCachedBranch (isDefEq ctx fuel' Γ f1 f2 (.forallE A B)) with
                    | some df =>
                        match ← tryCachedBranch (isDefEq ctx fuel' Γ a1 a2 A) with
                        | some da =>
                            let dApp : ProjDeriv := .appDF f1 f2 a1 a2 A B df da
                            checkSpecInstSize "isDefEqWHNF.app" B a1
                            if (B.inst a1).eqB T then return dApp
                            let dConv ← isDefEq ctx fuel' Γ (B.inst a1) T (.sort uT)
                            return .defeqDF (B.inst a1) T w1 w2 uT dConv dApp
                        | none => tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
                    | none => tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
                | none => tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
            | none => tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .lam A1 b1, .lam A2 b2 =>
          let (uA, _) ← ensureSort ctx fuel' Γ A1
          let dA ← isDefEq ctx fuel' Γ A1 A2 (.sort uA)
          let (B1, _) ← inferType ctx fuel' (A1 :: Γ) b1
          let db ← isDefEq ctx fuel' (A1 :: Γ) b1 b2 B1
          let dLam : ProjDeriv := .lamDF A1 A2 b1 b2 B1 uA dA db
          if (Spec.Expr.forallE A1 B1).eqB T then return dLam
          let dConv ← isDefEq ctx fuel' Γ (.forallE A1 B1) T (.sort uT)
          return .defeqDF (.forallE A1 B1) T w1 w2 uT dConv dLam
      | .forallE A1 b1, .forallE A2 b2 =>
          let (uA, _) ← ensureSort ctx fuel' Γ A1
          let dA ← isDefEq ctx fuel' Γ A1 A2 (.sort uA)
          let (vB, _) ← ensureSort ctx fuel' (A1 :: Γ) b1
          let db ← isDefEq ctx fuel' (A1 :: Γ) b1 b2 (.sort vB)
          let dPi : ProjDeriv := .forallEDF A1 A2 b1 b2 uA vB dA db
          if let some d := convertSortDirect? ctx.U (.sort (.imax uA vB)) T w1 w2 dPi then return d
          let dConv ← isDefEq ctx fuel' Γ (.sort (.imax uA vB)) T (.sort uT)
          return .defeqDF (.sort (.imax uA vB)) T w1 w2 uT dConv dPi
      | .proj tn1 i1 s1, .proj tn2 i2 s2 =>
          if tn1 == tn2 && i1 == i2 then
            let (Ts, _) ← inferType ctx fuel' Γ s1
            let dS ← isDefEq ctx fuel' Γ s1 s2 Ts
            let (fieldTy, dProj) ← buildProjEq ctx fuel' Γ tn1 i1 s1 s2 (some (Ts, dS))
            if fieldTy.eqB T then return dProj
            let dConv ← isDefEq ctx fuel' Γ fieldTy T (.sort uT)
            return .defeqDF fieldTy T w1 w2 uT dConv dProj
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .lit (.natVal n1), .lit (.natVal n2) =>
          if n1 == n2 && ctx.compactNatLit && ctx.hasNatInduct then
            convertToType ctx fuel' Γ w1 w2 natExpr T (.natLitRefl n1)
          else
            throw (.err "distinct Nat literals are not definitionally equal")
      | .lit (.natVal n), .const c [] =>
          if ctx.compactNatLit && ctx.hasNatInduct && c == Spec.natZeroName then
            if n == 0 then
              convertToType ctx fuel' Γ w1 w2 natExpr T .natLitZero
            else
              throw (.err "nonzero Nat literal is not definitionally equal to Nat.zero")
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .const c [], .lit (.natVal n) =>
          if ctx.compactNatLit && ctx.hasNatInduct && c == Spec.natZeroName then
            if n == 0 then
              convertToType ctx fuel' Γ w1 w2 natExpr T (.symm w2 w1 natExpr .natLitZero)
            else
              throw (.err "Nat.zero is not definitionally equal to nonzero Nat literal")
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .lit (.natVal n), .app (.const c []) x =>
          if ctx.compactNatLit && ctx.hasNatInduct && c == Spec.natSuccName then
            match n with
            | 0 => throw (.err "Nat literal 0 is not definitionally equal to Nat.succ")
            | k + 1 =>
                let dStep : ProjDeriv := .natLitSucc k
                let dTail ← isDefEq ctx fuel' Γ (.lit (.natVal k)) x natExpr
                let dSucc : ProjDeriv := .constDF Spec.natSuccName 0 (.forallE natExpr natExpr) [] []
                let dCong : ProjDeriv :=
                  .appDF natSuccExpr natSuccExpr (.lit (.natVal k)) x natExpr natExpr dSucc dTail
                let dAll := .trans w1 (.app natSuccExpr (.lit (.natVal k))) w2 natExpr dStep dCong
                convertToType ctx fuel' Γ w1 w2 natExpr T dAll
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .app (.const c []) x, .lit (.natVal n) =>
          if ctx.compactNatLit && ctx.hasNatInduct && c == Spec.natSuccName then
            match n with
            | 0 => throw (.err "Nat.succ is not definitionally equal to Nat literal 0")
            | k + 1 =>
                let dTail ← isDefEq ctx fuel' Γ x (.lit (.natVal k)) natExpr
                let dSucc : ProjDeriv := .constDF Spec.natSuccName 0 (.forallE natExpr natExpr) [] []
                let dCong : ProjDeriv :=
                  .appDF natSuccExpr natSuccExpr x (.lit (.natVal k)) natExpr natExpr dSucc dTail
                let dStep : ProjDeriv := .symm w2 (.app natSuccExpr (.lit (.natVal k))) natExpr (.natLitSucc k)
                let dAll := .trans w1 (.app natSuccExpr (.lit (.natVal k))) w2 natExpr dCong dStep
                convertToType ctx fuel' Γ w1 w2 natExpr T dAll
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | .lit (.strVal s1), .lit (.strVal s2) =>
          if ctx.litMode.allowsCompactStr then
            if s1 == s2 then
              let (_, dRefl) ← inferType ctx fuel' Γ w1
              convertToType ctx fuel' Γ w1 w2 strExpr T dRefl
            else
              throw (.err "distinct string literals are not definitionally equal")
          else
            throw (.err "string literal requires compact strlit mode")
      | .lit (.strVal s), _ =>
          if ctx.litMode.allowsCompactStr then
            let (exp, dExp) ← expandStrLit ctx fuel' Γ s
            let dRest ← isDefEq ctx fuel' Γ exp w2 strExpr
            convertToType ctx fuel' Γ w1 w2 strExpr T (.trans w1 exp w2 strExpr dExp dRest)
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | _, .lit (.strVal s) =>
          if ctx.litMode.allowsCompactStr then
            let (exp, dExp) ← expandStrLit ctx fuel' Γ s
            let dRest ← isDefEq ctx fuel' Γ w1 exp strExpr
            convertToType ctx fuel' Γ w1 w2 strExpr T
              (.trans w1 exp w2 strExpr dRest (.symm w2 exp strExpr dExp))
          else tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
      | _, _ =>
          tryEtaOrStructEta ctx fuel' Γ w1 w2 T uT
termination_by fuel

/-- Function eta (`lam` vs non-`lam`) and structure eta (`structEta` on eta-eligible structures). -/
def tryEtaOrStructEta (ctx : ProjEnvCtx) (fuel : Nat) (Γ : List Spec.Expr)
    (w1 w2 T : Spec.Expr) (uT : VLevel) : ProjReconM ProjDeriv :=
  match fuel with
  | 0 => throwDepthExhausted "tryEtaOrStructEta"
  | fuel' + 1 => do
      chargeCachedStep "tryEtaOrStructEta"
      -- 1. Function eta
      match w1, w2 with
      | .lam A1 b1, f2 =>
          let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ T
          let (Tf2, df2_0) ← inferType ctx fuel' Γ f2
          let df2 ← convertToType ctx fuel' Γ f2 f2 Tf2 (.forallE A B) df2_0
          let f2Eta := Spec.Expr.lam A (.app f2.lift (.bvar 0))
          let dEta : ProjDeriv := .eta A B f2 df2
          let dLamEq ← isDefEq ctx fuel' Γ (.lam A1 b1) f2Eta (.forallE A B)
          let dAll := ProjDeriv.trans w1 f2Eta f2 (.forallE A B) dLamEq dEta
          return match piConv? with
            | none => dAll
            | some (uPi, dPi) => defeqIfNeeded (.forallE A B) T w1 w2 uT (.symm T (.forallE A B) (.sort uPi) dPi) dAll
      | f1, .lam A2 b2 =>
          let (A, B, piConv?) ← ensurePiFast ctx fuel' Γ T
          let (Tf1, df1_0) ← inferType ctx fuel' Γ f1
          let df1 ← convertToType ctx fuel' Γ f1 f1 Tf1 (.forallE A B) df1_0
          let f1Eta := Spec.Expr.lam A (.app f1.lift (.bvar 0))
          let dEta : ProjDeriv := .eta A B f1 df1
          let dLamEq ← isDefEq ctx fuel' Γ f1Eta (.lam A2 b2) (.forallE A B)
          let dAll := ProjDeriv.trans f1 f1Eta w2 (.forallE A B) (.symm f1Eta f1 (.forallE A B) dEta) dLamEq
          return match piConv? with
            | none => dAll
            | some (uPi, dPi) => defeqIfNeeded (.forallE A B) T w1 w2 uT (.symm T (.forallE A B) (.sort uPi) dPi) dAll
      | _, _ =>
          -- 2. Structure eta (`structEta`)
          let (Tw, _, dTw) ← whnf ctx fuel' Γ T
          let (tHd, params) := splitApp Tw
          match tHd with
          | .const tn ls =>
              match ctx.lookupStruct? tn with
              | some r =>
                  if r.etaEligible && params.length == r.nP && ls.length == r.nL &&
                      ls.all (levelWF ctx.U) then
                    let isCtorApp (e : Spec.Expr) : Bool :=
                      let (h, as) := splitApp e
                      match h with
                      | .const c _ => c == r.ctor && as.length == r.nP + r.nF
                      | _ => false
                    let expand (e : Spec.Expr) : ProjReconM (Spec.Expr × ProjDeriv) := do
                      let (Te, dE0) ← inferType ctx fuel' Γ e
                      let dE ← convertToType ctx fuel' Γ e e Te Tw dE0
                      let ctorApp := (Spec.Expr.const r.ctor ls).appN
                        (params ++ (List.range r.nF).map fun j => Spec.Expr.proj r.tn j e)
                      let (Tca, dCA0) ← inferType ctx fuel' Γ ctorApp
                      let dCA ← convertToType ctx fuel' Γ ctorApp ctorApp Tca Tw dCA0
                      pure (ctorApp, .structEta r ls params e dE dCA)
                    if r.nF == 0 then
                      let (c1, d1) ← expand w1
                      let (c2, d2) ← expand w2
                      let dEq := ProjDeriv.trans w1 c1 w2 Tw d1 (.symm w2 c2 Tw d2)
                      return defeqIfNeeded Tw T w1 w2 uT (.symm T Tw (.sort uT) dTw) dEq
                    else if !isCtorApp w1 && isCtorApp w2 then
                      let (c1, d1) ← expand w1
                      let dC12 ← isDefEq ctx fuel' Γ c1 w2 Tw
                      let dEq := ProjDeriv.trans w1 c1 w2 Tw d1 dC12
                      return defeqIfNeeded Tw T w1 w2 uT (.symm T Tw (.sort uT) dTw) dEq
                    else if isCtorApp w1 && !isCtorApp w2 then
                      let (c2, d2) ← expand w2
                      let dC12 ← isDefEq ctx fuel' Γ w1 c2 Tw
                      let dEq := ProjDeriv.trans w1 c2 w2 Tw dC12 (.symm w2 c2 Tw d2)
                      return defeqIfNeeded Tw T w1 w2 uT (.symm T Tw (.sort uT) dTw) dEq
                    else
                      throw (.err "terms are not definitionally equal")
                  else throw (.err "terms are not definitionally equal")
              | none => throw (.err "terms are not definitionally equal")
          | _ => throw (.err "terms are not definitionally equal")
termination_by fuel

end

/-- Reconstruct a typed derivation for a single `ProjLetObligationM mode` (`ob.ctx ⊢ ob.val ≡ ob.val : ob.type`)
under the shared linear `ProjReconM` budget and per-declaration derivation cache. -/
def reconstructProjLetObligationWith {mode : LitMode} (ctx : ProjEnvCtx) (fuel : Nat)
    (ob : ProjLetObligationM mode) : ProjReconM ProjDeriv := do
  let (uT, _) ← ensureSort ctx fuel ob.ctx ob.type
  let (Tv, dVal0) ← inferType ctx fuel ob.ctx ob.val
  if Tv.eqB ob.type then return dVal0
  let dConv ← isDefEq ctx fuel ob.ctx Tv ob.type (.sort uT)
  return .defeqDF Tv ob.type ob.val ob.val uT dConv dVal0

abbrev reconstructProjLetObligation (ctx : ProjEnvCtx) (fuel : Nat) (ob : ProjLetObligation) :
    ProjReconM ProjDeriv :=
  reconstructProjLetObligationWith ctx fuel ob

/-- Reconstruct derivations for a top-level `ArenaProjDeclM mode` (`thm`, `defn`, or `axm`),
including all syntactic `letE` typing obligations first under the shared linear budget. -/
inductive ReconstructedProjDecl where
  | thm (dLets : List ProjDeriv) (dForm : ProjDeriv) (dVal : ProjDeriv)
  | defn (dLets : List ProjDeriv) (dVal : ProjDeriv)
  | axm (dLets : List ProjDeriv) (u : VLevel) (dForm : ProjDeriv)
  | induct
  | quot

def reconstructProjDeclWithCerts {mode : LitMode} (hist : List ProjAdmittedEntry)
    (d : ArenaProjDeclM mode) (fuel : Nat := 512) (stepBudget : Nat := defaultStepBudget)
    (hintsMap : Std.HashMap Lean.Name DefHints := {})
    (initCerts : NatOpCertStore := {})
    (allowExtNatOps : Bool := false) :
    Except ProjDecline ReconstructedProjDecl × Nat × NatOpCertStore :=
  let runM : ProjReconM ReconstructedProjDecl := do
    match d with
    | .induct _ => return .induct
    | .quot _ => return .quot
    | .thm t =>
        let ctx := ProjEnvCtx.ofHistory t.levelParams.length hist hintsMap mode allowExtNatOps
        let dLets ← (ArenaProjDeclM.thm t).letObligations.mapM (reconstructProjLetObligationWith ctx fuel)
        let (uT, dT) ← ensureSort ctx fuel [] t.type
        if !isLevelEquiv ctx.U uT .zero then
          throw (.err s!"theorem '{t.name}' type is not in Prop")
        let dForm := defeqIfNeeded (.sort uT) (.sort .zero) t.type t.type (.succ uT) (.sortDF uT .zero) dT
        let (Tv, dVal0) ← inferType ctx fuel [] t.value
        let dVal ← if Tv.eqB t.type then pure dVal0
          else
            let dConv ← isDefEq ctx fuel [] Tv t.type (.sort uT)
            pure (.defeqDF Tv t.type t.value t.value uT dConv dVal0)
        return .thm dLets dForm dVal
    | .defn dfn =>
        let ctx := ProjEnvCtx.ofHistory dfn.levelParams.length hist hintsMap mode allowExtNatOps
        let dLets ← (ArenaProjDeclM.defn dfn).letObligations.mapM (reconstructProjLetObligationWith ctx fuel)
        let (uT, _) ← ensureSort ctx fuel [] dfn.type
        let (Tv, dVal0) ← inferType ctx fuel [] dfn.value
        let dVal ← if Tv.eqB dfn.type then pure dVal0
          else
            let dConv ← isDefEq ctx fuel [] Tv dfn.type (.sort uT)
            pure (.defeqDF Tv dfn.type dfn.value dfn.value uT dConv dVal0)
        return .defn dLets dVal
    | .axm a =>
        let ctx := ProjEnvCtx.ofHistory a.levelParams.length hist hintsMap mode allowExtNatOps
        let dLets ← (ArenaProjDeclM.axm a).letObligations.mapM (reconstructProjLetObligationWith ctx fuel)
        let (uT, dT) ← ensureSort ctx fuel [] a.type
        return .axm dLets uT dT
  let (res, (rem, finalCache)) := runM.run (stepBudget, { certStore := initCerts })
  let res' :=
    match res, finalCache.depthExhausted? with
    | .error (.err msg), some w =>
        if msg.startsWith "search depth exhausted" then .error (.err msg)
        else .error (.err s!"search depth exhausted in {w} ({msg})")
    | _, _ => res
  (res', stepBudget - rem, finalCache.certStore)

def reconstructProjDeclWithSteps (hist : List ProjAdmittedEntry) (d : ArenaProjDecl)
    (fuel : Nat := 512) (stepBudget : Nat := defaultStepBudget)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    Except ProjDecline ReconstructedProjDecl × Nat :=
  let (res, steps, _) := reconstructProjDeclWithCerts hist d fuel stepBudget hintsMap {}
  (res, steps)

def reconstructProjDecl (hist : List ProjAdmittedEntry) (d : ArenaProjDecl)
    (fuel : Nat := 512) (stepBudget : Nat := defaultStepBudget)
    (hintsMap : Std.HashMap Lean.Name DefHints := {}) :
    Except ProjDecline ReconstructedProjDecl :=
  (reconstructProjDeclWithSteps hist d fuel stepBudget hintsMap).1

end Mettapedia.Languages.MM0.LeanLogic.ProjReconstruct
