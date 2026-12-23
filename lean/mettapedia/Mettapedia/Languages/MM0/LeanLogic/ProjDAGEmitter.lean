module

public import Mettapedia.Languages.MM0.LeanLogic.ProjDerive
public import Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts
public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness
public import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
public import Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding

/-!
# DAG-Native MM0 Proof Compiler for `core + alpha + proj` (`ProjDAGEmitter`)

Compiles `ProjDeriv` trees into topologically sorted `DAGProofEncoding.WitnessDAG` structures
over `ProjSpecTables.leanProjTheory` (59 terms, 109 axioms), compacts internal dummy variables,
and aligns the root conclusion to the exact `projJudgmentApart` public statement.

Every emitted DAG is checked independently by `DAGProofEncoding.encodeDAGPruned`,
`FastVerify.verifyExportFast`, `ProjStatement.checkProjDeclWorldFacts`, and stock `mm0-c`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ProjSharedFacts
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

/-! ## Preterm helpers (hashing, occurrence, maxVar, destructors, renaming) -/

/-- Pre-allocation caps in `ProjDAGEmitter`: proofs whose unfolded preterms, total emission work,
raw DAG nodes, or emission operations exceed these bounds cannot fit within stock `mm0-c`'s fixed
`HEAP_SIZE = 65536` limit and decline promptly instead of burning CPU/RAM. -/
def maxProjPretermNodes : Nat := 2000000
def maxProjDAGNodes : Nat := 300000
def maxProjEmitOps : Nat := 1500000
def maxProjEmitWork : Nat := 250000000

/-- Full structural hash of a `Preterm` combined with an unfolded AST node cap. Returns `none` as
soon as the unfolded tree exceeds `cap` nodes, and otherwise hashes the ENTIRE term (zero
truncation-induced bucket collisions). -/
def hashPretermChecked : Preterm → Nat → UInt64 → Option (Nat × UInt64)
  | _, 0, _ => none
  | .var i, n + 1, acc => some (n, mixHash acc (mixHash 1 (hash i)))
  | .term t, n + 1, acc => some (n, mixHash acc (mixHash 2 (hash t)))
  | .app fn arg, n + 1, acc =>
      match hashPretermChecked fn n (mixHash acc 3) with
      | none => none
      | some (n1, acc1) => hashPretermChecked arg n1 (mixHash acc1 5)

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

/-- Pre-hashed `Preterm` key for `ProjDAGState.cache`: O(1) hash lookup and O(1) mismatch rejection
without re-traversing large `Preterm`s on bucket probes or hash-table resizes. -/
structure HashedPreterm where
  hash : UInt64
  term : Preterm

instance : BEq HashedPreterm where
  beq a b := a.hash == b.hash && a.term == b.term

instance : Hashable HashedPreterm where
  hash a := a.hash

def mkHashedPreterm? (e : Preterm) : Option (HashedPreterm × Nat) :=
  let (rem, h) := hashPretermAux e 1024 17
  some (⟨h, e⟩, 1024 - rem)

def occursB (v : Nat) : Preterm → Bool
  | .var i => i == v
  | .term _ => false
  | .app f a => occursB v f || occursB v a

def maxVar : Preterm → Nat
  | .var i => i
  | .term _ => 0
  | .app f a => max (maxVar f) (maxVar a)

def maxVarList (ts : List Preterm) : Nat :=
  ts.foldl (fun acc t => max acc (maxVar t)) 0

def termSize : Preterm → Nat
  | .var _ | .term _ => 1
  | .app f a => 1 + termSize f + termSize a

def renameVarWith (f : Nat → Nat) : Preterm → Preterm
  | .var i => .var (f i)
  | .term t => .term t
  | .app fn a => .app (renameVarWith f fn) (renameVarWith f a)

/-- Pointer-sharing + memoized variable renaming across a DAG of `Preterm`s:
returns `(t, false)` without allocating when no variable changes, and caches renamed `.app`
subterms in `memo` (at depth `d % 4 == 0`, capped at 131072 entries) so shared subtrees across
150k+ `DAGNode`s stay shared instead of exploding into unshared trees during compaction. -/
def renameVarMemoAux (f : Nat → Nat) (depth : Nat) :
    Preterm → StateM (Std.HashMap HashedPreterm (Preterm × Bool)) (Preterm × Bool)
  | t@(.var i) =>
      let j := f i
      pure (if j == i then (t, false) else (.var j, true))
  | t@(.term _) => pure (t, false)
  | t@(.app fn a) => do
      let doCache := depth % 4 == 0
      if doCache then
        let key : HashedPreterm := ⟨(hashPretermAux t 64 17).2, t⟩
        let m ← get
        if let some hit := m[key]? then
          return hit
        let (fn', c1) ← renameVarMemoAux f (depth + 1) fn
        let (a', c2) ← renameVarMemoAux f (depth + 1) a
        let res := if !c1 && !c2 then (t, false) else (.app fn' a', true)
        modify fun m' => if m'.size < 131072 then m'.insert key res else m'
        return res
      else
        let (fn', c1) ← renameVarMemoAux f (depth + 1) fn
        let (a', c2) ← renameVarMemoAux f (depth + 1) a
        return if !c1 && !c2 then (t, false) else (.app fn' a', true)

def renameDAGNodesInPlace (nodes : Array DAGNode) (reach : Array Bool) (f : Nat → Nat) :
    Array DAGNode := Id.run do
  let n := nodes.size
  let mut out := nodes
  let mut memo : Std.HashMap HashedPreterm (Preterm × Bool) := ∅
  for i in [:n] do
    if h : i < out.size then
      if reach.getD i false then
        match out[i] with
        | .hyp _ => pure ()
        | .theoremApp rule args children =>
            let mut changed := false
            let mut args' : Array Preterm := Array.mkEmpty args.length
            for arg in args do
              let ((arg', c), memo') := (renameVarMemoAux f 0 arg).run memo
              memo := memo'
              if c then changed := true
              args' := args'.push arg'
            if changed then
              out := out.set i (.theoremApp rule args'.toList children)
      else
        out := out.set i (.hyp 0)
  out

def substPretermArgs (args : Array Preterm) : Preterm → Preterm
  | .var i => args.getD i (.var i)
  | .term t => .term t
  | .app fn a => .app (substPretermArgs args fn) (substPretermArgs args a)

def lookupBinderDepth : List Nat → Nat → Option Nat
  | [], _ => none
  | y :: ys, v => if v == y then some 0 else (lookupBinderDepth ys v).map (· + 1)

def alphaEquivPreterm (env1 env2 : List Nat) : Preterm → Preterm → Bool
  | .var i, .var j =>
      match lookupBinderDepth env1 i, lookupBinderDepth env2 j with
      | some a, some b => a == b
      | none, none => i == j
      | _, _ => false
  | .term a, .term b => a == b
  | .app (.app (.app (.term tid1) (.var x1)) A1) b1,
    .app (.app (.app (.term tid2) (.var x2)) A2) b2 =>
      if tid1 == tid2 && (tid1 == Symbol.lam.ctorIdx || tid1 == Symbol.pi.ctorIdx) then
        alphaEquivPreterm env1 env2 A1 A2 &&
        alphaEquivPreterm (x1 :: env1) (x2 :: env2) b1 b2
      else
        tid1 == tid2 &&
        alphaEquivPreterm env1 env2 (.var x1) (.var x2) &&
        alphaEquivPreterm env1 env2 A1 A2 &&
        alphaEquivPreterm env1 env2 b1 b2
  | .app f1 a1, .app f2 a2 =>
      alphaEquivPreterm env1 env2 f1 f2 && alphaEquivPreterm env1 env2 a1 a2
  | _, _ => false

def mkProj (tn : Preterm) (i s : Preterm) : Preterm :=
  projOp projTermIdx [tn, i, s]

def mkEnil : Preterm := projOp enilTermIdx []

def mkEcons (a as : Preterm) : Preterm := projOp econsTermIdx [a, as]

def encExprs : List Preterm → Preterm
  | [] => mkEnil
  | a :: rest => mkEcons a (encExprs rest)

/-- Split an MM0 `app` spine (`op .app [f, a]`) into `(head, args)`. -/
def splitAppTerm (t : Preterm) (acc : List Preterm := []) : Preterm × List Preterm :=
  match t with
  | .app (.app (.term tid) f) a =>
      if tid == Symbol.app.ctorIdx then splitAppTerm f (a :: acc) else (t, acc)
  | _ => (t, acc)

/-- Check if `t` is an MM0 `pi` term `pi (.var x) A B`. -/
def asPi? : Preterm → Option (Nat × Preterm × Preterm)
  | .app (.app (.app (.term tid) (.var x)) tA) tB =>
      if tid == Symbol.pi.ctorIdx then some (x, tA, tB) else none
  | _ => none

/-- Check if `t` is an MM0 `lam` term `lam (.var x) A b`. -/
def asLam? : Preterm → Option (Nat × Preterm × Preterm)
  | .app (.app (.app (.term tid) (.var x)) tA) tb =>
      if tid == Symbol.lam.ctorIdx then some (x, tA, tb) else none
  | _ => none

/-- Check if `t` is an MM0 `app` term `app f a`. -/
def asApp? : Preterm → Option (Preterm × Preterm)
  | .app (.app (.term tid) f) a =>
      if tid == Symbol.app.ctorIdx then some (f, a) else none
  | _ => none

/-- Check if `t` is an MM0 `proj` term `proj tn i s`. -/
def asProj? : Preterm → Option (Preterm × Preterm × Preterm)
  | .app (.app (.app (.term tid) tn) i) s =>
      if tid == projTermIdx then some (tn, i, s) else none
  | _ => none

/-- Check if `t` is an MM0 `univ` term `univ l`. -/
def asUniv? : Preterm → Option Preterm
  | .app (.term tid) l =>
      if tid == Symbol.univ.ctorIdx then some l else none
  | _ => none

/-- Check if `t` is an MM0 `constant` term `constant c ls`. -/
def asConst? : Preterm → Option (Preterm × Preterm)
  | .app (.app (.term tid) c) ls =>
      if tid == Symbol.constant.ctorIdx then some (c, ls) else none
  | _ => none

/-- Collect all bound variable indices appearing as binders (`lam`/`pi`) in `t`. -/
def collectBinders : Preterm → List Nat
  | .app (.app (.app (.term tid) (.var x)) tA) tb =>
      if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        x :: (collectBinders tA ++ collectBinders tb)
      else collectBinders tA ++ collectBinders tb
  | .app f a => collectBinders f ++ collectBinders a
  | _ => []

/-- Collect all variable indices `≥ floor` occurring in a `Preterm`. -/
def collectVarsFrom (floor : Nat) (acc : Std.HashSet Nat) : Preterm → Std.HashSet Nat
  | .var i => if i ≥ floor then acc.insert i else acc
  | .term _ => acc
  | .app f a => collectVarsFrom floor (collectVarsFrom floor acc f) a

def hashSpecExprEmitterFuel : Nat → UInt64 → Spec.Expr → UInt64
  | 0, acc, _ => mixHash acc 31
  | _, acc, .bvar i => mixHash acc (mixHash 1 (hash i))
  | _, acc, .sort _ => mixHash acc 2
  | _, acc, .const nm _ => mixHash acc (mixHash 3 (hash nm))
  | _, acc, .lit (.natVal n) => mixHash acc (mixHash 4 (hash n))
  | _, acc, .lit (.strVal s) => mixHash acc (mixHash 5 (hash s))
  | d + 1, acc, .app f a =>
      let ha := hashSpecExprEmitterFuel (d / 2) 37 a
      hashSpecExprEmitterFuel d (mixHash acc (mixHash 6 ha)) f
  | d + 1, acc, .lam A b =>
      let hA := hashSpecExprEmitterFuel (d / 2) 41 A
      hashSpecExprEmitterFuel d (mixHash acc (mixHash 7 hA)) b
  | d + 1, acc, .forallE A b =>
      let hA := hashSpecExprEmitterFuel (d / 2) 43 A
      hashSpecExprEmitterFuel d (mixHash acc (mixHash 8 hA)) b
  | d + 1, acc, .letE A v b =>
      let hA := hashSpecExprEmitterFuel (d / 2) 47 A
      let hv := hashSpecExprEmitterFuel (d / 2) 53 v
      hashSpecExprEmitterFuel d (mixHash acc (mixHash 9 (mixHash hA hv))) b
  | d + 1, acc, .proj tn i s =>
      hashSpecExprEmitterFuel d (mixHash acc (mixHash 10 (mixHash (hash tn) (hash i)))) s

def hashSpecExprListEmitter : List Spec.Expr → UInt64
  | [] => 61
  | e :: rest => mixHash (hashSpecExprEmitterFuel 10 59 e) (hashSpecExprListEmitter rest)

def eqSpecExprListEmitter : List Spec.Expr → List Spec.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.eqB b && eqSpecExprListEmitter as bs
  | _, _ => false

/-- Top-down memoization key for `emitDeriv`, allowing shared `ProjDeriv` sub-derivations from
`ProjReconstruct`'s caches to emit in O(1) without re-walking children. -/
structure DerivCacheKey where
  tScope : Preterm
  tag : UInt8
  es : List Spec.Expr
  idx : Nat
  /-- The entries of `tScope` that the indices in `es` skip (`Scope.hidden`). -/
  hidden : Nat

instance : BEq DerivCacheKey where
  beq a b := a.tag == b.tag && a.idx == b.idx && a.hidden == b.hidden && a.tScope == b.tScope &&
    eqSpecExprListEmitter a.es b.es

instance : Hashable DerivCacheKey where
  hash k := mixHash (hashPreterm k.tScope)
    (mixHash (hash k.tag) (mixHash (hash k.idx) (mixHash (hash k.hidden)
      (hashSpecExprListEmitter k.es))))

def derivCacheKey? (tScope : Preterm) (hidden : Nat) : ProjDeriv → Option DerivCacheKey
  | .symm a b T _ => some ⟨tScope, 0, [b, a, T], 0, hidden⟩
  | .trans a _ c T _ _ => some ⟨tScope, 0, [a, c, T], 0, hidden⟩
  | .defeqDF _ B a b _ _ _ => some ⟨tScope, 0, [a, b, B], 0, hidden⟩
  | .proofIrrel p h1 h2 _ _ _ => some ⟨tScope, 0, [h1, h2, p], 0, hidden⟩
  | .lamDF A A' b1 b2 B _ _ _ =>
      some ⟨tScope, 0, [.lam A b1, .lam A' b2, .forallE A B], 0, hidden⟩
  | .forallEDF A A' b1 b2 u v _ _ =>
      some ⟨tScope, 0, [.forallE A b1, .forallE A' b2, .sort (.imax u v)], 0, hidden⟩
  | .projEq r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ =>
      some ⟨tScope, 0, [.proj r.tn i s1, .proj r.tn i s2, fieldTy], 0, hidden⟩
  | .projEqProp r i _ _ _ s1 s2 _ fieldTy _ _ _ _ _ =>
      some ⟨tScope, 0, [.proj r.tn i s1, .proj r.tn i s2, fieldTy], 0, hidden⟩
  | .appDF f g a b A B _ _ => some ⟨tScope, 1, [f, g, a, b, A, B], 0, hidden⟩
  | .beta A b a B _ _ => some ⟨tScope, 2, [A, b, a, B], 0, hidden⟩
  | .eta A B f _ => some ⟨tScope, 3, [A, B, f], 0, hidden⟩
  | .projBeta r i ls params fields val fieldTy _ _ _ _ =>
      some ⟨tScope, 4, .const r.tn ls :: val :: fieldTy :: (params ++ fields), i, hidden⟩
  | .structEta r ls params e _ _ =>
      some ⟨tScope, 5, .const r.tn ls :: e :: params, 0, hidden⟩
  | .bvar _ _ | .sortDF _ _ | .constDF _ _ _ _ _ | .equation _ _ _ _ _
  | .natLitRefl _ | .natLitZero | .natLitSucc _
  | .natAddEq _ _ _ | .natPred0 _ | .natPredSucc _ _
  | .natSubEq _ _ _ | .natMulEq _ _ _ | .natPowEq _ _ _ | .natShlEq _ _ _
  | .natBeqEq _ _ _ _ _ _ | .natBleEq _ _ _ _ _ _
  | .strLitRefl _ | .strLitExpand _ | .strLitExpandDirect _ _ _ _
  | .natDivEq _ _ _ | .natModEq _ _ _ | .natGcdEq _ _ _ | .natLog2Eq _ _
  | .natLandEq _ _ _ | .natLorEq _ _ _ | .natXorEq _ _ _ | .natShrEq _ _ _
  | .weak _ _ | .step _ _ => none

/-! ## Mutable-style DAG builder state -/

/-- A step of the derivation's graph that an earlier local theorem states, for every scope that
has the variables it reads: their indices in the step's own scope, and the theorem. -/
structure StepTheorem where
  kept : Array Nat
  stated : EmittedLemma

/-- The stated steps by address. A derivation's `step` with an address in the table is written as
one citation, any other is derived where it stands. -/
abbrev StepTheorems := Std.HashMap Nat StepTheorem

/-- The largest world-fact binder of the theorems that speak about variables: a variable of the
scope must come after it. -/
def StepTheorems.openWorldBound (steps : StepTheorems) : Nat :=
  steps.fold (fun acc _ s => if s.stated.k > 0 then max acc s.stated.worldBound else acc) 0

structure ProjDAGState where
  U : Nat
  hyps : Array Preterm
  hypMap : Std.HashMap Preterm Nat
  nodes : Array DAGNode
  concls : Array Preterm
  cache : Std.HashMap HashedPreterm Nat
  derivCache : Std.HashMap DerivCacheKey (Preterm × Preterm × Preterm × Nat) := ∅
  freshHint : Nat
  dummyFloor : Nat := 1
  emitOps : Nat := 0
  emitWork : Nat := 0
  depFloor : Nat := 0
  exprDepFloor : Nat := 0
  isLocalLemma : Bool := false
  worldBound : Nat := 0
  minFresh : Nat := 0
  baseScope : Array BaseScopeEntry := #[]
  baseScopeTerm : Preterm := op .empty []
  lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅
  callTable : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) := ∅
  steps : StepTheorems := ∅
  citeCounts : Std.HashMap Nat Nat := ∅
  natMode : LitMode := .unary natLitUnaryBound
  natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅
  emittedStrCert? : Option EmittedStrCert := none
  wconjPaths : Std.HashMap Preterm (Nat × List Bool) := ∅
  wconjCache : Std.HashMap (Nat × List Bool) Nat := ∅

abbrev EmitM := StateT ProjDAGState (Except String)

/-- Maximum `worldBound` across open (`k > 0`) emitted local lemmas actually referenced by this
declaration's `callTable` (instead of all lemmas across the entire file). -/
def maxReferencedOpenLemmaWorldBound
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (callTable : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey)) : Nat :=
  if lemmaTable.isEmpty then 0
  else callTable.fold (fun acc _ pair =>
    match lemmaTable[pair.2]? with
    | some lem => if lem.k > 0 then max acc lem.worldBound else acc
    | none => acc) 0

/-- Find the `m` smallest variable indices `≥ start` that do not occur anywhere in `tScope`.
Using canonical low slots keeps sibling subterms binder-identical (eliminating `eqAlpha`
alignment cascades) and avoids inflating bound-variable counts toward MMB's 55-variable limit. -/
def smallestFreeSlotsForY (start m : Nat) (tScope : Preterm) : Array Nat :=
  let rec go (cand rem : Nat) (acc : Array Nat) : Array Nat :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
        let rec nextFree (fuel c : Nat) : Nat :=
          match fuel with
          | 0 => c
          | fuel' + 1 => if occursB c tScope then nextFree fuel' (c + 1) else c
        let v := nextFree (maxVar tScope + 2) cand
        go (v + 1) rem' (acc.push v)
  go start m (Array.mkEmpty m)

def splitWConj? : Preterm → Option (Preterm × Preterm)
  | .app (.app (.term t) l) r => if t == wconjTermIdx then some (l, r) else none
  | _ => none

partial def collectWConjPaths (hypIdx : Nat) (revPath : List Bool)
    (t : Preterm) (m : Std.HashMap Preterm (Nat × List Bool)) :
    Std.HashMap Preterm (Nat × List Bool) :=
  match splitWConj? t with
  | some (l, r) =>
      let m := collectWConjPaths hypIdx (false :: revPath) l m
      collectWConjPaths hypIdx (true :: revPath) r m
  | none =>
      if m.contains t then m else m.insert t (hypIdx, revPath.reverse)

def buildWConjPaths (facts : List Preterm) (supportsWConj : Bool) :
    Std.HashMap Preterm (Nat × List Bool) :=
  if !supportsWConj then ∅
  else
    let rec go (i : Nat) (m : Std.HashMap Preterm (Nat × List Bool)) :
        List Preterm → Std.HashMap Preterm (Nat × List Bool)
      | [] => m
      | f :: rest =>
          let m' := match splitWConj? f with
            | some _ => collectWConjPaths i [] f m
            | none => m
          go (i + 1) m' rest
    go 0 ∅ facts

def initProjDAGState (U base : Nat) (facts : List Preterm)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅)
    (callTable : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) := ∅)
    (natMode : LitMode := .unary natLitUnaryBound)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅)
    (emittedStrCert? : Option EmittedStrCert := none) (steps : StepTheorems := ∅) : ProjDAGState :=
  let hyps := facts.toArray
  let rec buildMap (i : Nat) (m : Std.HashMap Preterm Nat) : List Preterm → Std.HashMap Preterm Nat
    | [] => m
    | f :: rest => buildMap (i + 1) (m.insert f i) rest
  let wb := max (maxReferencedOpenLemmaWorldBound lemmaTable callTable) steps.openWorldBound
  { U := U
    hyps := hyps
    hypMap := buildMap 0 ∅ facts
    nodes := #[]
    concls := #[]
    cache := ∅
    freshHint := base + 1
    dummyFloor := base + 1
    worldBound := wb
    minFresh := 0
    lemmaTable := lemmaTable
    callTable := callTable
    steps := steps
    natMode := natMode
    natCertTable := natCertTable
    emittedStrCert? := emittedStrCert?
    wconjPaths := buildWConjPaths facts natMode.supportsWConj }

def initLocalLemmaState (spec : LocalLemmaSpec)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (callTable : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey))
    (natMode : LitMode := .unary natLitUnaryBound)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅)
    (emittedStrCert? : Option EmittedStrCert := none) (steps : StepTheorems := ∅) : ProjDAGState :=
  let facts := spec.decl.hypotheses
  let hyps := facts.toArray
  let rec buildMap (i : Nat) (m : Std.HashMap Preterm Nat) : List Preterm → Std.HashMap Preterm Nat
    | [] => m
    | f :: rest => buildMap (i + 1) (m.insert f i) rest
  { U := spec.key.U
    hyps := hyps
    hypMap := buildMap 0 ∅ facts
    nodes := #[]
    concls := #[]
    cache := ∅
    freshHint := spec.base + 1
    dummyFloor := spec.base + 1
    depFloor := spec.depFloor
    exprDepFloor := 0
    isLocalLemma := true
    worldBound := spec.worldBound
    minFresh := spec.yStart - 1
    baseScope := spec.baseScope
    baseScopeTerm := .var spec.gIdx
    lemmaTable := lemmaTable
    callTable := callTable
    steps := steps
    natMode := natMode
    natCertTable := natCertTable
    emittedStrCert? := emittedStrCert?
    wconjPaths := buildWConjPaths facts natMode.supportsWConj }

def allocFresh (avoid : List Preterm) : EmitM Nat := fun st =>
  let x := max st.freshHint (max (max st.depFloor (max st.worldBound st.minFresh)) (maxVarList avoid) + 1)
  .ok (x, { st with freshHint := x + 1 })

def lookupCache? (concl : Preterm) : EmitM (Option Nat) := fun st =>
  match mkHashedPreterm? concl with
  | none => .ok (none, st)
  | some (key, _) =>
      match st.cache[key]? with
      | some id => .ok (if id < st.concls.size then some id else none, st)
      | none => .ok (none, st)

def pushNode (node : DAGNode) (concl : Preterm) : EmitM Nat := fun st => do
  if st.emitOps ≥ maxProjEmitOps then
    throw s!"MMB proof DAG limit {maxProjEmitOps} operations exceeded"
  let some (key, sz) := mkHashedPreterm? concl
    | throw s!"MMB proof DAG limit: preterm size {maxProjPretermNodes} exceeded"
  let emitOps := st.emitOps + 1
  let emitWork := st.emitWork + sz
  if emitWork ≥ maxProjEmitWork then
    throw s!"MMB proof DAG limit {maxProjEmitWork} work units exceeded (ops={emitOps}, nodes={st.nodes.size}, lastSz={sz})"
  if let some id := st.cache[key]? then
    if id < st.concls.size then
      return (id, { st with emitOps := emitOps, emitWork := emitWork })
  if st.nodes.size ≥ maxProjDAGNodes then
    throw s!"MMB proof DAG limit {maxProjDAGNodes} nodes exceeded (in emitter, ops={emitOps})"
  let id := st.nodes.size
  return (id, { st with
    nodes := st.nodes.push node
    concls := st.concls.push concl
    cache := st.cache.insert key id
    emitOps := emitOps
    emitWork := emitWork })

/-- Push a `wconj` unpacking node (`hyp`, `wfst`, or `wsnd`) without hashing the full
`wconj` tree preterm — sharing is keyed by `(hypIdx, revPrefix)` in `wconjCache`. -/
def pushWConjNode (node : DAGNode) (concl : Preterm) : EmitM Nat := fun st => do
  if st.emitOps ≥ maxProjEmitOps then
    throw s!"MMB proof DAG limit {maxProjEmitOps} operations exceeded"
  if st.nodes.size ≥ maxProjDAGNodes then
    throw s!"MMB proof DAG limit {maxProjDAGNodes} nodes exceeded (in wconj unpack)"
  let id := st.nodes.size
  return (id, { st with
    nodes := st.nodes.push node
    concls := st.concls.push concl
    emitOps := st.emitOps + 1 })

def unpackWConjPath (hypIdx : Nat) (path : List Bool) : EmitM Nat := do
  let st ← get
  let some rootTerm := st.hyps[hypIdx]?
    | throw s!"unpackWConjPath: hypothesis index {hypIdx} out of range"
  let mut curTerm := rootTerm
  let mut revPrefix : List Bool := []
  let mut curId ← match st.wconjCache[(hypIdx, ([] : List Bool))]? with
    | some id => pure id
    | none =>
        let id ← pushWConjNode (.hyp hypIdx) rootTerm
        modify fun (s : ProjDAGState) => { s with wconjCache := s.wconjCache.insert (hypIdx, ([] : List Bool)) id }
        pure id
  for dir in path do
    let some (l, r) := splitWConj? curTerm
      | throw "unpackWConjPath: expected wconj node along cached path"
    let nextTerm := if dir then r else l
    let nextPrefix := dir :: revPrefix
    let stNow ← get
    let nextId ← match stNow.wconjCache[(hypIdx, nextPrefix)]? with
      | some id => pure id
      | none =>
          let rule := if dir then wsndAxIdx else wfstAxIdx
          let id ← pushWConjNode (.theoremApp rule [l, r] [curId]) nextTerm
          modify fun (s : ProjDAGState) => { s with wconjCache := s.wconjCache.insert (hypIdx, nextPrefix) id }
          pure id
    curTerm := nextTerm
    revPrefix := nextPrefix
    curId := nextId
  return curId

/-- The number a `word` encodes. -/
def wordNat? : Preterm → Option Nat
  | .term s => if s == Symbol.endBits.ctorIdx then some 0 else none
  | .app (.term s) t =>
    if s == Symbol.bitZero.ctorIdx then (wordNat? t).map (2 * ·)
    else if s == Symbol.bitOne.ctorIdx then (wordNat? t).map (2 * · + 1)
    else none
  | _ => none

/-- The text of a `textCode`: its bytes, under a leading one. -/
def codeText (code : Nat) : String :=
  let rec bytes : Nat → Nat → List UInt8 → List UInt8
    | 0, _, acc => acc
    | fuel + 1, n, acc => if n < 256 then acc else bytes fuel (n / 256) (n.toUInt8 :: acc)
  (String.fromUTF8? ⟨(bytes (code.log2 + 1) code []).toArray⟩).getD "?"

/-- The constant names a fact mentions, in order, for error messages. -/
def namesIn : Preterm → List Lean.Name
  | t@(.app (.app (.term s) p) w) =>
    if s == Symbol.strName.ctorIdx || s == Symbol.numName.ctorIdx then
      match nameOf? t with
      | some n => [n]
      | none => []
    else namesIn p ++ namesIn w
  | .app f a => namesIn f ++ namesIn a
  | _ => []
where
  nameOf? : Preterm → Option Lean.Name
    | .term s => if s == Symbol.anon.ctorIdx then some .anonymous else none
    | .app (.app (.term s) p) w => do
      let n ← nameOf? p
      let code ← wordNat? w
      if s == Symbol.strName.ctorIdx then some (.str n (codeText code))
      else if s == Symbol.numName.ctorIdx then some (.num n code) else none
    | _ => none

def emitHyp (fact : Preterm) : EmitM Nat := do
  let st ← get
  match st.hypMap[fact]? with
  | some idx => pushNode (.hyp idx) fact
  | none =>
      match st.wconjPaths[fact]? with
      | some (hypIdx, path) => unpackWConjPath hypIdx path
      | none =>
        let rec head : Preterm → Preterm | .app f _ => head f | t => t
        let kind := (renderProjTermWith st.natMode [] (head fact)).toOption.getD "a fact"
        throw s!"missing world hypothesis: {kind} about {(namesIn fact).eraseDups.take 12}"

def emitRule (rule : Nat) (args : List Preterm) (children : List Nat) (concl : Preterm) :
    EmitM Nat :=
  pushNode (.theoremApp rule args children) concl

def emitCoreRule (r : Rule) (args : List Preterm) (children : List Nat) (concl : Preterm) :
    EmitM Nat :=
  emitRule r.ctorIdx args children concl

def emitAlphaRule (r : AlphaRule) (args : List Preterm) (children : List Nat) (concl : Preterm) :
    EmitM Nat :=
  emitRule r.idx args children concl

/-- Intern an existing `Kernel.ProofWitness` (e.g. from `Universe.prove` / `Universe.below`)
into the `ProjDAGState`, computing conclusions from `leanProjTheory.theoremSignature`. -/
def internProofWitness : ProofWitness → EmitM (Preterm × Nat)
  | .hyp idx => do
      let st ← get
      let some fact := st.hyps[idx]? | throw s!"internProofWitness: hyp {idx} out of range"
      let id ← pushNode (.hyp idx) fact
      return (fact, id)
  | .conversion _ child => internProofWitness child
  | .theoremApp rule args prems => do
      let some decl := leanProjTheory.theoremSignature rule
        | throw s!"internProofWitness: unknown rule {rule}"
      let some concl := decl.conclusion.substitute (Substitution.ofList args)
        | throw s!"internProofWitness: substitution failed for rule {rule}"
      if let some id ← lookupCache? concl then
        return (concl, id)
      let mut cids : Array Nat := #[]
      for p in prems do
        let (_, cid) ← internProofWitness p
        cids := cids.push cid
      let id ← emitRule rule args cids.toList concl
      return (concl, id)

/-! ## Universe, `below`, `sameLevels`, `inst`, `instExpr`, and `neverZero` emitters -/

def emitBelow (i n : Nat) : EmitM Nat := do
  let some pf := Universe.below i n
    | throw s!"emitBelow: {i} is not below {n}"
  let (_, id) ← internProofWitness pf
  return id

/-- The theory proves two different levels equal by cases, one for each choice of the parameters that
are zero. So a proof over more parameters than this is not attempted. -/
def maxLevelCaseParams : Nat := 12

def emitLevelEquiv (U : Nat) (a b : VLevel) : EmitM Nat := do
  unless a = b || U ≤ maxLevelCaseParams do
    throw s!"an equation between universe levels needs 2 ^ {U} cases"
  let some pf := Universe.prove U a b
    | throw "emitLevelEquiv: levels are not equivalent"
  let (_, id) ← internProofWitness pf
  return id

def emitSameLevels (U : Nat) : List VLevel → List VLevel → EmitM Nat
  | [], [] =>
      emitCoreRule .levelsNil [num U] []
        (op .sameLevels [num U, num 0, levels [], levels []])
  | a :: as, b :: bs => do
      let idEq ← emitLevelEquiv U a b
      let idRest ← emitSameLevels U as bs
      let k := as.length
      emitCoreRule .levelsCons
        [num U, num k, level a, level b, levels as, levels bs]
        [idEq, idRest]
        (op .sameLevels [num U, num (k + 1), levels (a :: as), levels (b :: bs)])
  | _, _ => throw "emitSameLevels: length mismatch"

def emitSelect (ls : List VLevel) (i : Nat) : EmitM (VLevel × Nat) :=
  match ls, i with
  | [], i => do
      let id ← emitCoreRule .selNil [num i] [] (op .select [levels [], num i, level .zero])
      return (.zero, id)
  | a :: as, 0 => do
      let id ← emitCoreRule .selHere [level a, levels as] []
        (op .select [levels (a :: as), num 0, level a])
      return (a, id)
  | a :: as, i + 1 => do
      let (b, idTail) ← emitSelect as i
      let id ← emitCoreRule .selNext [num i, level a, level b, levels as] [idTail]
        (op .select [levels (a :: as), num (i + 1), level b])
      return (b, id)

def emitInstLevel (ls : List VLevel) : VLevel → EmitM (VLevel × Nat)
  | .zero => do
      let id ← emitCoreRule .instBase [levels ls] [] (op .inst [levels ls, level .zero, level .zero])
      return (.zero, id)
  | .param i => do
      let (a, idSel) ← emitSelect ls i
      let id ← emitCoreRule .instParam [levels ls, num i, level a] [idSel]
        (op .inst [levels ls, level (.param i), level a])
      return (a, id)
  | .succ a => do
      let (b, idA) ← emitInstLevel ls a
      let id ← emitCoreRule .instSucc [levels ls, level a, level b] [idA]
        (op .inst [levels ls, level (.succ a), level (.succ b)])
      return (.succ b, id)
  | .max a c => do
      let (b, idA) ← emitInstLevel ls a
      let (d, idC) ← emitInstLevel ls c
      let id ← emitCoreRule .instJoin [levels ls, level a, level b, level c, level d] [idA, idC]
        (op .inst [levels ls, level (.max a c), level (.max b d)])
      return (.max b d, id)
  | .imax a c => do
      let (b, idA) ← emitInstLevel ls a
      let (d, idC) ← emitInstLevel ls c
      let id ← emitCoreRule .instImp [levels ls, level a, level b, level c, level d] [idA, idC]
        (op .inst [levels ls, level (.imax a c), level (.imax b d)])
      return (.imax b d, id)

def emitInstLevels (ls : List VLevel) : List VLevel → EmitM (List VLevel × Nat)
  | [] => do
      let id ← emitCoreRule .instNil [levels ls] []
        (op .instList [levels ls, levels [], levels []])
      return ([], id)
  | a :: ys => do
      let (b, idA) ← emitInstLevel ls a
      let (zs, idYs) ← emitInstLevels ls ys
      let id ← emitCoreRule .instCons [levels ls, level a, level b, levels ys, levels zs]
        [idA, idYs] (op .instList [levels ls, levels (a :: ys), levels (b :: zs)])
      return (b :: zs, id)

/-- Decode a ground MM0 `level` preterm back to `VLevel` (for `emitInstExpr`). -/
def decodeLevelTerm? : Preterm → Option VLevel
  | .term tid =>
      if tid == Symbol.base.ctorIdx then some .zero else none
  | .app (.term tid) a =>
      if tid == Symbol.param.ctorIdx then
        let rec decodeNum? : Preterm → Option Nat
          | .term z => if z == Symbol.zero.ctorIdx then some 0 else none
          | .app (.term s) n =>
              if s == Symbol.next.ctorIdx then (decodeNum? n).map (· + 1) else none
          | _ => none
        (decodeNum? a).map .param
      else if tid == Symbol.succ.ctorIdx then
        (decodeLevelTerm? a).map .succ
      else none
  | .app (.app (.term tid) a) b =>
      if tid == Symbol.join.ctorIdx then do
        return .max (← decodeLevelTerm? a) (← decodeLevelTerm? b)
      else if tid == Symbol.imax.ctorIdx then do
        return .imax (← decodeLevelTerm? a) (← decodeLevelTerm? b)
      else none
  | _ => none

def decodeLevelsTerm? : Preterm → Option (List VLevel)
  | .term tid => if tid == Symbol.nil.ctorIdx then some [] else none
  | .app (.app (.term tid) a) rest =>
      if tid == Symbol.cons.ctorIdx then do
        return (← decodeLevelTerm? a) :: (← decodeLevelsTerm? rest)
      else none
  | _ => none

/-- Emit `instExpr (levels ls) t t'` for any binder-apart `t` (`core + proj`). -/
def emitInstExpr (ls : List VLevel) (t : Preterm) : EmitM (Preterm × Nat) := do
  let tls := levels ls
  match t with
  | .var x =>
      let id ← emitCoreRule .instVar [.var x, tls] [] (op .instExpr [tls, .var x, .var x])
      return (.var x, id)
  | .app (.term tid) tl =>
      if tid == Symbol.univ.ctorIdx then
        let some a := decodeLevelTerm? tl | throw "emitInstExpr: bad univ level term"
        let (b, idL) ← emitInstLevel ls a
        let t' := op .univ [level b]
        let id ← emitCoreRule .instSort [tls, level a, level b] [idL]
          (op .instExpr [tls, t, t'])
        return (t', id)
      else if tid == natLitTermIdx then
        let id ← emitRule instNatLitAxIdx [tls, tl] []
          (op .instExpr [tls, t, t])
        return (t, id)
      else if tid == strLitTermIdx then
        let id ← emitRule instStrLitAxIdx [tls, tl] []
          (op .instExpr [tls, t, t])
        return (t, id)
      else throw "emitInstExpr: unrecognized 1-arg expression preterm"
  | .app (.app (.term tid) ta) tc =>
      if tid == Symbol.constant.ctorIdx then
        let some xs := decodeLevelsTerm? tc | throw "emitInstExpr: bad constant levels term"
        let (ys, idLs) ← emitInstLevels ls xs
        let t' := op .constant [ta, levels ys]
        let id ← emitCoreRule .instConst [tls, ta, levels xs, levels ys] [idLs]
          (op .instExpr [tls, t, t'])
        return (t', id)
      else if tid == Symbol.app.ctorIdx then
        let (tb, idA) ← emitInstExpr ls ta
        let (td, idC) ← emitInstExpr ls tc
        let t' := op .app [tb, td]
        let id ← emitCoreRule .instApp [tls, ta, tb, tc, td] [idA, idC]
          (op .instExpr [tls, t, t'])
        return (t', id)
      else throw "emitInstExpr: unrecognized 2-arg expression preterm"
  | .app (.app (.app (.term tid) a0) ta) tc =>
      if tid == Symbol.lam.ctorIdx then
        match a0 with
        | .var x =>
            let (tb, idA) ← emitInstExpr ls ta
            let (td, idC) ← emitInstExpr ls tc
            let t' := op .lam [.var x, tb, td]
            let id ← emitCoreRule .instLam [.var x, tls, ta, tb, tc, td] [idA, idC]
              (op .instExpr [tls, t, t'])
            return (t', id)
        | _ => throw "emitInstExpr: non-var lam binder"
      else if tid == Symbol.pi.ctorIdx then
        match a0 with
        | .var x =>
            let (tb, idA) ← emitInstExpr ls ta
            let (td, idC) ← emitInstExpr ls tc
            let t' := op .pi [.var x, tb, td]
            let id ← emitCoreRule .instPi [.var x, tls, ta, tb, tc, td] [idA, idC]
              (op .instExpr [tls, t, t'])
            return (t', id)
        | _ => throw "emitInstExpr: non-var pi binder"
      else if tid == projTermIdx then
        let (tb, idA) ← emitInstExpr ls tc
        let t' := mkProj a0 ta tb
        let id ← emitRule instProjAxIdx [tls, a0, ta, tc, tb] [idA]
          (op .instExpr [tls, t, t'])
        return (t', id)
      else throw "emitInstExpr: unrecognized 3-arg expression preterm"
  | _ => throw "emitInstExpr: unrecognized expression preterm"
termination_by structural t

def emitNeverZero : NeverZeroStep → EmitM Nat
  | .succ a =>
      emitRule nzSuccAxIdx [level a] [] (projOp neverZeroTermIdx [level (.succ a)])
  | .joinL a b ha => do
      let idA ← emitNeverZero ha
      emitRule nzJoinLAxIdx [level a, level b] [idA]
        (projOp neverZeroTermIdx [level (.max a b)])
  | .joinR a b hb => do
      let idB ← emitNeverZero hb
      emitRule nzJoinRAxIdx [level a, level b] [idB]
        (projOp neverZeroTermIdx [level (.max a b)])
  | .imp a b hb => do
      let idB ← emitNeverZero hb
      emitRule nzImpAxIdx [level a, level b] [idB]
        (projOp neverZeroTermIdx [level (.imax a b)])

/-! ## Binary arithmetic proof DAG emitters (`natlit.mm0`, axioms `110..145`) -/

def emitPSucc (n : Nat) : EmitM Nat := do
  if n = 0 then throw "emitPSucc: expected positive n"
  else
    let concl := projOp pSuccTermIdx [encodePos n, encodePos (n + 1)]
    if let some id ← lookupCache? concl then return id
    if n = 1 then
      emitRule pSucc1AxIdx [] [] concl
    else if n % 2 == 0 then
      emitRule pSuccOAxIdx [encodePos (n / 2)] [] concl
    else
      let k := n / 2
      let idSub ← emitPSucc k
      emitRule pSuccIAxIdx [encodePos k, encodePos (k + 1)] [idSub] concl
termination_by n

def emitBSucc (n : Nat) : EmitM Nat := do
  let concl := projOp bSuccTermIdx [encodeBnum n, encodeBnum (n + 1)]
  if let some id ← lookupCache? concl then return id
  if n = 0 then
    emitRule bSucc0AxIdx [] [] concl
  else
    let idP ← emitPSucc n
    emitRule bSuccPosAxIdx [encodePos n, encodePos (n + 1)] [idP] concl

mutual
def emitPAdd (p q : Nat) : EmitM Nat := do
  if p = 0 ∨ q = 0 then throw "emitPAdd: expected positive operands"
  else
    let concl := projOp pAddTermIdx [encodePos p, encodePos q, encodePos (p + q)]
    if let some id ← lookupCache? concl then return id
    if p = 1 then
      let idS ← emitPSucc q
      emitRule pAdd1LAxIdx [encodePos q, encodePos (q + 1)] [idS] concl
    else if q = 1 then
      let idS ← emitPSucc p
      emitRule pAdd1RAxIdx [encodePos p, encodePos (p + 1)] [idS] concl
    else
      let p' := p / 2
      let q' := q / 2
      if p % 2 == 0 then
        if q % 2 == 0 then
          let idSub ← emitPAdd p' q'
          emitRule pAddOOAxIdx [encodePos p', encodePos q', encodePos (p' + q')] [idSub] concl
        else
          let idSub ← emitPAdd p' q'
          emitRule pAddOIAxIdx [encodePos p', encodePos q', encodePos (p' + q')] [idSub] concl
      else
        if q % 2 == 0 then
          let idSub ← emitPAdd p' q'
          emitRule pAddIOAxIdx [encodePos p', encodePos q', encodePos (p' + q')] [idSub] concl
        else
          let idSub ← emitPAddC p' q'
          emitRule pAddIIAxIdx [encodePos p', encodePos q', encodePos (p' + q' + 1)] [idSub] concl
termination_by p + q

def emitPAddC (p q : Nat) : EmitM Nat := do
  if p = 0 ∨ q = 0 then throw "emitPAddC: expected positive operands"
  else
    let concl := projOp pAddCTermIdx [encodePos p, encodePos q, encodePos (p + q + 1)]
    if let some id ← lookupCache? concl then return id
    if p = 1 then
      let idS1 ← emitPSucc q
      let idS2 ← emitPSucc (q + 1)
      emitRule pAddC1LAxIdx [encodePos q, encodePos (q + 1), encodePos (q + 2)] [idS1, idS2] concl
    else if q = 1 then
      let idS1 ← emitPSucc p
      let idS2 ← emitPSucc (p + 1)
      emitRule pAddC1RAxIdx [encodePos p, encodePos (p + 1), encodePos (p + 2)] [idS1, idS2] concl
    else
      let p' := p / 2
      let q' := q / 2
      if p % 2 == 0 then
        if q % 2 == 0 then
          let idSub ← emitPAdd p' q'
          emitRule pAddCOOAxIdx [encodePos p', encodePos q', encodePos (p' + q')] [idSub] concl
        else
          let idSub ← emitPAddC p' q'
          emitRule pAddCOIAxIdx [encodePos p', encodePos q', encodePos (p' + q' + 1)] [idSub] concl
      else
        if q % 2 == 0 then
          let idSub ← emitPAddC p' q'
          emitRule pAddCIOAxIdx [encodePos p', encodePos q', encodePos (p' + q' + 1)] [idSub] concl
        else
          let idSub ← emitPAddC p' q'
          emitRule pAddCIIAxIdx [encodePos p', encodePos q', encodePos (p' + q' + 1)] [idSub] concl
termination_by p + q
end

def emitBAdd (a b : Nat) : EmitM Nat := do
  let concl := projOp bAddTermIdx [encodeBnum a, encodeBnum b, encodeBnum (a + b)]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    emitRule bAdd0LAxIdx [encodeBnum b] [] concl
  else if b = 0 then
    emitRule bAdd0RAxIdx [encodeBnum a] [] concl
  else
    let idP ← emitPAdd a b
    emitRule bAddPosAxIdx [encodePos a, encodePos b, encodePos (a + b)] [idP] concl

def emitPMul (p q : Nat) : EmitM Nat := do
  if p = 0 ∨ q = 0 then throw "emitPMul: expected positive operands"
  else
    let concl := projOp pMulTermIdx [encodePos p, encodePos q, encodePos (p * q)]
    if let some id ← lookupCache? concl then return id
    if p = 1 then
      emitRule pMul1AxIdx [encodePos q] [] concl
    else
      let k := p / 2
      let r := k * q
      let idM ← emitPMul k q
      if p % 2 == 0 then
        emitRule pMulOAxIdx [encodePos k, encodePos q, encodePos r] [idM] concl
      else
        let idA ← emitPAdd (2 * r) q
        emitRule pMulIAxIdx [encodePos k, encodePos q, encodePos r, encodePos (p * q)] [idM, idA] concl
termination_by p

def emitBMul (a b : Nat) : EmitM Nat := do
  let concl := projOp bMulTermIdx [encodeBnum a, encodeBnum b, encodeBnum (a * b)]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    emitRule bMul0LAxIdx [encodeBnum b] [] concl
  else if b = 0 then
    emitRule bMul0RAxIdx [encodeBnum a] [] concl
  else
    let idP ← emitPMul a b
    emitRule bMulPosAxIdx [encodePos a, encodePos b, encodePos (a * b)] [idP] concl

def emitPPow (a e : Nat) : EmitM Nat := do
  if a = 0 ∨ e = 0 then throw "emitPPow: expected positive operands"
  else
    let concl := projOp pPowTermIdx [encodePos a, encodePos e, encodePos (a ^ e)]
    if let some id ← lookupCache? concl then return id
    if e = 1 then
      emitRule pPow1AxIdx [encodePos a] [] concl
    else
      let k := e / 2
      let r := a ^ k
      let s := r * r
      let idP ← emitPPow a k
      let idM1 ← emitPMul r r
      if e % 2 == 0 then
        emitRule pPowOAxIdx [encodePos a, encodePos k, encodePos r, encodePos s] [idP, idM1] concl
      else
        let t := s * a
        let idM2 ← emitPMul s a
        emitRule pPowIAxIdx [encodePos a, encodePos k, encodePos r, encodePos s, encodePos t]
          [idP, idM1, idM2] concl
termination_by e

def emitBPow (a e : Nat) : EmitM Nat := do
  let concl := projOp bPowTermIdx [encodeBnum a, encodeBnum e, encodeBnum (a ^ e)]
  if let some id ← lookupCache? concl then return id
  if e = 0 then
    emitRule bPow0RAxIdx [encodeBnum a] [] concl
  else if a = 0 then
    emitRule bPow0LAxIdx [encodePos e] [] concl
  else if a = 1 then
    emitRule bPow1LAxIdx [encodeBnum e] [] concl
  else
    let idP ← emitPPow a e
    emitRule bPowPosAxIdx [encodePos a, encodePos e, encodePos (a ^ e)] [idP] concl

def emitBShl (a e : Nat) : EmitM Nat := do
  let concl := projOp bShlTermIdx [encodeBnum a, encodeBnum e, encodeBnum (a <<< e)]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    emitRule bShl0LAxIdx [encodeBnum e] [] concl
  else if e = 0 then
    emitRule bShl0RAxIdx [encodeBnum a] [] concl
  else
    let e1 := e - 1
    let r := a <<< e
    let idS ← emitBSucc e1
    let idTail ← emitBShl (2 * a) e1
    emitRule bShlStepAxIdx [encodePos a, encodeBnum e, encodeBnum e1, encodePos r] [idS, idTail] concl
termination_by e

def encodeBbit (b : Bool) : Preterm :=
  .term (if b then btTermIdx else bfTermIdx)

def emitBDivMod (a b : Nat) : EmitM Nat := do
  let q := a / b
  let r := a % b
  let concl := projOp bDivModTermIdx [encodeBnum a, encodeBnum b, encodeBnum q, encodeBnum r]
  if let some id ← lookupCache? concl then return id
  if b == 0 then
    emitRule bDivMod0AxIdx [encodeBnum a] [] concl
  else
    let m := b * q
    let d := b - r
    let idMul ← emitBMul b q
    let idAdd1 ← emitBAdd m r
    let idAdd2 ← emitBAdd r d
    emitRule bDivModPosAxIdx
      [encodeBnum a, encodeBnum q, encodeBnum r, encodeBnum m, encodePos b, encodePos d]
      [idMul, idAdd1, idAdd2] concl

/-- Extended Euclidean Bézout witness `(g, u, v, isLeft)` for `a > 0, b > 0`:
if `isLeft` then `v * b + g = u * a`, else `u * a + g = v * b`. -/
def extGcdBezout (a b : Nat) : Nat × Nat × Nat × Bool :=
  let rec go (r0 r1 : Nat) (s0 s1 t0 t1 : Int) : Nat × Int × Int :=
    if h : r1 = 0 then (r0, s0, t0)
    else
      let q : Int := Int.ofNat (r0 / r1)
      have : r0 % r1 < r1 := Nat.mod_lt r0 (Nat.pos_of_ne_zero h)
      go r1 (r0 % r1) s1 (s0 - q * s1) t1 (t0 - q * t1)
  termination_by r1
  let (g, s, t) := go a b 1 0 0 1
  if s > 0 && t ≤ 0 then
    (g, s.toNat, (-t).toNat, true)
  else
    (g, (-s).toNat, t.toNat, false)

def emitBGcd (a b : Nat) : EmitM Nat := do
  let g := Nat.gcd a b
  let concl := projOp bGcdTermIdx [encodeBnum a, encodeBnum b, encodeBnum g]
  if let some id ← lookupCache? concl then return id
  if a == 0 then
    emitRule bGcd0LAxIdx [encodeBnum b] [] concl
  else if b == 0 then
    emitRule bGcd0RAxIdx [encodeBnum a] [] concl
  else
    let (g', u, v, isLeft) := extGcdBezout a b
    let qa := a / g'
    let qb := b / g'
    let ua := u * a
    let vb := v * b
    let idQa ← emitBMul g' qa
    let idQb ← emitBMul g' qb
    let idUa ← emitBMul u a
    let idVb ← emitBMul v b
    let args := [encodePos a, encodePos b, encodePos g',
      encodeBnum qa, encodeBnum qb, encodeBnum u, encodeBnum v, encodeBnum ua, encodeBnum vb]
    if isLeft then
      let idAdd ← emitBAdd vb g'
      emitRule bGcdBezoutLAxIdx args [idQa, idQb, idUa, idVb, idAdd] concl
    else
      let idAdd ← emitBAdd ua g'
      emitRule bGcdBezoutRAxIdx args [idQa, idQb, idUa, idVb, idAdd] concl

def emitBLog2 (a : Nat) : EmitM Nat := do
  let concl := projOp bLog2TermIdx [encodeBnum a, encodeBnum a.log2]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    emitRule bLog2_0AxIdx [] [] concl
  else if a = 1 then
    emitRule bLog2_1AxIdx [] [] concl
  else
    let k := a / 2
    let r := k.log2
    let idSub ← emitBLog2 k
    let idSucc ← emitBSucc r
    if a % 2 == 0 then
      emitRule bLog2_OAxIdx [encodePos k, encodeBnum r, encodeBnum (r + 1)] [idSub, idSucc] concl
    else
      emitRule bLog2_IAxIdx [encodePos k, encodeBnum r, encodeBnum (r + 1)] [idSub, idSucc] concl
termination_by a

def emitBShr (a e : Nat) : EmitM Nat := do
  let r := Nat.shiftRight a e
  let concl := projOp bShrTermIdx [encodeBnum a, encodeBnum e, encodeBnum r]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    emitRule bShr0LAxIdx [encodeBnum e] [] concl
  else if e = 0 then
    emitRule bShr0RAxIdx [encodeBnum a] [] concl
  else if e > a.log2 then
    let k := a.log2
    let d := e - k
    let idLog ← emitBLog2 a
    let idAdd ← emitBAdd k d
    emitRule bShrHugeAxIdx [encodePos a, encodePos d, encodeBnum k, encodeBnum e] [idLog, idAdd] concl
  else
    let k := a / 2
    let e1 := e - 1
    let idSucc ← emitBSucc e1
    let idSub ← emitBShr k e1
    if a % 2 == 0 then
      emitRule bShrStepOAxIdx [encodePos k, encodePos e, encodeBnum e1, encodeBnum r] [idSucc, idSub] concl
    else
      emitRule bShrStepIAxIdx [encodePos k, encodePos e, encodeBnum e1, encodeBnum r] [idSucc, idSub] concl
termination_by a

def emitBBitStep (r : Nat) (bit : Bool) : EmitM Nat := do
  let out := 2 * r + (if bit then 1 else 0)
  let concl := projOp bBitStepTermIdx [encodeBnum r, encodeBbit bit, encodeBnum out]
  if let some id ← lookupCache? concl then return id
  if r == 0 then
    if bit then emitRule bBitStep0TAxIdx [] [] concl
    else emitRule bBitStep0FAxIdx [] [] concl
  else
    if bit then emitRule bBitStepPTAxIdx [encodePos r] [] concl
    else emitRule bBitStepPFAxIdx [encodePos r] [] concl

def emitBSel (bit : Bool) (x : Nat) : EmitM Nat := do
  let out := if bit then x else 0
  let concl := projOp bSelTermIdx [encodeBbit bit, encodeBnum x, encodeBnum out]
  if let some id ← lookupCache? concl then return id
  if bit then emitRule bSelTAxIdx [encodeBnum x] [] concl
  else emitRule bSelFAxIdx [encodeBnum x] [] concl

def bwEvalBool (o01 o10 o11 : Bool) : Bool → Bool → Bool
  | false, false => false
  | false, true  => o01
  | true,  false => o10
  | true,  true  => o11

def emitBBitwise (o01 o10 o11 : Bool) (a b : Nat) : EmitM Nat := do
  let out := Nat.bitwise (bwEvalBool o01 o10 o11) a b
  let to1 := encodeBbit o01; let to2 := encodeBbit o10; let to3 := encodeBbit o11
  let concl := projOp bBitwiseTermIdx [to1, to2, to3, encodeBnum a, encodeBnum b, encodeBnum out]
  if let some id ← lookupCache? concl then return id
  if a = 0 then
    let idS ← emitBSel o01 b
    emitRule bBw0LAxIdx [to1, to2, to3, encodeBnum b, encodeBnum out] [idS] concl
  else if b = 0 then
    let idS ← emitBSel o10 a
    emitRule bBw0RAxIdx [to1, to2, to3, encodeBnum a, encodeBnum out] [idS] concl
  else if a = 1 ∧ b = 1 then
    let idSt ← emitBBitStep 0 o11
    emitRule bBw11AxIdx [to1, to2, to3, encodeBnum out] [idSt] concl
  else if a = 1 then
    let kb := b / 2
    let r := if o01 then kb else 0
    let idS ← emitBSel o01 kb
    if b % 2 == 0 then
      let idSt ← emitBBitStep r o10
      emitRule bBw1OAxIdx [to1, to2, to3, encodePos kb, encodeBnum r, encodeBnum out] [idS, idSt] concl
    else
      let idSt ← emitBBitStep r o11
      emitRule bBw1IAxIdx [to1, to2, to3, encodePos kb, encodeBnum r, encodeBnum out] [idS, idSt] concl
  else if b = 1 then
    let ka := a / 2
    let r := if o10 then ka else 0
    let idS ← emitBSel o10 ka
    if a % 2 == 0 then
      let idSt ← emitBBitStep r o01
      emitRule bBwO1AxIdx [to1, to2, to3, encodePos ka, encodeBnum r, encodeBnum out] [idS, idSt] concl
    else
      let idSt ← emitBBitStep r o11
      emitRule bBwI1AxIdx [to1, to2, to3, encodePos ka, encodeBnum r, encodeBnum out] [idS, idSt] concl
  else
    let ka := a / 2; let kb := b / 2
    let r := Nat.bitwise (bwEvalBool o01 o10 o11) ka kb
    let idSub ← emitBBitwise o01 o10 o11 ka kb
    let args := [to1, to2, to3, encodePos ka, encodePos kb, encodeBnum r, encodeBnum out]
    match a % 2 == 1, b % 2 == 1 with
    | false, false =>
        let idSt ← emitBBitStep r false
        emitRule bBwOOAxIdx args [idSub, idSt] concl
    | false, true =>
        let idSt ← emitBBitStep r o01
        emitRule bBwOIAxIdx args [idSub, idSt] concl
    | true, false =>
        let idSt ← emitBBitStep r o10
        emitRule bBwIOAxIdx args [idSub, idSt] concl
    | true, true =>
        let idSt ← emitBBitStep r o11
        emitRule bBwIIAxIdx args [idSub, idSt] concl
termination_by a + b

/-! ## Direct capture-avoiding substitution, bidirectional freshening, and total `emitAlpha` -/

/-- Single-pass worker for `emitSubstDirect`: returns `none` when `x` does not occur anywhere in
`body` (allowing a single `substFresh` at each maximal unchanged subtree in linear time). -/
def emitSubstDirectAux (x : Nat) (a body : Preterm) : EmitM (Option (Preterm × Nat)) := do
  match body with
  | .var i =>
      if i == x then
        let id ← emitCoreRule .substVar [.var x, a] []
          (op .subst [.var x, a, .var x, a])
        return some (a, id)
      else
        return none
  | .term _ =>
      return none
  | .app (.app (.term tid) f) t =>
      if tid == Symbol.app.ctorIdx then
        let rf ← emitSubstDirectAux x a f
        let rt ← emitSubstDirectAux x a t
        match rf, rt with
        | none, none => return none
        | some (g, idF), none =>
            let idT ← emitCoreRule .substFresh [.var x, a, t] []
              (op .subst [.var x, a, t, t])
            let res := op .app [g, t]
            let id ← emitCoreRule .substApp [.var x, a, f, t, g, t] [idF, idT]
              (op .subst [.var x, a, body, res])
            return some (res, id)
        | none, some (u, idT) =>
            let idF ← emitCoreRule .substFresh [.var x, a, f] []
              (op .subst [.var x, a, f, f])
            let res := op .app [f, u]
            let id ← emitCoreRule .substApp [.var x, a, f, t, f, u] [idF, idT]
              (op .subst [.var x, a, body, res])
            return some (res, id)
        | some (g, idF), some (u, idT) =>
            let res := op .app [g, u]
            let id ← emitCoreRule .substApp [.var x, a, f, t, g, u] [idF, idT]
              (op .subst [.var x, a, body, res])
            return some (res, id)
      else if !occursB x body then
        return none
      else
        throw "emitSubstDirect: unrecognized 2-arg preterm containing variable"
  | .app (.app (.app (.term tid) a0) b) s =>
      if tid == Symbol.lam.ctorIdx then
        match a0 with
        | .var y =>
            if y == x then
              throw s!"emitSubstDirect: DV clash at lam binder y={y} while substituting x={x}"
            let rb ← emitSubstDirectAux x a b
            let rs ← emitSubstDirectAux x a s
            match rb, rs with
            | none, none => return none
            | _, _ =>
                if occursB y a || occursB y b then
                  throw s!"emitSubstDirect: DV clash at lam binder y={y} while substituting x={x}"
                let (c, idB) ← match rb with
                  | some r => pure r
                  | none =>
                      let id ← emitCoreRule .substFresh [.var x, a, b] []
                        (op .subst [.var x, a, b, b])
                      pure (b, id)
                let (t, idS) ← match rs with
                  | some r => pure r
                  | none =>
                      let id ← emitCoreRule .substFresh [.var x, a, s] []
                        (op .subst [.var x, a, s, s])
                      pure (s, id)
                let res := op .lam [.var y, c, t]
                let id ← emitCoreRule .substLam [.var x, .var y, a, b, c, s, t] [idB, idS]
                  (op .subst [.var x, a, body, res])
                return some (res, id)
        | _ =>
            if !occursB x body then return none
            else throw "emitSubstDirect: non-var lam binder"
      else if tid == Symbol.pi.ctorIdx then
        match a0 with
        | .var y =>
            if y == x then
              throw s!"emitSubstDirect: DV clash at pi binder y={y} while substituting x={x}"
            let rb ← emitSubstDirectAux x a b
            let rs ← emitSubstDirectAux x a s
            match rb, rs with
            | none, none => return none
            | _, _ =>
                if occursB y a || occursB y b then
                  throw s!"emitSubstDirect: DV clash at pi binder y={y} while substituting x={x}"
                let (c, idB) ← match rb with
                  | some r => pure r
                  | none =>
                      let id ← emitCoreRule .substFresh [.var x, a, b] []
                        (op .subst [.var x, a, b, b])
                      pure (b, id)
                let (t, idS) ← match rs with
                  | some r => pure r
                  | none =>
                      let id ← emitCoreRule .substFresh [.var x, a, s] []
                        (op .subst [.var x, a, s, s])
                      pure (s, id)
                let res := op .pi [.var y, c, t]
                let id ← emitCoreRule .substPi [.var x, .var y, a, b, c, s, t] [idB, idS]
                  (op .subst [.var x, a, body, res])
                return some (res, id)
        | _ =>
            if !occursB x body then return none
            else throw "emitSubstDirect: non-var pi binder"
      else if tid == projTermIdx then
        match ← emitSubstDirectAux x a s with
        | none => return none
        | some (t, idS) =>
            let res := mkProj a0 b t
            let id ← emitRule substProjAxIdx [.var x, a, a0, b, s, t] [idS]
              (op .subst [.var x, a, body, res])
            return some (res, id)
      else if !occursB x body then
        return none
      else
        throw "emitSubstDirect: unrecognized 3-arg preterm containing variable"
  | _ =>
      if !occursB x body then return none
      else throw "emitSubstDirect: unrecognized preterm containing variable"
termination_by structural body

/-- Direct structural `subst x a body res` assuming `¬ occurs x a`, no shadowing of `x` in `body`,
and no inner binder `y` of `body` occurring in `a` or in its own domain. -/
def emitSubstDirect (x : Nat) (a body : Preterm) : EmitM (Preterm × Nat) := do
  if occursB x a then
    throw s!"emitSubstDirect: DV violation: x={x} occurs in replacement term"
  match ← emitSubstDirectAux x a body with
  | some res => return res
  | none =>
      let id ← emitCoreRule .substFresh [.var x, a, body] []
        (op .subst [.var x, a, body, body])
      return (body, id)

/-- Bottom-up binder freshening returning `none` for binder-free subtrees (zero DAG nodes emitted
on unchanged subtrees) and emitting backward proofs only when `needBwd = true`. -/
def emitFreshenOpt (needBwd : Bool) (next : Nat) (t : Preterm) :
    EmitM (Option (Preterm × Nat × Option Nat × Nat)) := do
  match t with
  | .app (.app (.term tid) f) a =>
      if tid == Symbol.app.ctorIdx then
        let rf ← emitFreshenOpt needBwd next f
        let ra ← emitFreshenOpt needBwd next a
        match rf, ra with
        | none, none => return none
        | some (f', dfF, dfB?, n1), none =>
            let idRefA ← emitAlphaRule .alphaRefl [a] [] (alphaOp a a)
            let t' := op .app [f', a]
            let idF ← emitAlphaRule .alphaApp [f, f', a, a] [dfF, idRefA] (alphaOp t t')
            let idB? ← if needBwd then
              match dfB? with
              | some dfB =>
                  let idB ← emitAlphaRule .alphaApp [f', f, a, a] [dfB, idRefA] (alphaOp t' t)
                  pure (some idB)
              | none => throw "emitFreshenOpt: missing backward app-fn proof"
            else pure none
            return some (t', idF, idB?, n1)
        | none, some (a', daF, daB?, n2) =>
            let idRefF ← emitAlphaRule .alphaRefl [f] [] (alphaOp f f)
            let t' := op .app [f, a']
            let idF ← emitAlphaRule .alphaApp [f, f, a, a'] [idRefF, daF] (alphaOp t t')
            let idB? ← if needBwd then
              match daB? with
              | some daB =>
                  let idB ← emitAlphaRule .alphaApp [f, f, a', a] [idRefF, daB] (alphaOp t' t)
                  pure (some idB)
              | none => throw "emitFreshenOpt: missing backward app-arg proof"
            else pure none
            return some (t', idF, idB?, n2)
        | some (f', dfF, dfB?, n1), some (a', daF, daB?, n2) =>
            let t' := op .app [f', a']
            let idF ← emitAlphaRule .alphaApp [f, f', a, a'] [dfF, daF] (alphaOp t t')
            let idB? ← if needBwd then
              match dfB?, daB? with
              | some dfB, some daB =>
                  let idB ← emitAlphaRule .alphaApp [f', f, a', a] [dfB, daB] (alphaOp t' t)
                  pure (some idB)
              | _, _ => throw "emitFreshenOpt: missing backward app proofs"
            else pure none
            return some (t', idF, idB?, max n1 n2)
      else
        return none
  | .app (.app (.app (.term tid) a0) tA) tb =>
      if tid == projTermIdx then
        match ← emitFreshenOpt needBwd next tb with
        | none => return none
        | some (s', dsF, dsB?, n1) =>
            let t' := mkProj a0 tA s'
            let idF ← emitRule alphaProjAxIdx [a0, tA, tb, s'] [dsF] (alphaOp t t')
            let idB? ← if needBwd then
              match dsB? with
              | some dsB =>
                  let idB ← emitRule alphaProjAxIdx [a0, tA, s', tb] [dsB] (alphaOp t' t)
                  pure (some idB)
              | none => throw "emitFreshenOpt: missing backward proj proof"
            else pure none
            return some (t', idF, idB?, n1)
      else if tid == Symbol.lam.ctorIdx then
        match a0 with
        | .var y =>
            let z := next
            let (tA', dAF, dAB?, n1) ← match ← emitFreshenOpt needBwd (next + 1) tA with
              | some r => pure r
              | none =>
                  let idRef ← emitAlphaRule .alphaRefl [tA] [] (alphaOp tA tA)
                  pure (tA, idRef, if needBwd then some idRef else none, next + 1)
            let (tb1, dbF, dbB?, n2) ← match ← emitFreshenOpt needBwd (next + 1) tb with
              | some r => pure r
              | none =>
                  let idRef ← emitAlphaRule .alphaRefl [tb] [] (alphaOp tb tb)
                  pure (tb, idRef, if needBwd then some idRef else none, next + 1)
            let (tb2, idSubFwd) ← emitSubstDirect y (.var z) tb1
            let tMid := op .lam [.var y, tA', tb1]
            let t' := op .lam [.var z, tA', tb2]
            let idCongF ← emitAlphaRule .alphaLamCong [.var y, tA, tA', tb, tb1] [dAF, dbF] (alphaOp t tMid)
            let idRenF ← emitAlphaRule .alphaLamRename [.var y, .var z, tA', tb1, tb2] [idSubFwd] (alphaOp tMid t')
            let idF ← emitAlphaRule .alphaTrans [t, tMid, t'] [idCongF, idRenF] (alphaOp t t')
            let idB? ← if needBwd then
              let (tb1Chk, idSubBwd) ← emitSubstDirect z (.var y) tb2
              if tb1Chk != tb1 then
                throw "emitFreshenOpt: reverse lam substitution mismatch"
              match dAB?, dbB? with
              | some dAB, some dbB =>
                  let idRenB ← emitAlphaRule .alphaLamRename [.var z, .var y, tA', tb2, tb1] [idSubBwd] (alphaOp t' tMid)
                  let idCongB ← emitAlphaRule .alphaLamCong [.var y, tA', tA, tb1, tb] [dAB, dbB] (alphaOp tMid t)
                  let idB ← emitAlphaRule .alphaTrans [t', tMid, t] [idRenB, idCongB] (alphaOp t' t)
                  pure (some idB)
              | _, _ => throw "emitFreshenOpt: missing backward lam proofs"
            else pure none
            return some (t', idF, idB?, max (z + 1) (max n1 n2))
        | _ => return none
      else if tid == Symbol.pi.ctorIdx then
        match a0 with
        | .var y =>
            let z := next
            let (tA', dAF, dAB?, n1) ← match ← emitFreshenOpt needBwd (next + 1) tA with
              | some r => pure r
              | none =>
                  let idRef ← emitAlphaRule .alphaRefl [tA] [] (alphaOp tA tA)
                  pure (tA, idRef, if needBwd then some idRef else none, next + 1)
            let (tb1, dbF, dbB?, n2) ← match ← emitFreshenOpt needBwd (next + 1) tb with
              | some r => pure r
              | none =>
                  let idRef ← emitAlphaRule .alphaRefl [tb] [] (alphaOp tb tb)
                  pure (tb, idRef, if needBwd then some idRef else none, next + 1)
            let (tb2, idSubFwd) ← emitSubstDirect y (.var z) tb1
            let tMid := op .pi [.var y, tA', tb1]
            let t' := op .pi [.var z, tA', tb2]
            let idCongF ← emitAlphaRule .alphaPiCong [.var y, tA, tA', tb, tb1] [dAF, dbF] (alphaOp t tMid)
            let idRenF ← emitAlphaRule .alphaPiRename [.var y, .var z, tA', tb1, tb2] [idSubFwd] (alphaOp tMid t')
            let idF ← emitAlphaRule .alphaTrans [t, tMid, t'] [idCongF, idRenF] (alphaOp t t')
            let idB? ← if needBwd then
              let (tb1Chk, idSubBwd) ← emitSubstDirect z (.var y) tb2
              if tb1Chk != tb1 then
                throw "emitFreshenOpt: reverse pi substitution mismatch"
              match dAB?, dbB? with
              | some dAB, some dbB =>
                  let idRenB ← emitAlphaRule .alphaPiRename [.var z, .var y, tA', tb2, tb1] [idSubBwd] (alphaOp t' tMid)
                  let idCongB ← emitAlphaRule .alphaPiCong [.var y, tA', tA, tb1, tb] [dAB, dbB] (alphaOp tMid t)
                  let idB ← emitAlphaRule .alphaTrans [t', tMid, t] [idRenB, idCongB] (alphaOp t' t)
                  pure (some idB)
              | _, _ => throw "emitFreshenOpt: missing backward pi proofs"
            else pure none
            return some (t', idF, idB?, max (z + 1) (max n1 n2))
        | _ => return none
      else
        return none
  | _ => return none
termination_by structural t

/-- Forward-only bottom-up binder freshening emitting `alpha t t'`. -/
def emitFreshenFwd (next : Nat) (t : Preterm) : EmitM (Preterm × Nat × Nat) := do
  match ← emitFreshenOpt false next t with
  | some (t', idF, _, n') => return (t', idF, n')
  | none =>
      let id ← emitAlphaRule .alphaRefl [t] [] (alphaOp t t)
      return (t, id, next)

/-- Bottom-up binder freshening emitting BOTH `alpha t t'` and `alpha t' t` (without `alphaSymm`),
given `next > maxVar t`. Every binder in `t'` is fresh and distinct in `[next, next')`, with every
domain strictly below its own binder. -/
def emitFreshenBi (next : Nat) (t : Preterm) : EmitM (Preterm × Nat × Nat × Nat) := do
  match ← emitFreshenOpt true next t with
  | some (t', idF, some idB, n') => return (t', idF, idB, n')
  | some (_, _, none, _) => throw "emitFreshenBi: missing backward proof"
  | none =>
      let id ← emitAlphaRule .alphaRefl [t] [] (alphaOp t t)
      return (t, id, id, next)

/-- Find the smallest variable index `≥ start` not occurring in any preterm in `avoid`. -/
def smallestFreeVarAvoid (start : Nat) (avoid : List Preterm) : Nat :=
  let rec go (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | fuel' + 1 => if avoid.any (occursB c) then go fuel' (c + 1) else c
  go (maxVarList avoid + 2) start

def hasBinderPreterm : Preterm → Bool
  | .var _ | .term _ => false
  | .app (.app (.app (.term tid) (.var _)) dom) body =>
      if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then true
      else hasBinderPreterm dom || hasBinderPreterm body
  | .app f a => hasBinderPreterm f || hasBinderPreterm a

def freeVarsPretermAux (bound : Std.HashSet Nat) (acc : Std.HashSet Nat) :
    Preterm → Std.HashSet Nat
  | .var v => if bound.contains v then acc else acc.insert v
  | .term _ => acc
  | .app (.app (.app (.term tid) (.var y)) dom) body =>
      if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        let acc1 := freeVarsPretermAux bound acc dom
        freeVarsPretermAux (bound.insert y) acc1 body
      else
        let acc0 := if bound.contains y then acc else acc.insert y
        let acc1 := freeVarsPretermAux bound acc0 dom
        freeVarsPretermAux bound acc1 body
  | .app f a => freeVarsPretermAux bound (freeVarsPretermAux bound acc f) a

def smallestFreeSlotHash (start : Nat) (used : Std.HashSet Nat) : Nat :=
  let rec go (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | fuel' + 1 => if used.contains c then go fuel' (c + 1) else c
  go (used.size + 2) start

def compactBindersPretermAux (minSlot : Nat) (ren : Std.HashMap Nat Nat) (used : Std.HashSet Nat) :
    Preterm → Preterm
  | .var v => .var (ren.getD v v)
  | .term k => .term k
  | .app (.app (.app (.term tid) (.var y)) dom) body =>
      if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        let z := smallestFreeSlotHash minSlot used
        let used' := used.insert z
        let dom' := compactBindersPretermAux minSlot ren used' dom
        let body' := compactBindersPretermAux minSlot (ren.insert y z) used' body
        .app (.app (.app (.term tid) (.var z)) dom') body'
      else
        .app (.app (.app (.term tid) (.var (ren.getD y y)))
          (compactBindersPretermAux minSlot ren used dom))
          (compactBindersPretermAux minSlot ren used body)
  | .app f a =>
      .app (compactBindersPretermAux minSlot ren used f)
           (compactBindersPretermAux minSlot ren used a)

/-- Compact internal binders of a domain preterm `t` into the lowest reusable slots `≥ minSlot`
that avoid all free variables of `t` (preserving alpha-equivalence identically). Triggered only
when `maxVar t > minSlot + 12` so small proofs emit zero extra alpha steps while deep telescopes
(e.g. `match_1_10`) never bloat `tScope` past MMB's 55-variable limit. -/
def compactDomainIfHigh (minSlot : Nat) (t : Preterm) : Preterm :=
  if maxVar t > minSlot + 12 && hasBinderPreterm t then
    let fv := freeVarsPretermAux ∅ ∅ t
    compactBindersPretermAux minSlot ∅ fv t
  else t

def hasHighBoundVar (limit : Nat) : Preterm → Bool
  | .var _ | .term _ => false
  | .app (.app (.app (.term tid) (.var y)) dom) body =>
      if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        y > limit || hasHighBoundVar limit dom || hasHighBoundVar limit body
      else hasHighBoundVar limit dom || hasHighBoundVar limit body
  | .app f a => hasHighBoundVar limit f || hasHighBoundVar limit a

/-- Always compact internal binders of `t` into the lowest reusable slots `≥ minSlot` avoiding
free variables of `t` (when `t` has binders). Used on demand when a derivation or multi-premise
rule node would otherwise accumulate too many distinct dummy variables for MMB's 55-var limit. -/
def compactBindersPreterm (minSlot : Nat) (t : Preterm) : Preterm :=
  if hasBinderPreterm t then
    let fv := freeVarsPretermAux ∅ ∅ t
    compactBindersPretermAux minSlot ∅ fv t
  else t

/-- Find the smallest bound-variable slot `≥ 1` safe for internal binders of an `expr`
(avoiding `avoid`, and inside a `LocalLemmaSpec` skipping `{worldBound + 1 .. max depFloor minFresh}`
so context variables `x_r`, regular vars `G, A_r` — even when `H_L = 0, k = 0` where `G = var 1` —
and active enclosing `lamDF` scope binders up to `minFresh` are never used, while already-allocated
world bound slots `1 .. worldBound` are freely reused). -/
def smallestFreeExprVar (st : ProjDAGState) (avoid : List Preterm) : Nat :=
  let skipLo := st.worldBound
  let skipHi := max st.depFloor st.minFresh
  let rec go (fuel c : Nat) : Nat :=
    match fuel with
    | 0 => c
    | fuel' + 1 =>
        let skip := st.isLocalLemma && skipLo < c && c ≤ skipHi
        if skip || avoid.any (occursB c) then go fuel' (c + 1) else c
  go (maxVarList avoid + skipHi + 3) 1

/-- Always compact internal binders of `t` into the lowest reusable bound slots avoiding free vars
of `t` and (inside a `LocalLemmaSpec`) the range `{worldBound + 1 .. max depFloor minFresh}`. -/
def compactBindersWithState (st : ProjDAGState) (t : Preterm) : Preterm :=
  if hasBinderPreterm t then
    let fv0 := freeVarsPretermAux ∅ ∅ t
    let fv :=
      if st.isLocalLemma then
        let lo := st.worldBound + 1
        let hi := max st.depFloor st.minFresh
        (List.range (hi + 1 - lo)).foldl (fun s i => s.insert (lo + i)) fv0
      else fv0
    compactBindersPretermAux 1 ∅ fv t
  else t

/-- Compact internal binders of a domain preterm `t` into the lowest reusable bound slots when
`maxVar t` exceeds the cheap slot budget. -/
def compactDomainIfHighWithState (st : ProjDAGState) (t : Preterm) : Preterm :=
  let thresh := if !st.isLocalLemma then 13 else st.freshHint - 1
  if maxVar t > thresh && hasBinderPreterm t then
    compactBindersWithState st t
  else t

def countDummyVars (floor : Nat) (ts : List Preterm) : Nat :=
  let s := ts.foldl (fun acc t => collectVarsFrom floor acc t) (∅ : Std.HashSet Nat)
  s.size

/-- Check whether `body` can directly rename `fromVar → toVar` via `emitSubstDirect` without
needing `emitFreshenBi` (i.e. `toVar` does not occur anywhere in `body`, and wherever `fromVar`
actually occurs, no inner binder `y` shadows `fromVar` or occurs in its own domain). -/
def noBadRenameBinders (fromVar : Nat) : Preterm → Bool
  | .var _ | .term _ => true
  | t@(.app (.app (.app (.term tid) (.var y)) dom) body) =>
      if !occursB fromVar t then true
      else if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        y != fromVar && !occursB y dom &&
        noBadRenameBinders fromVar dom && noBadRenameBinders fromVar body
      else
        noBadRenameBinders fromVar dom && noBadRenameBinders fromVar body
  | t@(.app f a) =>
      if !occursB fromVar t then true
      else noBadRenameBinders fromVar f && noBadRenameBinders fromVar a

def canDirectRename (fromVar toVar : Nat) (body : Preterm) : Bool :=
  fromVar != toVar && !occursB toVar body && noBadRenameBinders fromVar body

/-- Surgical capture-avoiding freshening for `emitSubstDirect x val t` (forward-only or
bidirectional when `needBwd = true`):
- Skips every subtree where `x` does not occur (`none` -> 0 renames, 0 fresh variables).
- Renames ONLY binders `y` that actually collide (`y == x || occursB y val || occursB y A'`),
  picking the smallest safe low variable `z` instead of monotonically climbing `maxVar + 1`. -/
def emitFreshenForSubstOpt (needBwd : Bool) (x : Nat) (val : Preterm) (t : Preterm) :
    EmitM (Option (Preterm × Nat × Option Nat)) := do
  if !occursB x t then return none
  match t with
  | .app (.app (.term tid) f) a =>
      if tid == Symbol.app.ctorIdx then
        let rf ← emitFreshenForSubstOpt needBwd x val f
        let ra ← emitFreshenForSubstOpt needBwd x val a
        match rf, ra with
        | none, none => return none
        | some (f', dfF, dfB?), none =>
            let idRefA ← emitAlphaRule .alphaRefl [a] [] (alphaOp a a)
            let t' := op .app [f', a]
            let idF ← emitAlphaRule .alphaApp [f, f', a, a] [dfF, idRefA] (alphaOp t t')
            let idB? ← if needBwd then
              match dfB? with
              | some dfB => some <$> emitAlphaRule .alphaApp [f', f, a, a] [dfB, idRefA] (alphaOp t' t)
              | none => throw "emitFreshenForSubstOpt: missing backward app-fn proof"
            else pure none
            return some (t', idF, idB?)
        | none, some (a', daF, daB?) =>
            let idRefF ← emitAlphaRule .alphaRefl [f] [] (alphaOp f f)
            let t' := op .app [f, a']
            let idF ← emitAlphaRule .alphaApp [f, f, a, a'] [idRefF, daF] (alphaOp t t')
            let idB? ← if needBwd then
              match daB? with
              | some daB => some <$> emitAlphaRule .alphaApp [f, f, a', a] [idRefF, daB] (alphaOp t' t)
              | none => throw "emitFreshenForSubstOpt: missing backward app-arg proof"
            else pure none
            return some (t', idF, idB?)
        | some (f', dfF, dfB?), some (a', daF, daB?) =>
            let t' := op .app [f', a']
            let idF ← emitAlphaRule .alphaApp [f, f', a, a'] [dfF, daF] (alphaOp t t')
            let idB? ← if needBwd then
              match dfB?, daB? with
              | some dfB, some daB => some <$> emitAlphaRule .alphaApp [f', f, a', a] [dfB, daB] (alphaOp t' t)
              | _, _ => throw "emitFreshenForSubstOpt: missing backward app proofs"
            else pure none
            return some (t', idF, idB?)
      else return none
  | .app (.app (.app (.term tid) a0) tA) tb =>
      if tid == projTermIdx then
        match ← emitFreshenForSubstOpt needBwd x val tb with
        | none => return none
        | some (s', dsF, dsB?) =>
            let t' := mkProj a0 tA s'
            let idF ← emitRule alphaProjAxIdx [a0, tA, tb, s'] [dsF] (alphaOp t t')
            let idB? ← if needBwd then
              match dsB? with
              | some dsB => some <$> emitRule alphaProjAxIdx [a0, tA, s', tb] [dsB] (alphaOp t' t)
              | none => throw "emitFreshenForSubstOpt: missing backward proj proof"
            else pure none
            return some (t', idF, idB?)
      else if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        let isLam := tid == Symbol.lam.ctorIdx
        let mkBind (v : Nat) (dom body : Preterm) : Preterm :=
          if isLam then op .lam [.var v, dom, body] else op .pi [.var v, dom, body]
        let emitCong (v : Nat) (A1 A2 b1 b2 : Preterm) (idA idB : Nat) : EmitM Nat :=
          if isLam then emitAlphaRule .alphaLamCong [.var v, A1, A2, b1, b2] [idA, idB]
            (alphaOp (mkBind v A1 b1) (mkBind v A2 b2))
          else emitAlphaRule .alphaPiCong [.var v, A1, A2, b1, b2] [idA, idB]
            (alphaOp (mkBind v A1 b1) (mkBind v A2 b2))
        let emitRen (v1 v2 : Nat) (A b1 b2 : Preterm) (idSub : Nat) : EmitM Nat :=
          if isLam then emitAlphaRule .alphaLamRename [.var v1, .var v2, A, b1, b2] [idSub]
            (alphaOp (mkBind v1 A b1) (mkBind v2 A b2))
          else emitAlphaRule .alphaPiRename [.var v1, .var v2, A, b1, b2] [idSub]
            (alphaOp (mkBind v1 A b1) (mkBind v2 A b2))
        match a0 with
        | .var y =>
            let rA ← emitFreshenForSubstOpt needBwd x val tA
            let (tA', dAF?, dAB?) := match rA with
              | some (a', dF, dB?) => (a', some dF, dB?)
              | none => (tA, none, none)
            let rB ← if y == x then pure none else emitFreshenForSubstOpt needBwd x val tb
            let (tb1, dBF?, dBB?) := match rB with
              | some (b', dF, dB?) => (b', some dF, dB?)
              | none => (tb, none, none)
            let st ← get
            let needRenameY := (1 ≤ y && y ≤ st.exprDepFloor) || y == x || occursB y val || occursB y tA'
            if !needRenameY then
              match dAF?, dBF? with
              | none, none => return none
              | some dAF, none =>
                  let idRefB ← emitAlphaRule .alphaRefl [tb] [] (alphaOp tb tb)
                  let idF ← emitCong y tA tA' tb tb dAF idRefB
                  let idB? ← if needBwd then
                    match dAB? with
                    | some dAB => some <$> emitCong y tA' tA tb tb dAB idRefB
                    | none => throw "emitFreshenForSubstOpt: missing backward dom proof"
                  else pure none
                  return some (mkBind y tA' tb, idF, idB?)
              | none, some dBF =>
                  let idRefA ← emitAlphaRule .alphaRefl [tA] [] (alphaOp tA tA)
                  let idF ← emitCong y tA tA tb tb1 idRefA dBF
                  let idB? ← if needBwd then
                    match dBB? with
                    | some dBB => some <$> emitCong y tA tA tb1 tb idRefA dBB
                    | none => throw "emitFreshenForSubstOpt: missing backward body proof"
                  else pure none
                  return some (mkBind y tA tb1, idF, idB?)
              | some dAF, some dBF =>
                  let idF ← emitCong y tA tA' tb tb1 dAF dBF
                  let idB? ← if needBwd then
                    match dAB?, dBB? with
                    | some dAB, some dBB => some <$> emitCong y tA' tA tb1 tb dAB dBB
                    | _, _ => throw "emitFreshenForSubstOpt: missing backward binder proofs"
                  else pure none
                  return some (mkBind y tA' tb1, idF, idB?)
            else
              let z := smallestFreeExprVar st [val, tA', tb1, .var x, .var y]
              let (tb2, dB2F?, dB2B?) ←
                if canDirectRename y z tb1 then pure (tb1, dBF?, dBB?)
                else
                  let next := max (max st.depFloor st.minFresh) (max (maxVar val) (max (maxVar tA') (max (maxVar tb1) (max x y)))) + 1
                  match ← emitFreshenOpt needBwd next tb1 with
                  | none => pure (tb1, dBF?, dBB?)
                  | some (bf, dF, dB?, _) =>
                      let dF' ← match dBF? with
                        | none => pure (some dF)
                        | some dBF => some <$> emitAlphaRule .alphaTrans [tb, tb1, bf] [dBF, dF] (alphaOp tb bf)
                      let dB' ← if needBwd then
                        match dB?, dBB? with
                        | some dB, none => pure (some dB)
                        | some dB, some dBB => some <$> emitAlphaRule .alphaTrans [bf, tb1, tb] [dB, dBB] (alphaOp bf tb)
                        | none, _ => throw "emitFreshenForSubstOpt: missing backward freshen proof"
                      else pure none
                      pure (bf, dF', dB')
              let z' := if occursB z tb2 then smallestFreeExprVar st [val, tA', tb2, .var x, .var y] else z
              let (tbRen, idSub) ← emitSubstDirect y (.var z') tb2
              let tMid := mkBind y tA' tb2
              let t' := mkBind z' tA' tbRen
              let idRenF ← emitRen y z' tA' tb2 tbRen idSub
              let idF ← match dAF?, dB2F? with
                | none, none => pure idRenF
                | some dAF, none =>
                    let idRefB ← emitAlphaRule .alphaRefl [tb] [] (alphaOp tb tb)
                    let idCong ← emitCong y tA tA' tb tb dAF idRefB
                    emitAlphaRule .alphaTrans [t, tMid, t'] [idCong, idRenF] (alphaOp t t')
                | none, some dBF =>
                    let idRefA ← emitAlphaRule .alphaRefl [tA] [] (alphaOp tA tA)
                    let idCong ← emitCong y tA tA tb tb2 idRefA dBF
                    emitAlphaRule .alphaTrans [t, tMid, t'] [idCong, idRenF] (alphaOp t t')
                | some dAF, some dBF =>
                    let idCong ← emitCong y tA tA' tb tb2 dAF dBF
                    emitAlphaRule .alphaTrans [t, tMid, t'] [idCong, idRenF] (alphaOp t t')
              let idB? ← if needBwd then
                let (tb2Chk, idSubB) ← emitSubstDirect z' (.var y) tbRen
                if tb2Chk != tb2 then
                  throw "emitFreshenForSubstOpt: reverse rename mismatch"
                let idRenB ← emitRen z' y tA' tbRen tb2 idSubB
                match dAB?, dB2B? with
                | none, none => pure (some idRenB)
                | some dAB, none =>
                    let idRefB ← emitAlphaRule .alphaRefl [tb] [] (alphaOp tb tb)
                    let idCongB ← emitCong y tA' tA tb tb dAB idRefB
                    some <$> emitAlphaRule .alphaTrans [t', tMid, t] [idRenB, idCongB] (alphaOp t' t)
                | none, some dBB =>
                    let idRefA ← emitAlphaRule .alphaRefl [tA] [] (alphaOp tA tA)
                    let idCongB ← emitCong y tA tA tb2 tb idRefA dBB
                    some <$> emitAlphaRule .alphaTrans [t', tMid, t] [idRenB, idCongB] (alphaOp t' t)
                | some dAB, some dBB =>
                    let idCongB ← emitCong y tA' tA tb2 tb dAB dBB
                    some <$> emitAlphaRule .alphaTrans [t', tMid, t] [idRenB, idCongB] (alphaOp t' t)
              else pure none
              return some (t', idF, idB?)
        | _ => return none
      else return none
  | _ => return none
termination_by structural t

def emitFreshenForSubst (x : Nat) (val : Preterm) (t : Preterm) :
    EmitM (Option (Preterm × Nat)) := do
  match ← emitFreshenForSubstOpt false x val t with
  | none => return none
  | some (t', idF, _) => return some (t', idF)

/-- Total alpha-equivalence proof emitter for any two alpha-equivalent `core + proj` preterms.
Checks `st.cache` top-down, avoids `emitFreshenBi` whenever direct single-variable renaming
satisfies MM0's DV constraints, and short-circuits pure renames without redundant `cong`/`trans`. -/
def emitAlpha (fuel : Nat) (t1 t2 : Preterm) : EmitM Nat := do
  if t1 == t2 then
    return ← emitAlphaRule .alphaRefl [t1] [] (alphaOp t1 t2)
  let target := alphaOp t1 t2
  if let some id ← lookupCache? target then
    return id
  match fuel with
  | 0 => throw "emitAlpha: recursion fuel exhausted"
  | fuel' + 1 =>
      if let (some (f1, a1), some (f2, a2)) := (asApp? t1, asApp? t2) then
        let idF ← emitAlpha fuel' f1 f2
        let idA ← emitAlpha fuel' a1 a2
        emitAlphaRule .alphaApp [f1, f2, a1, a2] [idF, idA] target
      else if let (some (tn1, i1, s1), some (tn2, i2, s2)) := (asProj? t1, asProj? t2) then
        if tn1 != tn2 || i1 != i2 then
          throw "emitAlpha: proj head/index mismatch"
        let idS ← emitAlpha fuel' s1 s2
        emitRule alphaProjAxIdx [tn1, i1, s1, s2] [idS] target
      else if let (some (x1, A1, b1), some (x2, A2, b2)) := (asLam? t1, asLam? t2) then
        let st ← get
        let inDep (v : Nat) : Bool := 1 ≤ v && v ≤ st.exprDepFloor
        if x1 == x2 then
          let idA ← emitAlpha fuel' A1 A2
          let idB ← emitAlpha fuel' b1 b2
          emitAlphaRule .alphaLamCong [.var x1, A1, A2, b1, b2] [idA, idB] target
        else if !inDep x1 && !inDep x2 && !occursB x2 A1 && canDirectRename x1 x2 b1 then
          -- Direct rename `x1 → x2` in `b1` (0 freshening!)
          let (b1x2, idSub) ← emitSubstDirect x1 (.var x2) b1
          let tMid := op .lam [.var x2, A1, b1x2]
          let idRen ← emitAlphaRule .alphaLamRename [.var x1, .var x2, A1, b1, b1x2] [idSub] (alphaOp t1 tMid)
          if A1 == A2 && b1x2 == b2 then
            return idRen
          else
            let idA ← emitAlpha fuel' A1 A2
            let idB ← emitAlpha fuel' b1x2 b2
            let idCong ← emitAlphaRule .alphaLamCong [.var x2, A1, A2, b1x2, b2] [idA, idB] (alphaOp tMid t2)
            emitAlphaRule .alphaTrans [t1, tMid, t2] [idRen, idCong] target
        else if !inDep x1 && !inDep x2 && !occursB x1 A2 && canDirectRename x2 x1 b2 then
          -- Direct rename `x2 → x1` in `b2` purely (0 freshening, 0 dead nodes!)
          let b2x1 := if occursB x2 b2 then renameVarWith (fun v => if v == x2 then x1 else v) b2 else b2
          let (b2Chk, idSubB) ← emitSubstDirect x1 (.var x2) b2x1
          if b2Chk != b2 then throw "emitAlpha: reverse direct lam rename mismatch"
          let tMid := op .lam [.var x1, A2, b2x1]
          let idRen ← emitAlphaRule .alphaLamRename [.var x1, .var x2, A2, b2x1, b2] [idSubB] (alphaOp tMid t2)
          if A1 == A2 && b1 == b2x1 then
            return idRen
          else
            let idA ← emitAlpha fuel' A1 A2
            let idB ← emitAlpha fuel' b1 b2x1
            let idCong ← emitAlphaRule .alphaLamCong [.var x1, A1, A2, b1, b2x1] [idA, idB] (alphaOp t1 tMid)
            emitAlphaRule .alphaTrans [t1, tMid, t2] [idCong, idRen] target
        else
          let idA ← emitAlpha fuel' A1 A2
          let z := smallestFreeExprVar st [t1, t2]
          let freshBase := max (max st.depFloor st.minFresh) (max (maxVar t1) (max (maxVar t2) z)) + 1
          let (b1f, db1F?) ←
            if canDirectRename x1 z b1 then pure (b1, none)
            else
              let rSurg ← emitFreshenForSubstOpt false x1 (.var z) b1
              match rSurg with
              | some (bf, dF, _) =>
                  if canDirectRename x1 z bf then pure (bf, some dF)
                  else
                    let (bf2, dF2, _) ← emitFreshenFwd freshBase b1
                    pure (bf2, some dF2)
              | none =>
                  let (bf, dF, _) ← emitFreshenFwd freshBase b1
                  pure (bf, some dF)
          let (b2f, db2B?) ←
            if canDirectRename x2 z b2 then pure (b2, none)
            else
              let rSurg ← emitFreshenForSubstOpt true x2 (.var z) b2
              match rSurg with
              | some (bf, _, some dB) =>
                  if canDirectRename x2 z bf then pure (bf, some dB)
                  else
                    let (bf2, _, dB2, _) ← emitFreshenBi freshBase b2
                    pure (bf2, some dB2)
              | _ =>
                  let (bf, _, dB, _) ← emitFreshenBi freshBase b2
                  pure (bf, some dB)
          let (b1z, idSub1) ← emitSubstDirect x1 (.var z) b1f
          let b2z := if occursB x2 b2f then renameVarWith (fun v => if v == x2 then z else v) b2f else b2f
          let (b2fChk, idSub2B) ← emitSubstDirect z (.var x2) b2z
          if b2fChk != b2f then
            throw "emitAlpha: reverse lam rename mismatch"
          let idB ← emitAlpha fuel' b1z b2z
          let t1Z := op .lam [.var z, A1, b1z]
          let t2Z := op .lam [.var z, A2, b2z]
          let id1ToZ ← match db1F? with
            | none =>
                emitAlphaRule .alphaLamRename [.var x1, .var z, A1, b1f, b1z] [idSub1] (alphaOp t1 t1Z)
            | some db1F =>
                let t1Mid := op .lam [.var x1, A1, b1f]
                let idRefA1 ← emitAlphaRule .alphaRefl [A1] [] (alphaOp A1 A1)
                let s1 ← emitAlphaRule .alphaLamCong [.var x1, A1, A1, b1, b1f] [idRefA1, db1F] (alphaOp t1 t1Mid)
                let s2 ← emitAlphaRule .alphaLamRename [.var x1, .var z, A1, b1f, b1z] [idSub1] (alphaOp t1Mid t1Z)
                emitAlphaRule .alphaTrans [t1, t1Mid, t1Z] [s1, s2] (alphaOp t1 t1Z)
          let id1To2Z ←
            if A1 == A2 && b1z == b2z then pure id1ToZ
            else
              let s3 ← emitAlphaRule .alphaLamCong [.var z, A1, A2, b1z, b2z] [idA, idB] (alphaOp t1Z t2Z)
              emitAlphaRule .alphaTrans [t1, t1Z, t2Z] [id1ToZ, s3] (alphaOp t1 t2Z)
          match db2B? with
          | none =>
              let s4 ← emitAlphaRule .alphaLamRename [.var z, .var x2, A2, b2z, b2f] [idSub2B] (alphaOp t2Z t2)
              emitAlphaRule .alphaTrans [t1, t2Z, t2] [id1To2Z, s4] target
          | some db2B =>
              let t2Mid := op .lam [.var x2, A2, b2f]
              let idRefA2 ← emitAlphaRule .alphaRefl [A2] [] (alphaOp A2 A2)
              let s4 ← emitAlphaRule .alphaLamRename [.var z, .var x2, A2, b2z, b2f] [idSub2B] (alphaOp t2Z t2Mid)
              let s5 ← emitAlphaRule .alphaLamCong [.var x2, A2, A2, b2f, b2] [idRefA2, db2B] (alphaOp t2Mid t2)
              let c14 ← emitAlphaRule .alphaTrans [t1, t2Z, t2Mid] [id1To2Z, s4] (alphaOp t1 t2Mid)
              emitAlphaRule .alphaTrans [t1, t2Mid, t2] [c14, s5] target
      else if let (some (x1, A1, b1), some (x2, A2, b2)) := (asPi? t1, asPi? t2) then
        let st ← get
        let inDep (v : Nat) : Bool := 1 ≤ v && v ≤ st.exprDepFloor
        if x1 == x2 then
          let idA ← emitAlpha fuel' A1 A2
          let idB ← emitAlpha fuel' b1 b2
          emitAlphaRule .alphaPiCong [.var x1, A1, A2, b1, b2] [idA, idB] target
        else if !inDep x1 && !inDep x2 && !occursB x2 A1 && canDirectRename x1 x2 b1 then
          let (b1x2, idSub) ← emitSubstDirect x1 (.var x2) b1
          let tMid := op .pi [.var x2, A1, b1x2]
          let idRen ← emitAlphaRule .alphaPiRename [.var x1, .var x2, A1, b1, b1x2] [idSub] (alphaOp t1 tMid)
          if A1 == A2 && b1x2 == b2 then
            return idRen
          else
            let idA ← emitAlpha fuel' A1 A2
            let idB ← emitAlpha fuel' b1x2 b2
            let idCong ← emitAlphaRule .alphaPiCong [.var x2, A1, A2, b1x2, b2] [idA, idB] (alphaOp tMid t2)
            emitAlphaRule .alphaTrans [t1, tMid, t2] [idRen, idCong] target
        else if !inDep x1 && !inDep x2 && !occursB x1 A2 && canDirectRename x2 x1 b2 then
          let b2x1 := if occursB x2 b2 then renameVarWith (fun v => if v == x2 then x1 else v) b2 else b2
          let (b2Chk, idSubB) ← emitSubstDirect x1 (.var x2) b2x1
          if b2Chk != b2 then throw "emitAlpha: reverse direct pi rename mismatch"
          let tMid := op .pi [.var x1, A2, b2x1]
          let idRen ← emitAlphaRule .alphaPiRename [.var x1, .var x2, A2, b2x1, b2] [idSubB] (alphaOp tMid t2)
          if A1 == A2 && b1 == b2x1 then
            return idRen
          else
            let idA ← emitAlpha fuel' A1 A2
            let idB ← emitAlpha fuel' b1 b2x1
            let idCong ← emitAlphaRule .alphaPiCong [.var x1, A1, A2, b1, b2x1] [idA, idB] (alphaOp t1 tMid)
            emitAlphaRule .alphaTrans [t1, tMid, t2] [idCong, idRen] target
        else
          let idA ← emitAlpha fuel' A1 A2
          let z := smallestFreeExprVar st [t1, t2]
          let freshBase := max (max st.depFloor st.minFresh) (max (maxVar t1) (max (maxVar t2) z)) + 1
          let (b1f, db1F?) ←
            if canDirectRename x1 z b1 then pure (b1, none)
            else
              let rSurg ← emitFreshenForSubstOpt false x1 (.var z) b1
              match rSurg with
              | some (bf, dF, _) =>
                  if canDirectRename x1 z bf then pure (bf, some dF)
                  else
                    let (bf2, dF2, _) ← emitFreshenFwd freshBase b1
                    pure (bf2, some dF2)
              | none =>
                  let (bf, dF, _) ← emitFreshenFwd freshBase b1
                  pure (bf, some dF)
          let (b2f, db2B?) ←
            if canDirectRename x2 z b2 then pure (b2, none)
            else
              let rSurg ← emitFreshenForSubstOpt true x2 (.var z) b2
              match rSurg with
              | some (bf, _, some dB) =>
                  if canDirectRename x2 z bf then pure (bf, some dB)
                  else
                    let (bf2, _, dB2, _) ← emitFreshenBi freshBase b2
                    pure (bf2, some dB2)
              | _ =>
                  let (bf, _, dB, _) ← emitFreshenBi freshBase b2
                  pure (bf, some dB)
          let (b1z, idSub1) ← emitSubstDirect x1 (.var z) b1f
          let b2z := if occursB x2 b2f then renameVarWith (fun v => if v == x2 then z else v) b2f else b2f
          let (b2fChk, idSub2B) ← emitSubstDirect z (.var x2) b2z
          if b2fChk != b2f then
            throw "emitAlpha: reverse pi rename mismatch"
          let idB ← emitAlpha fuel' b1z b2z
          let t1Z := op .pi [.var z, A1, b1z]
          let t2Z := op .pi [.var z, A2, b2z]
          let id1ToZ ← match db1F? with
            | none =>
                emitAlphaRule .alphaPiRename [.var x1, .var z, A1, b1f, b1z] [idSub1] (alphaOp t1 t1Z)
            | some db1F =>
                let t1Mid := op .pi [.var x1, A1, b1f]
                let idRefA1 ← emitAlphaRule .alphaRefl [A1] [] (alphaOp A1 A1)
                let s1 ← emitAlphaRule .alphaPiCong [.var x1, A1, A1, b1, b1f] [idRefA1, db1F] (alphaOp t1 t1Mid)
                let s2 ← emitAlphaRule .alphaPiRename [.var x1, .var z, A1, b1f, b1z] [idSub1] (alphaOp t1Mid t1Z)
                emitAlphaRule .alphaTrans [t1, t1Mid, t1Z] [s1, s2] (alphaOp t1 t1Z)
          let id1To2Z ←
            if A1 == A2 && b1z == b2z then pure id1ToZ
            else
              let s3 ← emitAlphaRule .alphaPiCong [.var z, A1, A2, b1z, b2z] [idA, idB] (alphaOp t1Z t2Z)
              emitAlphaRule .alphaTrans [t1, t1Z, t2Z] [id1ToZ, s3] (alphaOp t1 t2Z)
          match db2B? with
          | none =>
              let s4 ← emitAlphaRule .alphaPiRename [.var z, .var x2, A2, b2z, b2f] [idSub2B] (alphaOp t2Z t2)
              emitAlphaRule .alphaTrans [t1, t2Z, t2] [id1To2Z, s4] target
          | some db2B =>
              let t2Mid := op .pi [.var x2, A2, b2f]
              let idRefA2 ← emitAlphaRule .alphaRefl [A2] [] (alphaOp A2 A2)
              let s4 ← emitAlphaRule .alphaPiRename [.var z, .var x2, A2, b2z, b2f] [idSub2B] (alphaOp t2Z t2Mid)
              let s5 ← emitAlphaRule .alphaPiCong [.var x2, A2, A2, b2f, b2] [idRefA2, db2B] (alphaOp t2Mid t2)
              let c14 ← emitAlphaRule .alphaTrans [t1, t2Z, t2Mid] [id1To2Z, s4] (alphaOp t1 t2Mid)
              emitAlphaRule .alphaTrans [t1, t2Mid, t2] [c14, s5] target
      else
        throw "emitAlpha: preterms are not alpha-equivalent"

def emitAlignEqDirect (tScope a b A a1 b1 B : Preterm) (idEq : Nat) : EmitM Nat := do
  if a == a1 && b == b1 && A == B then return idEq
  let st ← get
  let f := max (termSize a + termSize b + termSize A) 64 + 64
  -- Split type alignment from term alignment when both change so a single `eqAlpha` node never
  -- keeps old+new dummies for both the term and type simultaneously live under the 55-var cap.
  let (curA, id1) ←
    if A != B && (a != a1 || b != b1) then
      let idRefA ← emitAlphaRule .alphaRefl [a] [] (alphaOp a a)
      let idRefB ← if a == b then pure idRefA else emitAlphaRule .alphaRefl [b] [] (alphaOp b b)
      let idT ← emitAlpha f A B
      let idStep ← emitAlphaRule .eqAlpha [world, num st.U, tScope, a, b, a, b, A, B]
        [idEq, idRefA, idRefB, idT]
        (op .eq [world, num st.U, tScope, a, b, B])
      pure (B, idStep)
    else
      pure (A, idEq)
  if a == a1 && b == b1 && curA == B then return id1
  if a != a1 && b != b1 && a != b then
    -- Align LHS and RHS in two steps when they are distinct, keeping live dummies minimal.
    let idRefB ← emitAlphaRule .alphaRefl [b] [] (alphaOp b b)
    let idRefT ← emitAlphaRule .alphaRefl [curA] [] (alphaOp curA curA)
    let idL ← emitAlpha f a a1
    let idStep1 ← emitAlphaRule .eqAlpha [world, num st.U, tScope, a, b, a1, b, curA, curA]
      [id1, idL, idRefB, idRefT]
      (op .eq [world, num st.U, tScope, a1, b, curA])
    let idRefA1 ← emitAlphaRule .alphaRefl [a1] [] (alphaOp a1 a1)
    let idR ← emitAlpha f b b1
    let idT ← emitAlpha f curA B
    emitAlphaRule .eqAlpha [world, num st.U, tScope, a1, b, a1, b1, curA, B]
      [idStep1, idRefA1, idR, idT]
      (op .eq [world, num st.U, tScope, a1, b1, B])
  else
    let idA ← emitAlpha f a a1
    let idB ← if a == b && a1 == b1 then pure idA else emitAlpha f b b1
    let idT ← emitAlpha f curA B
    emitAlphaRule .eqAlpha [world, num st.U, tScope, a, b, a1, b1, curA, B]
      [id1, idA, idB, idT]
      (op .eq [world, num st.U, tScope, a1, b1, B])

/-- Align `(a, b, A)` to `(a1, b1, B)` under `tScope`. When both sides carry many distinct dummy
variables, bridge through compacted low-slot middle terms (`compactBindersWithState`) in two
`eqAlpha` steps so the two dummy sets never collide inside a single `alphaTrans`/`eqAlpha` node. -/
def emitAlignEq (tScope a b A a1 b1 B : Preterm) (idEq : Nat) : EmitM Nat := do
  if a == a1 && b == b1 && A == B then return idEq
  let st ← get
  if countDummyVars st.dummyFloor [a, b, A, a1, b1, B] > 18 then
    let aM := if a == a1 then a else compactBindersWithState st a
    let bM := if b == b1 then b else if b == a then aM else compactBindersWithState st b
    let AM := if A == B then A else compactBindersWithState st A
    if (aM != a || bM != b || AM != A) && (aM != a1 || bM != b1 || AM != B) then
      let idMid ← emitAlignEqDirect tScope a b A aM bM AM idEq
      return ← emitAlignEqDirect tScope aM bM AM a1 b1 B idMid
  emitAlignEqDirect tScope a b A a1 b1 B idEq

/-- Exact predicate checking whether `emitSubstDirect x val body` can run without any binder
freshening: when `x` does not occur in a subtree, `substFresh` closes it in 1 step regardless
of any inner binders inside that subtree. -/
def canSubstDirect (depFloor x : Nat) (val : Preterm) : Preterm → Bool
  | .var _ | .term _ => true
  | t@(.app (.app (.app (.term tid) (.var y)) dom) body) =>
      if !occursB x t then true
      else if tid == Symbol.lam.ctorIdx || tid == Symbol.pi.ctorIdx then
        !(1 ≤ y && y ≤ depFloor) && y != x && !occursB y val && !occursB y dom &&
        canSubstDirect depFloor x val dom && canSubstDirect depFloor x val body
      else
        canSubstDirect depFloor x val dom && canSubstDirect depFloor x val body
  | t@(.app f a) =>
      if !occursB x t then true
      else canSubstDirect depFloor x val f && canSubstDirect depFloor x val a

/-- Minimal-freshening `pi` preparation tailored to `appEq {x} (G: scope) (f g: expr x) (a b A: expr) (B: expr x) (R: expr)`:
- `x` only needs to avoid `depFloor`, `tScope`, `ta`, `tb`, `tA0` (never `tf`/`tg`).
- Inner binders of `tB0` are touched ONLY when `canSubstDirect` actually fails, via surgical
  `emitFreshenForSubst` (picking small reusable binders instead of monotonically climbing `maxVar + 1`).
Returns `none` when `tPi` is unchanged. -/
def preparePiForApp (tScope ta tb tPi : Preterm) :
    EmitM (Nat × Preterm × Preterm × Option Nat) := do
  let some (x0, tA0, tB0) := asPi? tPi | throw "preparePiForApp: expected pi preterm"
  let st ← get
  let badOuter (v : Nat) : Bool :=
    (1 ≤ v && v ≤ st.depFloor) || occursB v tScope || occursB v ta || occursB v tb || occursB v tA0
  if !badOuter x0 && canSubstDirect st.exprDepFloor x0 ta tB0 then
    return (x0, tA0, tB0, none)
  let avoidOuter := [tScope, ta, tb, tA0, tB0]
  let x' := smallestFreeVarAvoid (max st.depFloor st.minFresh + 1) avoidOuter
  if !badOuter x0 then
    -- Outer binder `x0` is already DV-safe: surgically freshen ONLY colliding inner binders of `tB0`!
    match ← emitFreshenForSubst x0 ta tB0 with
    | none => return (x0, tA0, tB0, none)
    | some (tB1, idBF) =>
        let tPi' := op .pi [.var x0, tA0, tB1]
        let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
        let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1] [idRefA, idBF]
          (alphaOp tPi tPi')
        return (x0, tA0, tB1, some idCong)
  if canDirectRename x0 x' tB0 then
    let tB0' := if occursB x0 tB0 then renameVarWith (fun v => if v == x0 then x' else v) tB0 else tB0
    if canSubstDirect st.exprDepFloor x' ta tB0' then
      let (tB', idSub) ← emitSubstDirect x0 (.var x') tB0
      let tPi' := op .pi [.var x', tA0, tB']
      let idF ← emitAlphaRule .alphaPiRename [.var x0, .var x', tA0, tB0, tB'] [idSub]
        (alphaOp tPi tPi')
      return (x', tA0, tB', some idF)
  -- Surgical freshening of `tB0` for `x0 := ta`, followed by direct low-slot outer rename `x0 → x1`
  let (tB1, idBF?) ← match ← emitFreshenForSubst x0 ta tB0 with
    | none => pure (tB0, none)
    | some (b1, idB) => pure (b1, some idB)
  let x1 := smallestFreeVarAvoid (max st.depFloor st.minFresh + 1) [tScope, ta, tb, tA0, tB1]
  if canDirectRename x0 x1 tB1 then
    let (tB', idSub) ← emitSubstDirect x0 (.var x1) tB1
    let tPi' := op .pi [.var x1, tA0, tB']
    match idBF? with
    | none =>
        let idF ← emitAlphaRule .alphaPiRename [.var x0, .var x1, tA0, tB1, tB'] [idSub]
          (alphaOp tPi tPi')
        return (x1, tA0, tB', some idF)
    | some idBF =>
        let tMid := op .pi [.var x0, tA0, tB1]
        let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
        let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1] [idRefA, idBF]
          (alphaOp tPi tMid)
        let idRen ← emitAlphaRule .alphaPiRename [.var x0, .var x1, tA0, tB1, tB'] [idSub]
          (alphaOp tMid tPi')
        let idF ← emitAlphaRule .alphaTrans [tPi, tMid, tPi'] [idCong, idRen] (alphaOp tPi tPi')
        return (x1, tA0, tB', some idF)
  -- Rare fallback if an inner binder in `tB1` occurs in its own domain
  let floor := max (max st.depFloor st.minFresh) (max (maxVarList avoidOuter) (maxVar tPi)) + 1
  match ← emitFreshenOpt false (floor + 1) tB0 with
  | none =>
      let (tB', idSub) ← emitSubstDirect x0 (.var floor) tB0
      let tPi' := op .pi [.var floor, tA0, tB']
      let idF ← emitAlphaRule .alphaPiRename [.var x0, .var floor, tA0, tB0, tB'] [idSub]
        (alphaOp tPi tPi')
      return (floor, tA0, tB', some idF)
  | some (tB1', idBF', _, _) =>
      let (tB', idSub) ← emitSubstDirect x0 (.var floor) tB1'
      let tMid := op .pi [.var x0, tA0, tB1']
      let tPi' := op .pi [.var floor, tA0, tB']
      let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
      let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1'] [idRefA, idBF']
        (alphaOp tPi tMid)
      let idRen ← emitAlphaRule .alphaPiRename [.var x0, .var floor, tA0, tB1', tB'] [idSub]
        (alphaOp tMid tPi')
      let idF ← emitAlphaRule .alphaTrans [tPi, tMid, tPi'] [idCong, idRen] (alphaOp tPi tPi')
      return (floor, tA0, tB', some idF)

/-- Minimal-freshening `pi` preparation for `walkParams`/`walkFields`/`projEq`/`eta`:
- When `subVal? = some val`, surgically freshens ONLY binders in `tB0` that collide with `x := val`
  via `emitFreshenForSubst` (never touching unrelated subtrees).
- When `subVal? = none`, performs ZERO inner freshening of `tB0`, only renaming the outer binder if
  it violates `avoid`, `depFloor`, or `occursB x0 tA0`. -/
def preparePiForProjStep (avoid : List Preterm) (subVal? : Option Preterm)
    (tPi : Preterm) :
    EmitM (Nat × Preterm × Preterm × Option Nat) := do
  let some (x0, tA0, tB0) := asPi? tPi | throw "preparePiForProjStep: expected pi preterm"
  let st ← get
  let badAvoid (v : Nat) : Bool := (1 ≤ v && v ≤ st.depFloor) || avoid.any (occursB v)
  let okSubst (x : Nat) (body : Preterm) : Bool :=
    match subVal? with
    | none => true
    | some val => canSubstDirect st.exprDepFloor x val body
  if !badAvoid x0 && !occursB x0 tA0 && okSubst x0 tB0 then
    return (x0, tA0, tB0, none)
  if !badAvoid x0 && !occursB x0 tA0 then
    match subVal? with
    | some val =>
        match ← emitFreshenForSubst x0 val tB0 with
        | none => return (x0, tA0, tB0, none)
        | some (tB1, idBF) =>
            let tPi' := op .pi [.var x0, tA0, tB1]
            let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
            let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1] [idRefA, idBF]
              (alphaOp tPi tPi')
            return (x0, tA0, tB1, some idCong)
    | none => return (x0, tA0, tB0, none)
  let (tB1, idBF?) ← match subVal? with
    | none => pure (tB0, none)
    | some val =>
        match ← emitFreshenForSubst x0 val tB0 with
        | none => pure (tB0, none)
        | some (b1, idB) => pure (b1, some idB)
  let x1 := smallestFreeVarAvoid (max st.depFloor st.minFresh + 1) (tA0 :: tB1 :: avoid)
  if canDirectRename x0 x1 tB1 then
    let (tB', idSub) ← emitSubstDirect x0 (.var x1) tB1
    let tPi' := op .pi [.var x1, tA0, tB']
    match idBF? with
    | none =>
        let idF ← emitAlphaRule .alphaPiRename [.var x0, .var x1, tA0, tB1, tB'] [idSub]
          (alphaOp tPi tPi')
        return (x1, tA0, tB', some idF)
    | some idBF =>
        let tMid := op .pi [.var x0, tA0, tB1]
        let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
        let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1] [idRefA, idBF]
          (alphaOp tPi tMid)
        let idRen ← emitAlphaRule .alphaPiRename [.var x0, .var x1, tA0, tB1, tB'] [idSub]
          (alphaOp tMid tPi')
        let idF ← emitAlphaRule .alphaTrans [tPi, tMid, tPi'] [idCong, idRen] (alphaOp tPi tPi')
        return (x1, tA0, tB', some idF)
  -- Rare fallback if an inner binder of `tB1` occurs in its own domain
  let floor := max (max st.depFloor st.minFresh) (max (maxVarList avoid) (maxVar tPi)) + 1
  match ← emitFreshenOpt false (floor + 1) tB0 with
  | none =>
      let (tB', idSub) ← emitSubstDirect x0 (.var floor) tB0
      let tPi' := op .pi [.var floor, tA0, tB']
      let idF ← emitAlphaRule .alphaPiRename [.var x0, .var floor, tA0, tB0, tB'] [idSub]
        (alphaOp tPi tPi')
      return (floor, tA0, tB', some idF)
  | some (tB1', idBF', _, _) =>
      let (tB', idSub) ← emitSubstDirect x0 (.var floor) tB1'
      let tMid := op .pi [.var x0, tA0, tB1']
      let tPi' := op .pi [.var floor, tA0, tB']
      let idRefA ← emitAlphaRule .alphaRefl [tA0] [] (alphaOp tA0 tA0)
      let idCong ← emitAlphaRule .alphaPiCong [.var x0, tA0, tA0, tB0, tB1'] [idRefA, idBF']
        (alphaOp tPi tMid)
      let idRen ← emitAlphaRule .alphaPiRename [.var x0, .var floor, tA0, tB1', tB'] [idSub]
        (alphaOp tMid tPi')
      let idF ← emitAlphaRule .alphaTrans [tPi, tMid, tPi'] [idCong, idRen] (alphaOp tPi tPi')
      return (floor, tA0, tB', some idF)

/-! ## Scopes -/

/-- The variables a derivation is written under, innermost first: each with its type and the scope
outside it. The entries of the state's base scope follow them. Under a weakening a derivation does
not see every entry: `hidden` marks, by level (0 is the outermost entry), those it does not. -/
structure Scope where
  entries : List (Nat × Preterm × Preterm) := []
  hidden : Nat := 0

namespace Scope

def push (s : Scope) (x : Nat) (tA tScope : Preterm) : Scope :=
  { s with entries := (x, tA, tScope) :: s.entries }

/-- The position, counted from the innermost entry, of the `i`-th entry that is seen. `base` is the
length of the base scope. -/
def position (base : Nat) (s : Scope) (i : Nat) : Nat :=
  if s.hidden == 0 then i else go (base + s.entries.length) 0 i
where
  go : Nat → Nat → Nat → Nat
    | 0, p, i => p + i
    | level + 1, p, i =>
      if s.hidden.testBit level then go level (p + 1) i
      else match i with
        | 0 => p
        | i + 1 => go level (p + 1) i

/-- The scope without the `k` innermost entries that are seen. -/
def hide (base : Nat) (s : Scope) (k : Nat) : Scope :=
  let top := base + s.entries.length - 1
  { s with
    hidden := (List.range k).foldl (fun h i => h ||| 1 <<< (top - s.position base i)) s.hidden }

end Scope

/-! ## Scope lookup, spine helpers (`appList`, `nthExpr`, `appProjs`) -/

/-- Pure lookup of a de Bruijn variable's `(varIdx, lookupTy, canonTy, alphaHyp?)` in
`scope` followed by `baseScope` without emitting any DAG nodes. -/
def peekScopeEntry (baseScope : Array BaseScopeEntry) :
    List (Nat × Preterm × Preterm) → Nat → Option (Nat × Preterm × Preterm × Option Preterm)
  | [], i =>
      (baseScope[i]?).map fun e => (e.varIdx, e.lookupTy, e.canonTy, e.alphaHyp?)
  | (x, tA, _) :: _, 0 => some (x, tA, tA, none)
  | _ :: rest, i + 1 => peekScopeEntry baseScope rest i

def emitLookup : List (Nat × Preterm × Preterm) → Nat →
    EmitM (Nat × Preterm × Preterm × Option Preterm × Nat)
  | [], i => do
      let st ← get
      let some entry := st.baseScope[i]?
        | throw "emitLookup: bvar index out of scope"
      let id ← emitHyp (op .lookup [st.baseScopeTerm, .var entry.varIdx, entry.lookupTy])
      return (entry.varIdx, entry.lookupTy, entry.canonTy, entry.alphaHyp?, id)
  | (x, tA, tScopeTail) :: _, 0 => do
      let tScope := op .push [tScopeTail, .var x, tA]
      let id ← emitCoreRule .here [.var x, tScopeTail, tA] []
        (op .lookup [tScope, .var x, tA])
      return (x, tA, tA, none, id)
  | (y, tB, tScopeTail) :: rest, i + 1 => do
      let (x, tLkA, tCanonA, hAlpha?, idTail) ← emitLookup rest i
      let tScope := op .push [tScopeTail, .var y, tB]
      let id ← emitCoreRule .there [.var x, .var y, tScopeTail, tLkA, tB] [idTail]
        (op .lookup [tScope, .var x, tLkA])
      return (x, tLkA, tCanonA, hAlpha?, id)

def emitAppList (h : Preterm) : List Preterm → EmitM (Preterm × Preterm × Nat)
  | [] => do
      let id ← emitRule appNilAxIdx [h] [] (projOp appListTermIdx [num 0, h, mkEnil, h])
      return (h, mkEnil, id)
  | a :: rest => do
      let h1 := op .app [h, a]
      let (r, tAs, idTail) ← emitAppList h1 rest
      let k := rest.length
      let tAll := mkEcons a tAs
      let id ← emitRule appConsAxIdx [num k, h, a, r, tAs] [idTail]
        (projOp appListTermIdx [num (k + 1), h, tAll, r])
      return (r, tAll, id)

def emitNthExpr : Nat → List Preterm → EmitM (Preterm × Nat)
  | 0, a :: rest => do
      let tRest := encExprs rest
      let id ← emitRule nthHereAxIdx [a, tRest] []
        (projOp nthExprTermIdx [num 0, mkEcons a tRest, a])
      return (a, id)
  | k + 1, a :: rest => do
      let (v, idTail) ← emitNthExpr k rest
      let tRest := encExprs rest
      let id ← emitRule nthNextAxIdx [num k, a, v, tRest] [idTail]
        (projOp nthExprTermIdx [num (k + 1), mkEcons a tRest, v])
      return (v, id)
  | _, [] => throw "emitNthExpr: index out of range"

def emitAppProjs (tn : Lean.Name) (e : Preterm) (j nF : Nat) (h : Preterm) :
    EmitM (Preterm × Nat) := do
  if _ : j < nF then
    let h1 := op .app [h, mkProj (encodeName tn) (num j) e]
    let (r, idTail) ← emitAppProjs tn e (j + 1) nF h1
    let id ← emitRule appProjsStepAxIdx
      [encodeName tn, e, num j, num nF, h, r] [idTail]
      (projOp appProjsTermIdx [encodeName tn, e, num j, num nF, h, r])
    return (r, id)
  else if j == nF then
    let id ← emitRule appProjsNilAxIdx [encodeName tn, e, num j, h] []
      (projOp appProjsTermIdx [encodeName tn, e, num j, num j, h, h])
    return (h, id)
  else
    throw "emitAppProjs: j > nF"
termination_by nF - j

/-- Emit `eq E U tScope (constant Nat.zero nil) (constant Nat.zero nil) (constant Nat nil)`. -/
def emitNatZeroRefl (tScope : Preterm) : EmitM Nat := do
  let st ← get
  let tNat := op .constant [encodeName Spec.natName, levels []]
  let tZero := op .constant [encodeName Spec.natZeroName, levels []]
  let concl := op .eq [world, num st.U, tScope, tZero, tZero, tNat]
  if let some id ← lookupCache? concl then return id
  let idHas ← emitHyp (op .has [world, encodeName Spec.natZeroName, num 0, tNat])
  let idSame ← emitSameLevels st.U [] []
  let (tInst, idInst) ← emitInstExpr [] tNat
  emitCoreRule .constEq
    [world, num st.U, tScope, encodeName Spec.natZeroName, num 0, tNat, tInst, levels [], levels []]
    [idHas, idSame, idInst] concl

/-- Emit `eq E U tScope (constant Nat.succ nil) (constant Nat.succ nil) (pi x Nat Nat)` for
a caller-chosen binder variable `xVar` (alpha-renaming from `1` if needed). -/
def emitNatSuccRefl (tScope : Preterm) (xVar : Nat) : EmitM Nat := do
  let st ← get
  let tNat := op .constant [encodeName Spec.natName, levels []]
  let tSucc := op .constant [encodeName Spec.natSuccName, levels []]
  let tSuccTy := op .pi [.var xVar, tNat, tNat]
  let concl := op .eq [world, num st.U, tScope, tSucc, tSucc, tSuccTy]
  if let some id ← lookupCache? concl then return id
  let tSuccTyRaw := op .pi [.var 1, tNat, tNat]
  let idHas ← emitHyp (op .has [world, encodeName Spec.natSuccName, num 0, tSuccTyRaw])
  let idSame ← emitSameLevels st.U [] []
  let (tInst, idInst) ← emitInstExpr [] tSuccTyRaw
  let id0 ← emitCoreRule .constEq
    [world, num st.U, tScope, encodeName Spec.natSuccName, num 0, tSuccTyRaw, tInst, levels [], levels []]
    [idHas, idSame, idInst]
    (op .eq [world, num st.U, tScope, tSucc, tSucc, tInst])
  emitAlignEq tScope tSucc tSucc tInst tSucc tSucc tSuccTy id0

/-- Emit `eq E U tScope (natLit n) (natLit n) (constant Nat nil)`. -/
def emitNatLitRefl (tScope : Preterm) (n : Nat) : EmitM Nat := do
  let st ← get
  let tNat := op .constant [encodeName Spec.natName, levels []]
  let tLit := projOp natLitTermIdx [encodeBnum n]
  let concl := op .eq [world, num st.U, tScope, tLit, tLit, tNat]
  if let some id ← lookupCache? concl then return id
  let idInd ← emitHyp natLitNatInductApart
  let idZero ← emitNatZeroRefl tScope
  let x := smallestFreeVarAvoid (max st.depFloor (max st.worldBound st.minFresh) + 1) [tScope]
  let idSucc ← emitNatSuccRefl tScope x
  emitRule natLitReflAxIdx
    [.var x, world, num st.U, tScope,
     encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
     encodeBnum n]
    [idInd, idZero, idSucc] concl

/-- Cite an already-emitted `0x0E` local `isNat*` certificate theorem (or use it directly
when already present as a hypothesis of a dependent `0x0E` certificate theorem). -/
partial def emitNatCertCite (key : NatOpCertKey) : EmitM Nat := do
  let concl := key.claimTerm
  if let some id ← lookupCache? concl then return id
  let st ← get
  if st.hypMap.contains concl then
    return ← emitHyp concl
  let some ec := st.natCertTable[key]?
    | throw s!"missing emitted local isNat* certificate for '{key.opName}'"
  let mut childIds : Array Nat := Array.mkEmpty (ec.depKeys.length + ec.worldFacts.length)
  for dk in ec.depKeys do
    let did ← emitNatCertCite dk
    childIds := childIds.push did
  for wf in ec.worldFacts do
    let wid ← emitHyp wf
    childIds := childIds.push wid
  let args : List Preterm := world :: (List.range ec.worldBound).map fun i => .var (i + 1)
  emitRule ec.ruleIdx args childIds.toList concl

/-- Emit `validCP (encodeBnum c)` for a Unicode scalar value `c` (`c < 0xD800` or
`0xDFFF < c < 0x110000`) using `natlit.mm0`'s `bAdd`. -/
def emitValidCP (c : Nat) : EmitM Nat := do
  let tC := encodeBnum c
  let concl := projOp validCPTermIdx [tC]
  if let some id ← lookupCache? concl then return id
  if c < 55296 then
    let d := 55296 - c
    let idAdd ← emitBAdd c d
    emitRule validCPLoAxIdx [tC, encodePos d] [idAdd] concl
  else if 57343 < c && c < 1114112 then
    let d1 := c - 57343
    let d2 := 1114112 - c
    let idAdd1 ← emitBAdd 57343 d1
    let idAdd2 ← emitBAdd c d2
    emitRule validCPHiAxIdx [tC, encodePos d1, encodePos d2] [idAdd1, idAdd2] concl
  else
    throw s!"emitValidCP: invalid Unicode scalar value {c}"

/-- Emit `(encodeCPList cs, validCPs (encodeCPList cs))` in a single cached linear pass. -/
def emitValidCPs : List Char → EmitM (Preterm × Nat)
  | [] => do
      let tCs := .term cpNilTermIdx
      let concl := projOp validCPsTermIdx [tCs]
      if let some id ← lookupCache? concl then return (tCs, id)
      let id ← emitRule validCPsNilAxIdx [] [] concl
      return (tCs, id)
  | c :: rest => do
      let (tRestCs, idRest) ← emitValidCPs rest
      let tC := encodeBnum c.toNat
      let tCs := projOp cpConsTermIdx [tC, tRestCs]
      let concl := projOp validCPsTermIdx [tCs]
      if let some id ← lookupCache? concl then return (tCs, id)
      let idV ← emitValidCP c.toNat
      let id ← emitRule validCPsConsAxIdx [tC, tRestCs] [idV, idRest] concl
      return (tCs, id)

/-- Emit `(encodeCPList cs, charListPreterm, charListOf ... cs charListPreterm)` in a single
cached linear pass. -/
def emitCharListOf (cs : List Char) : EmitM (Preterm × Preterm × Nat) := do
  let tCharN := encodeName Spec.charName
  let tCharOfNatN := encodeName Spec.charOfNatName
  let tNilN := encodeName Spec.listNilName
  let tConsN := encodeName Spec.listConsName
  let tCharC := op .constant [tCharN, levels []]
  let tCharOfNatC := op .constant [tCharOfNatN, levels []]
  let tNilC := op .constant [tNilN, levels [.zero]]
  let tConsC := op .constant [tConsN, levels [.zero]]
  let rec go : List Char → EmitM (Preterm × Preterm × Nat)
    | [] => do
        let tCs := .term cpNilTermIdx
        let tCl := op .app [tNilC, tCharC]
        let concl := projOp charListOfTermIdx [tCharN, tCharOfNatN, tNilN, tConsN, tCs, tCl]
        if let some id ← lookupCache? concl then return (tCs, tCl, id)
        let id ← emitRule charListNilAxIdx [tCharN, tCharOfNatN, tNilN, tConsN] [] concl
        return (tCs, tCl, id)
    | c :: rest => do
        let (tRestCs, tRestCl, idRest) ← go rest
        let tC := encodeBnum c.toNat
        let tCs := projOp cpConsTermIdx [tC, tRestCs]
        let tCl := op .app [op .app [op .app [tConsC, tCharC],
          op .app [tCharOfNatC, projOp natLitTermIdx [tC]]], tRestCl]
        let concl := projOp charListOfTermIdx [tCharN, tCharOfNatN, tNilN, tConsN, tCs, tCl]
        if let some id ← lookupCache? concl then return (tCs, tCl, id)
        let idV ← emitValidCP c.toNat
        let id ← emitRule charListConsAxIdx
          [tCharN, tCharOfNatN, tNilN, tConsN, tC, tRestCs, tRestCl]
          [idV, idRest] concl
        return (tCs, tCl, id)
  go cs

/-- Emit the anchored 7-name tuple `isStrNames String String.ofList Char Char.ofNat List List.nil List.cons`. -/
def emitStrNamesFixed : EmitM Nat := do
  let concl := projOp isStrNamesTermIdx
    [encodeName Spec.stringName, encodeName Spec.stringOfListName,
     encodeName Spec.charName, encodeName Spec.charOfNatName,
     encodeName Spec.listName, encodeName Spec.listNilName,
     encodeName Spec.listConsName]
  if let some id ← lookupCache? concl then return id
  emitRule strNamesFixedAxIdx [] [] concl

/-- Cite the already-emitted `0x0E` local `isStrLit` certificate theorem. -/
def emitStrCertCite : EmitM Nat := do
  let concl := strLitCertClaimTerm
  if let some id ← lookupCache? concl then return id
  let st ← get
  let some ec := st.emittedStrCert?
    | throw "missing emitted local isStrLit certificate"
  let mut childIds : Array Nat := Array.mkEmpty ec.worldFacts.length
  for wf in ec.worldFacts do
    let wid ← emitHyp wf
    childIds := childIds.push wid
  let args : List Preterm := world :: (List.range ec.worldBound).map fun i => .var (i + 1)
  emitRule ec.ruleIdx args childIds.toList concl

/-- Attempt to cite the already-emitted local MM0 theorem (`0x0E`) `lem` in one node, its variables
being the entries `kept` of `scope`. Performs every DV, world-hypothesis, and type-compatibility
check purely BEFORE emitting any DAG nodes, returning `none` to fall back cleanly on any mismatch. -/
def emitLemmaCall (scope : Scope) (tScope : Preterm) (kept : Array Nat) (lem : EmittedLemma) :
    EmitM (Option (Preterm × Preterm × Preterm × Nat)) := do
  let st ← get
  let kept := kept.map (scope.position st.baseScope.size)
  if lem.U != st.U || kept.size != lem.k then
    return none
  if !lem.worldFacts.all (fun wf => st.hypMap.contains wf || st.wconjPaths.contains wf) then
    return none
  -- Purely inspect all `k` kept context entries and verify distinctness + `s_r > lem.worldBound`
  let k := lem.k
  let mut peeked : Array (Nat × Preterm × Preterm × Option Preterm) := Array.mkEmpty k
  let mut seenVars : Array Nat := Array.mkEmpty k
  for r in [:k] do
    let idx := kept[r]!
    let some entry := peekScopeEntry st.baseScope scope.entries idx | return none
    let sVar := entry.1
    if sVar ≤ lem.worldBound || seenVars.contains sVar then
      return none
    seenVars := seenVars.push sVar
    peeked := peeked.push entry
  let yMinStart :=
    if st.depFloor == 0 then lem.worldBound + 1
    else max (max st.depFloor st.minFresh) (max st.worldBound lem.worldBound) + 1
  let ySlots := smallestFreeSlotsForY yMinStart lem.m tScope
  -- Assemble `args` in exact `LocalLemmaSpec` order:
  -- 0: world; 1..H_L: v_1..v_{H_L}; H_L+1..H_L+k: s_{k-1}..s_0; gIdx: tScope;
  -- binderful A_r (for r = 0..k-1 with hasBinders[r]); y_0..y_{m-1}: ySlots[0..m-1].
  let mut args : Array Preterm := Array.mkEmpty (lem.yStart + lem.m)
  args := args.push world
  for j in [:lem.worldBound] do
    args := args.push (.var (j + 1))
  for j in [:k] do
    let r := k - 1 - j
    let some p := peeked[r]? | return none
    args := args.push (.var p.1)
  args := args.push tScope
  for r in [:k] do
    if lem.hasBinders.getD r false then
      let some p := peeked[r]? | return none
      args := args.push p.2.1
  for j in [:lem.m] do
    args := args.push (.var (ySlots.getD j (yMinStart + j)))
  -- Verify every lookup type compatibility purely before emitting any DAG nodes
  let mut canonInsts : Array Preterm := Array.mkEmpty k
  for r in [:k] do
    let tCanonInst := substPretermArgs args (lem.canonArgTys.getD r (.term 0))
    canonInsts := canonInsts.push tCanonInst
    let some (_, tLk, tCanon, _) := peeked[r]? | return none
    if lem.hasBinders.getD r false then
      if !alphaEquivPreterm [] [] tCanon tCanonInst then
        return none
    else
      if tLk != tCanonInst then
        return none
  -- All preconditions passed: emit world-fact hyps, lookups, alpha alignments, and ONE rule app!
  let mut children : Array Nat := Array.mkEmpty (lem.worldFacts.length + 2 * k)
  for wf in lem.worldFacts do
    let wid ← emitHyp wf
    children := children.push wid
  for r in [:k] do
    let (_, tLk, tCanon, hAlpha?, idLk) ← emitLookup scope.entries (kept[r]!)
    children := children.push idLk
    if lem.hasBinders.getD r false then
      let some tCanonInst := canonInsts[r]? | return none
      let idAlpha ← match hAlpha? with
        | some hAlpha' =>
            let idH ← emitHyp hAlpha'
            let f := max (termSize tCanon + termSize tCanonInst) 64 + 64
            let idRest ← emitAlpha f tCanon tCanonInst
            emitAlphaRule .alphaTrans [tLk, tCanon, tCanonInst] [idH, idRest] (alphaOp tLk tCanonInst)
        | none =>
            let f := max (termSize tLk + termSize tCanonInst) 64 + 64
            emitAlpha f tLk tCanonInst
      children := children.push idAlpha
  let tLInst := substPretermArgs args lem.tL
  let tRInst := substPretermArgs args lem.tR
  let tTInst := substPretermArgs args lem.tT
  let concl := op .eq [world, num lem.U, tScope, tLInst, tRInst, tTInst]
  let id ← emitRule lem.ruleIdx args.toList children.toList concl
  modify fun s =>
    let cur := s.citeCounts.getD lem.ruleIdx 0
    { s with citeCounts := s.citeCounts.insert lem.ruleIdx (cur + 1) }
  return some (tLInst, tRInst, tTInst, id)

/-- Cite the local theorem of the canonical fact that `d` proves in `Γ`, if there is one. -/
def tryEmitLemmaCall (scope : Scope) (tScope : Preterm) (Γ : List Spec.Expr) (d : ProjDeriv) :
    EmitM (Option (Preterm × Preterm × Preterm × Nat)) := do
  let st ← get
  if st.lemmaTable.isEmpty || isTinyLeaf d then
    return none
  let (a, b, T) := derivConclusion d
  let vkey := mkLocalVisitKey Γ a b T
  let pair? : Option (Array Nat × CanonFactKey) :=
    match st.callTable[vkey]? with
    | some pair => some pair
    | none =>
        if (freeBVarsMask a ||| freeBVarsMask b ||| freeBVarsMask T) == 0 then
          let ckey0 := mkCanonFactKey st.U [] a b T
          if st.lemmaTable.contains ckey0 then some (#[], ckey0) else none
        else none
  let some (kept, ckey) := pair? | return none
  let some lem := st.lemmaTable[ckey]? | return none
  emitLemmaCall scope tScope kept lem

/-! ## Main `ProjDeriv` → `WitnessDAG` compiler -/

/-- The premise `alpha cur (pi x D B)` of a literal walk step: the renaming proof returned by
`preparePiForProjStep`. An MM0 theorem application requires its bound variable `x` to occur in
none of the arguments that do not depend on it (syntactic occurrence, bound occurrences
included), among them `cur` itself, so a step always renames `cur`'s binder apart. -/
def emitStepAlpha (idRename? : Option Nat) : EmitM Nat :=
  match idRename? with
  | some id => pure id
  | none => throw "emitStepAlpha: walk step binder not renamed apart from the product"

/-- One literal walk step at `cur`, a product, substituting `val`: returns the step's binder `x`
(fresh: apart from `cur`, `val`, `avoid` and the tail's result), its domain `D` and body `B`,
the proof of `alpha cur (pi x D B)` (a renaming of `cur`'s binder), the substituted body with
its `subst` proof, and the result and proof of `tail`, which walks on from the substituted
body. -/
def emitLitStep (avoid : List Preterm) (val cur : Preterm)
    (tail : Preterm → EmitM (Preterm × Nat)) :
    EmitM (Nat × Preterm × Preterm × Nat × Preterm × Nat × Preterm × Nat) := do
  let avoid := val :: cur :: avoid
  let (x0, tD0, tB0, idA0?) ← preparePiForProjStep avoid (some val) cur
  let (r1, idSub0) ← emitSubstDirect x0 val tB0
  let (rOut, idTail) ← tail r1
  let (x, tD, tB, idA?, r1F, idSub, rOutF, idTailF) ←
    if !occursB x0 rOut then
      pure (x0, tD0, tB0, idA0?, r1, idSub0, rOut, idTail)
    else
      let (x1, tD1, tB1, idA1?) ← preparePiForProjStep (rOut :: avoid) (some val) cur
      let (r1', idSub1) ← emitSubstDirect x1 val tB1
      if r1' == r1 then
        pure (x1, tD1, tB1, idA1?, r1, idSub1, rOut, idTail)
      else
        let (rOut', idTail') ← tail r1'
        pure (x1, tD1, tB1, idA1?, r1', idSub1, rOut', idTail')
  let idAlpha ← emitStepAlpha idA?
  return (x, tD, tB, idAlpha, r1F, idSub, rOutF, idTailF)

/-- Walk `params` literally along the constructor type `cur` (`walkParamsNil` /
`walkParamsCons`). -/
def emitWalkParams (tScope : Preterm) (cur : Preterm) :
    List Preterm → EmitM (Preterm × Nat)
  | [] => do
      let st ← get
      let id ← emitRule walkParamsNilAxIdx [world, num st.U, tScope, cur] []
        (projOp walkParamsTermIdx [world, num st.U, tScope, num 0, mkEnil, cur, cur])
      return (cur, id)
  | pTerm :: remParams => do
      let st ← get
      let (x, tD, tB, idAlpha, r1, idSub, rOut, idTail) ←
        emitLitStep (tScope :: remParams) pTerm cur
          (fun r1 => emitWalkParams tScope r1 remParams)
      let k := remParams.length
      let tPs := encExprs remParams
      let id ← emitRule walkParamsConsAxIdx
        [.var x, world, num st.U, tScope, num k, pTerm, tPs, cur, tD, tB, r1, rOut]
        [idAlpha, idSub, idTail]
        (projOp walkParamsTermIdx
          [world, num st.U, tScope, num (k + 1), mkEcons pTerm tPs, cur, rOut])
      return (rOut, id)

/-- Walk the fields `j .. i-1` (`n = i - j` of them) literally from `cur` (`walkFieldsNil` /
`walkFieldsStep`, a structure ruled out of `Prop`). -/
def emitWalkFields (tScope : Preterm) (tn : Lean.Name) (ts1 : Preterm) (i : Nat) :
    Nat → Nat → Preterm → EmitM (Preterm × Nat)
  | 0, j, cur => do
      if j != i then throw "emitWalkFields: index count mismatch"
      let st ← get
      let id ← emitRule walkFieldsNilAxIdx
        [world, num st.U, tScope, encodeName tn, ts1, num j, cur] []
        (projOp walkFieldsTermIdx
          [world, num st.U, tScope, encodeName tn, ts1, num j, num j, cur, cur])
      return (cur, id)
  | n + 1, j, cur => do
      let st ← get
      let tProjJ := mkProj (encodeName tn) (num j) ts1
      let (x, tD, tB, idAlpha, r1, idSub, rOut, idTail) ←
        emitLitStep [tScope, ts1] tProjJ cur
          (fun r1 => emitWalkFields tScope tn ts1 i n (j + 1) r1)
      let id ← emitRule walkFieldsStepAxIdx
        [.var x, world, num st.U, tScope, encodeName tn, ts1, num j, num i, cur, tD, tB, r1, rOut]
        [idAlpha, idSub, idTail]
        (projOp walkFieldsTermIdx
          [world, num st.U, tScope, encodeName tn, ts1, num j, num i, cur, rOut])
      return (rOut, id)

/-- The premises of `projEq` / `projEqProp` other than the guard, from the emitted derivations
`eST` (the structure type at its sort), `eS` (`s1 ≡ s2` at the structure type) and `eFT` (the
field type at its sort). `walkFields` walks the fields before `i` from the type after the
parameters. Returns the conclusion `(proj tn i s1, proj tn i s2, fieldTy)`, the axiom's arguments,
and the premise proofs in the axiom's order: `structInfo`, `below`, `sameLevels`, `instExpr`,
`inst`, the two `appList`s, the structure type at `univ (lT.inst ls)`, `s1 ≡ s2`, `walkParams`,
the field walk, the final step's `alpha`, and the field type at `univ fieldLvl`. -/
def emitProjEqCommon (tScope : Preterm) (r : StructInfoRecord) (i : Nat) (ls : List VLevel)
    (fieldLvl : VLevel) (eST eS eFT : Preterm × Preterm × Preterm × Nat)
    (walkFields : Preterm → Preterm → EmitM (Preterm × Nat)) :
    EmitM (Preterm × Preterm × Preterm × List Preterm × List Nat) := do
  let st ← get
  let some tCtorTy := projExprApartWith st.natMode r.ctorTy
    | throw "projEq: failed to encode ctorTy"
  let idSI ← emitHyp (projOp structInfoTermIdx
    [world, encodeName r.tn, encodeName r.ctor, num r.nL, num r.nP, num r.nI, num r.nF,
     tCtorTy, level r.lT])
  let idBelow ← emitBelow i r.nF
  let idSame ← emitSameLevels st.U ls ls
  let (tCtorTyI, idInstCtor) ← emitInstExpr ls tCtorTy
  let (structLvl, idInstLvl) ← emitInstLevel ls r.lT
  let (tStructTy, tStructTy', tStructU, idStructTy0) := eST
  let idStructTy ← emitAlignEq tScope tStructTy tStructTy' tStructU
    tStructTy tStructTy (op .univ [level structLvl]) idStructTy0
  let (ts1, ts2, tStructS, idS0) := eS
  let idS ← emitAlignEq tScope ts1 ts2 tStructS ts1 ts2 tStructTy idS0
  let (tHd, tArgs) := splitAppTerm tStructTy
  let tConstTn := op .constant [encodeName r.tn, levels ls]
  if tHd != tConstTn || tArgs.length != r.nP + r.nI then
    throw s!"projEq: structTy head/arity mismatch for '{r.tn}'"
  let tParamList := tArgs.take r.nP
  let tIdxList := tArgs.drop r.nP
  let (tHeadP, tParamsExprs, idAppP) ← emitAppList tConstTn tParamList
  let (tStructChk, tIndicesExprs, idAppI) ← emitAppList tHeadP tIdxList
  if tStructChk != tStructTy then throw "projEq: appList structTy reconstruction mismatch"
  let (tRAfterP, idWalkP) ← emitWalkParams tScope tCtorTyI tParamList
  let (tRAtI, idWalkF) ← walkFields ts1 tRAfterP
  let avoidAll := [tScope, tCtorTy, tCtorTyI, tParamsExprs, tIndicesExprs,
    tHeadP, tStructTy, ts1, ts2, tRAfterP, tRAtI]
  let (x, tFieldTy, tFinalBody, idFinalA?) ← preparePiForProjStep avoidAll none tRAtI
  let idFinal ← emitStepAlpha idFinalA?
  let (tFT1, tFT2, tFTU, idFieldTy0) := eFT
  let idFieldTy ← emitAlignEq tScope tFT1 tFT2 tFTU
    tFieldTy tFieldTy (op .univ [level fieldLvl]) idFieldTy0
  let tl := mkProj (encodeName r.tn) (num i) ts1
  let tr := mkProj (encodeName r.tn) (num i) ts2
  let args := [.var x, world, num st.U, tScope, encodeName r.tn, encodeName r.ctor,
    num r.nL, num r.nP, num r.nI, num r.nF, num i, tCtorTy, tCtorTyI, level r.lT, levels ls,
    tParamsExprs, tIndicesExprs, tHeadP, tStructTy, ts1, ts2, tRAfterP, tRAtI,
    tFieldTy, tFinalBody, level structLvl, level fieldLvl]
  let prems := [idSI, idBelow, idSame, idInstCtor, idInstLvl, idAppP, idAppI, idStructTy, idS,
    idWalkP, idWalkF, idFinal, idFieldTy]
  return (tl, tr, tFieldTy, args, prems)

mutual

/-- Walk the fields `j .. i-1` literally from `cur` for a structure that may be a proposition
(`walkFieldsGNil` / `walkFieldsGStep`): each step is `fstepFree` (its body does not depend on the
field) or `fstepProp` with the proof in `props` that the field's type is a proposition. -/
def emitWalkFieldsG (scope : Scope) (tScope : Preterm)
    (Γ : List Spec.Expr) (tn : Lean.Name) (ts1 : Preterm) (j i : Nat) (cur : Preterm)
    (props : List (Option ProjDeriv)) : EmitM (Preterm × Nat) :=
  match props with
  | [] => do
      if j != i then throw "emitWalkFieldsG: index count mismatch"
      let st ← get
      let id ← emitRule walkFieldsGNilAxIdx
        [world, num st.U, tScope, encodeName tn, ts1, num j, cur] []
        (projOp walkFieldsGTermIdx
          [world, num st.U, tScope, encodeName tn, ts1, num j, num j, cur, cur])
      return (cur, id)
  | optDDomProp :: rest => do
      let st ← get
      let tProjJ := mkProj (encodeName tn) (num j) ts1
      let (x, tD, tB, idAlpha, r1, idSub, rOut, idTail) ←
        emitLitStep [tScope, ts1] tProjJ cur
          (fun r1 => emitWalkFieldsG scope tScope Γ tn ts1 (j + 1) i r1 rest)
      let tPi := op .pi [.var x, tD, tB]
      let idFstep ← match optDDomProp with
        | none =>
            if occursB x tB then
              throw s!"emitWalkFieldsG: fstepFree DV violated (binder x={x} occurs in body)"
            emitRule fstepFreeAxIdx
              [.var x, world, num st.U, tScope, cur, tD, tB] [idAlpha]
              (projOp fstepTermIdx [world, num st.U, tScope, cur, tPi])
        | some dDomProp =>
            let (td1, td2, tdU, idDom0) ← emitDeriv scope tScope Γ dDomProp
            let idDom ← emitAlignEq tScope td1 td2 tdU tD tD (op .univ [level .zero]) idDom0
            emitRule fstepPropAxIdx
              [.var x, world, num st.U, tScope, cur, tD, tB] [idAlpha, idDom]
              (projOp fstepTermIdx [world, num st.U, tScope, cur, tPi])
      let id ← emitRule walkFieldsGStepAxIdx
        [.var x, world, num st.U, tScope, encodeName tn, ts1, num j, num i, cur, tD, tB, r1, rOut]
        [idFstep, idSub, idTail]
        (projOp walkFieldsGTermIdx
          [world, num st.U, tScope, encodeName tn, ts1, num j, num i, cur, rOut])
      return (rOut, id)
termination_by (sizeOf props, 0)

/-- Walk a constructor's arguments literally from `cur` (`walkArgsNil` / `walkArgsCons`), each
argument typed at its step's domain by its derivation in `dArgs`. -/
def emitWalkArgs (scope : Scope) (tScope : Preterm)
    (Γ : List Spec.Expr) (cur : Preterm) (aTerms : List Preterm) (dArgs : List ProjDeriv) :
    EmitM (Preterm × Nat) :=
  match aTerms, dArgs with
  | [], [] => do
      let st ← get
      let id ← emitRule walkArgsNilAxIdx [world, num st.U, tScope, cur] []
        (projOp walkArgsTermIdx [world, num st.U, tScope, mkEnil, cur, cur])
      return (cur, id)
  | aTerm :: rem, dArg :: restD => do
      let st ← get
      let (x, tD, tB, idAlpha, r1, idSub, rOut, idTail) ←
        emitLitStep (tScope :: rem) aTerm cur
          (fun r1 => emitWalkArgs scope tScope Γ r1 rem restD)
      let (ta1, ta2, taT, idArg0) ← emitDeriv scope tScope Γ dArg
      let idArg ← emitAlignEq tScope ta1 ta2 taT aTerm aTerm tD idArg0
      let tAs := encExprs rem
      let id ← emitRule walkArgsConsAxIdx
        [.var x, world, num st.U, tScope, aTerm, tAs, cur, tD, tB, r1, rOut]
        [idAlpha, idArg, idSub, idTail]
        (projOp walkArgsTermIdx [world, num st.U, tScope, mkEcons aTerm tAs, cur, rOut])
      return (rOut, id)
  | _, _ => throw "emitWalkArgs: argument/typing count mismatch"
termination_by (sizeOf dArgs, 0)

/-- Memoized entry point for compiling a `ProjDeriv` in scope `(scope, tScope, Γ)`: checks
`derivCache` first (O(1) intra-scope sharing), then `lemmaTable` (O(1) cross-scope/cross-decl
shared local MM0 theorem citation), and otherwise recurses into `emitDerivCore`. -/
def emitDeriv (scope : Scope) (tScope : Preterm)
    (Γ : List Spec.Expr) (d : ProjDeriv) : EmitM (Preterm × Preterm × Preterm × Nat) := do
  match derivCacheKey? tScope scope.hidden d with
  | none =>
      if let some hit ← tryEmitLemmaCall scope tScope Γ d then
        return hit
      emitDerivCore scope tScope Γ d
  | some key =>
      let hit? ← fun st => .ok (st.derivCache[key]?, st)
      if let some hit := hit? then
        return hit
      let res ← match ← tryEmitLemmaCall scope tScope Γ d with
        | some hit => pure hit
        | none => emitDerivCore scope tScope Γ d
      fun st =>
        .ok (res, { st with derivCache := st.derivCache.insert key res })
termination_by (sizeOf d, 1)

/-- Compile a `ProjDeriv` in scope `(scope, tScope, Γ)`, returning `(tl, tr, tT, nodeId)` where
`nodeId` concludes `eq E (num U) tScope tl tr tT`. -/
def emitDerivCore (scope : Scope) (tScope : Preterm)
    (Γ : List Spec.Expr) (d : ProjDeriv) : EmitM (Preterm × Preterm × Preterm × Nat) :=
  match d with
  | .bvar i _ => do
      let st ← get
      let (x, tLkA, tCanonA, hAlpha?, idLk) ←
        emitLookup scope.entries (scope.position st.baseScope.size i)
      let idVar ← emitCoreRule .var [.var x, world, num st.U, tScope, tLkA] [idLk]
        (op .eq [world, num st.U, tScope, .var x, .var x, tLkA])
      match hAlpha? with
      | none => return (.var x, .var x, tLkA, idVar)
      | some hAlpha =>
          let idRefl ← emitAlphaRule .alphaRefl [.var x] [] (alphaOp (.var x) (.var x))
          let idAlpha ← emitHyp hAlpha
          let id ← emitAlphaRule .eqAlpha
            [world, num st.U, tScope, .var x, .var x, .var x, .var x, tLkA, tCanonA]
            [idVar, idRefl, idRefl, idAlpha]
            (op .eq [world, num st.U, tScope, .var x, .var x, tCanonA])
          return (.var x, .var x, tCanonA, id)
  | .symm _ _ _ d => do
      let st ← get
      let (ta, tb, tA, id0) ← emitDeriv scope tScope Γ d
      let id ← emitCoreRule .symm [world, num st.U, tScope, ta, tb, tA] [id0]
        (op .eq [world, num st.U, tScope, tb, ta, tA])
      return (tb, ta, tA, id)
  | .trans _ _ _ _ d1 d2 => do
      let st ← get
      let (ta0, tb10, tA10, id10) ← emitDeriv scope tScope Γ d1
      let (tb2, tc0, tA2, id2) ← emitDeriv scope tScope Γ d2
      let cFloor := max st.worldBound st.minFresh
      let expCap := if !st.isLocalLemma then 22 else 14
      let (ta, tb1, tc, tA1, id1) ←
        if cFloor + countDummyVars (cFloor + 1) [tScope, ta0, tb10, tc0, tA10] > 34 ||
           countDummyVars st.dummyFloor [tScope, ta0, tb10, tc0, tA10] > expCap then
          let ta := compactBindersWithState st ta0
          let tb1 := if tb10 == ta0 then ta else compactBindersWithState st tb10
          let tc := if tc0 == tb10 then tb1 else if tc0 == ta0 then ta else compactBindersWithState st tc0
          let tA1 := compactBindersWithState st tA10
          let id1 ← emitAlignEq tScope ta0 tb10 tA10 ta tb1 tA1 id10
          pure (ta, tb1, tc, tA1, id1)
        else
          pure (ta0, tb10, tc0, tA10, id10)
      let id2' ← emitAlignEq tScope tb2 tc0 tA2 tb1 tc tA1 id2
      let id ← emitCoreRule .trans [world, num st.U, tScope, ta, tb1, tc, tA1] [id1, id2']
        (op .eq [world, num st.U, tScope, ta, tc, tA1])
      return (ta, tc, tA1, id)
  | .sortDF l1 l2 => do
      let st ← get
      let idEq ← emitLevelEquiv st.U l1 l2
      let tl := op .univ [level l1]
      let tr := op .univ [level l2]
      let tT := op .univ [level (.succ l1)]
      let id ← emitCoreRule .sortEq [world, num st.U, tScope, level l1, level l2] [idEq]
        (op .eq [world, num st.U, tScope, tl, tr, tT])
      return (tl, tr, tT, id)
  | .constDF c k ty ls1 ls2 => do
      let st ← get
      let some tTy := projExprApartWith st.natMode ty | throw s!"constDF: failed to encode type of '{c}'"
      let idHas ← emitHyp (op .has [world, encodeName c, num k, tTy])
      let idSame ← emitSameLevels st.U ls1 ls2
      let (tInst, idInst) ← emitInstExpr ls1 tTy
      let tl := op .constant [encodeName c, levels ls1]
      let tr := op .constant [encodeName c, levels ls2]
      let id ← emitCoreRule .constEq
        [world, num st.U, tScope, encodeName c, num k, tTy, tInst, levels ls1, levels ls2]
        [idHas, idSame, idInst]
        (op .eq [world, num st.U, tScope, tl, tr, tInst])
      return (tl, tr, tInst, id)
  | .appDF _ _ _ _ _ _ df da => do
      let st ← get
      let (tf0, tg0, tPi00, idf00) ← emitDeriv scope tScope Γ df
      let (ta0, tb0, tAa, ida00) ← emitDeriv scope tScope Γ da
      let cFloor := max st.worldBound st.minFresh
      let expCap := if !st.isLocalLemma then 22 else 14
      let (tf, tg, tPi0, idf0, ta, tb, ida0) ←
        if cFloor + countDummyVars (cFloor + 1) [tScope, tf0, tg0, tPi00, ta0, tb0] > 34 ||
           countDummyVars st.dummyFloor [tScope, tf0, tg0, tPi00, ta0, tb0] > expCap then
          let tf := compactBindersWithState st tf0
          let tg := if tg0 == tf0 then tf else compactBindersWithState st tg0
          let tPi0 := compactBindersWithState st tPi00
          let idf0 ← emitAlignEq tScope tf0 tg0 tPi00 tf tg tPi0 idf00
          let ta := compactBindersWithState st ta0
          let tb := if tb0 == ta0 then ta else compactBindersWithState st tb0
          let ida0 ← emitAlignEq tScope ta0 tb0 tAa ta tb tAa ida00
          pure (tf, tg, tPi0, idf0, ta, tb, ida0)
        else
          pure (tf0, tg0, tPi00, idf00, ta0, tb0, ida00)
      let (x, tA, tB, idAlphaPi?) ← preparePiForApp tScope ta tb tPi0
      let tPi := op .pi [.var x, tA, tB]
      let idf ← match idAlphaPi? with
        | none => pure idf0
        | some idAlphaPi =>
            let idRefF ← emitAlphaRule .alphaRefl [tf] [] (alphaOp tf tf)
            let idRefG ← if tf == tg then pure idRefF
              else emitAlphaRule .alphaRefl [tg] [] (alphaOp tg tg)
            emitAlphaRule .eqAlpha [world, num st.U, tScope, tf, tg, tf, tg, tPi0, tPi]
              [idf0, idRefF, idRefG, idAlphaPi]
              (op .eq [world, num st.U, tScope, tf, tg, tPi])
      let ida ← emitAlignEq tScope ta tb tAa ta tb tA ida0
      let (tR, idSub) ← emitSubstDirect x ta tB
      let tl := op .app [tf, ta]
      let tr := op .app [tg, tb]
      let id ← emitCoreRule .appEq
        [.var x, world, num st.U, tScope, tf, tg, ta, tb, tA, tB, tR]
        [idf, ida, idSub]
        (op .eq [world, num st.U, tScope, tl, tr, tR])
      return (tl, tr, tR, id)
  | .lamDF A _ _ _ _ u dA db => do
      let st ← get
      let start := max st.depFloor (max st.worldBound st.minFresh) + 1
      let x0 := smallestFreeVarAvoid start [tScope]
      let savedMinFresh := st.minFresh
      modify fun s => { s with minFresh := max s.minFresh x0 }
      let (tA0, tC0, tSortA, idA0) ← emitDeriv scope tScope Γ dA
      modify fun s => { s with minFresh := savedMinFresh }
      let tA := compactDomainIfHighWithState st tA0
      let tC := if tC0 == tA0 then tA else compactDomainIfHighWithState st tC0
      let idA ← emitAlignEq tScope tA0 tC0 tSortA tA tC (op .univ [level u]) idA0
      let x := if occursB x0 tA || occursB x0 tC then smallestFreeVarAvoid start [tScope, tA, tC] else x0
      let tScope' := op .push [tScope, .var x, tA]
      let (tb, td, tB, idB) ← emitDeriv (scope.push x tA tScope) tScope' (A :: Γ) db
      let tl := op .lam [.var x, tA, tb]
      let tr := op .lam [.var x, tC, td]
      let tT := op .pi [.var x, tA, tB]
      let id ← emitCoreRule .lamEq
        [.var x, world, num st.U, tScope, tA, tC, tb, td, tB, level u]
        [idA, idB]
        (op .eq [world, num st.U, tScope, tl, tr, tT])
      return (tl, tr, tT, id)
  | .forallEDF A _ _ _ u v dA db => do
      let st ← get
      let start := max st.depFloor (max st.worldBound st.minFresh) + 1
      let x0 := smallestFreeVarAvoid start [tScope]
      let savedMinFresh := st.minFresh
      modify fun s => { s with minFresh := max s.minFresh x0 }
      let (tA0, tC0, tSortA, idA0) ← emitDeriv scope tScope Γ dA
      modify fun s => { s with minFresh := savedMinFresh }
      let tA := compactDomainIfHighWithState st tA0
      let tC := if tC0 == tA0 then tA else compactDomainIfHighWithState st tC0
      let idA ← emitAlignEq tScope tA0 tC0 tSortA tA tC (op .univ [level u]) idA0
      let x := if occursB x0 tA || occursB x0 tC then smallestFreeVarAvoid start [tScope, tA, tC] else x0
      let tScope' := op .push [tScope, .var x, tA]
      let (tb, td, tSortB, idB0) ← emitDeriv (scope.push x tA tScope) tScope' (A :: Γ) db
      let idB ← emitAlignEq tScope' tb td tSortB tb td (op .univ [level v]) idB0
      let tl := op .pi [.var x, tA, tb]
      let tr := op .pi [.var x, tC, td]
      let tT := op .univ [level (.imax u v)]
      let id ← emitCoreRule .piEq
        [.var x, world, num st.U, tScope, tA, tC, tb, td, level u, level v]
        [idA, idB]
        (op .eq [world, num st.U, tScope, tl, tr, tT])
      return (tl, tr, tT, id)
  | .defeqDF _ _ _ _ u dAB dab => do
      let st ← get
      let (tA00, tB00, tSort, idAB0) ← emitDeriv scope tScope Γ dAB
      let (ta0, tb0, tA0, idab0) ← emitDeriv scope tScope Γ dab
      let cFloor := max st.worldBound st.minFresh
      let expCap := if !st.isLocalLemma then 22 else 14
      let (tA, tB, ta, tb) :=
        if cFloor + countDummyVars (cFloor + 1) [tScope, tA00, tB00, ta0, tb0] > 34 ||
           countDummyVars st.dummyFloor [tScope, tA00, tB00, ta0, tb0] > expCap then
          let tA := compactBindersWithState st tA00
          let tB := if tB00 == tA00 then tA else compactBindersWithState st tB00
          let ta := compactBindersWithState st ta0
          let tb := if tb0 == ta0 then ta else compactBindersWithState st tb0
          (tA, tB, ta, tb)
        else
          (tA00, tB00, ta0, tb0)
      let idAB ← emitAlignEq tScope tA00 tB00 tSort tA tB (op .univ [level u]) idAB0
      let idab ← emitAlignEq tScope ta0 tb0 tA0 ta tb tA idab0
      let id ← emitCoreRule .conv
        [world, num st.U, tScope, tA, tB, ta, tb, level u]
        [idAB, idab]
        (op .eq [world, num st.U, tScope, ta, tb, tB])
      return (ta, tb, tB, id)
  | .beta A _ _ _ db da => do
      let st ← get
      let (ta0, ta0', tA0, ida0) ← emitDeriv scope tScope Γ da
      let tA := compactDomainIfHighWithState st tA0
      let ta := compactDomainIfHighWithState st ta0
      let ida ← emitAlignEq tScope ta0 ta0' tA0 ta ta tA ida0
      let start := max st.depFloor (max st.worldBound st.minFresh) + 1
      let x := smallestFreeVarAvoid start [tScope, tA, ta]
      let tScope' := op .push [tScope, .var x, tA]
      let (tb0, tb0', tB0, idb0) ← emitDeriv (scope.push x tA tScope) tScope' (A :: Γ) db
      let expCap := if !st.isLocalLemma then 22 else 14
      let (tb0, tb0', tB0, idb0) ←
        if countDummyVars st.dummyFloor [tScope', tA, ta, tb0, tB0] > expCap then
          let tbC := compactBindersWithState st tb0
          let tBC := compactBindersWithState st tB0
          let idbC ← emitAlignEq tScope' tb0 tb0' tB0 tbC tbC tBC idb0
          pure (tbC, tbC, tBC, idbC)
        else
          pure (tb0, tb0', tB0, idb0)
      let needB := !canSubstDirect st.exprDepFloor x ta tb0
      let needT := !canSubstDirect st.exprDepFloor x ta tB0
      let (tb, tB, idb) ←
        if needB || needT then
          let (tbf, idBF?) ←
            if needB then
              match ← emitFreshenForSubst x ta tb0 with
              | some (bf, dF) => pure (bf, some dF)
              | none => pure (tb0, none)
            else pure (tb0, none)
          let (tBf, idTF?) ←
            if needT then
              match ← emitFreshenForSubst x ta tB0 with
              | some (Bf, dF) => pure (Bf, some dF)
              | none => pure (tB0, none)
            else pure (tB0, none)
          let idb1 ← emitAlignEq tScope' tb0 tb0' tB0 tb0 tb0 tB0 idb0
          let idb2 ← match idTF? with
            | none => pure idb1
            | some idTF =>
                let idRefB ← emitAlphaRule .alphaRefl [tb0] [] (alphaOp tb0 tb0)
                emitAlphaRule .eqAlpha [world, num st.U, tScope', tb0, tb0, tb0, tb0, tB0, tBf]
                  [idb1, idRefB, idRefB, idTF]
                  (op .eq [world, num st.U, tScope', tb0, tb0, tBf])
          let idb3 ← match idBF? with
            | none => pure idb2
            | some idBF =>
                let idRefT ← emitAlphaRule .alphaRefl [tBf] [] (alphaOp tBf tBf)
                emitAlphaRule .eqAlpha [world, num st.U, tScope', tb0, tb0, tbf, tbf, tBf, tBf]
                  [idb2, idBF, idBF, idRefT]
                  (op .eq [world, num st.U, tScope', tbf, tbf, tBf])
          pure (tbf, tBf, idb3)
        else
          let idb' ← emitAlignEq tScope' tb0 tb0' tB0 tb0 tb0 tB0 idb0
          pure (tb0, tB0, idb')
      let (tr, idSubB) ← emitSubstDirect x ta tb
      let (tT, idSubT) ← emitSubstDirect x ta tB
      let tl := op .app [op .lam [.var x, tA, tb], ta]
      let id ← emitCoreRule .beta
        [.var x, world, num st.U, tScope, tA, ta, tb, tB, tr, tT]
        [idb, ida, idSubB, idSubT]
        (op .eq [world, num st.U, tScope, tl, tr, tT])
      return (tl, tr, tT, id)
  | .eta _ _ _ df => do
      let st ← get
      let (tf, tf', tPi0, idf0) ← emitDeriv scope tScope Γ df
      let some (x0, tA0, tB0) := asPi? tPi0 | throw "eta: expected pi type"
      let (x, tA, tB, idPiA?) ←
        if !(1 ≤ x0 && x0 ≤ st.depFloor) && !occursB x0 tA0 && !occursB x0 tf then
          pure (x0, tA0, tB0, none)
        else
          preparePiForProjStep [tScope, tf] none tPi0
      let tPi := op .pi [.var x, tA, tB]
      let idf ←
        if tf == tf' then
          match idPiA? with
          | none => pure idf0
          | some idPiA =>
              let idRefF ← emitAlphaRule .alphaRefl [tf] [] (alphaOp tf tf)
              emitAlphaRule .eqAlpha [world, num st.U, tScope, tf, tf, tf, tf, tPi0, tPi]
                [idf0, idRefF, idRefF, idPiA]
                (op .eq [world, num st.U, tScope, tf, tf, tPi])
        else
          emitAlignEq tScope tf tf' tPi0 tf tf tPi idf0
      let tl := op .lam [.var x, tA, op .app [tf, .var x]]
      let id ← emitCoreRule .eta
        [.var x, world, num st.U, tScope, tA, tf, tB]
        [idf]
        (op .eq [world, num st.U, tScope, tl, tf, tPi])
      return (tl, tf, tPi, id)
  | .proofIrrel _ _ _ dp dh1 dh2 => do
      let st ← get
      let (tp, tp', tU, idp0) ← emitDeriv scope tScope Γ dp
      let idp ← emitAlignEq tScope tp tp' tU tp tp (op .univ [level .zero]) idp0
      let (th, th', tp1, idh10) ← emitDeriv scope tScope Γ dh1
      let idh1 ← emitAlignEq tScope th th' tp1 th th tp idh10
      let (tk, tk', tp2, idh20) ← emitDeriv scope tScope Γ dh2
      let idh2 ← emitAlignEq tScope tk tk' tp2 tk tk tp idh20
      let id ← emitCoreRule .proofIrrel
        [world, num st.U, tScope, tp, th, tk]
        [idp, idh1, idh2]
        (op .eq [world, num st.U, tScope, th, tk, tp])
      return (th, tk, tp, id)
  | .equation k lhs rhs ty ls => do
      let st ← get
      let some tLhs := projExprApartWith st.natMode lhs | throw "equation: failed to encode lhs"
      let some tRhs := projExprApartWith st.natMode rhs | throw "equation: failed to encode rhs"
      let some tTy := projExprApartWith st.natMode ty | throw "equation: failed to encode ty"
      let idEqn ← emitHyp (op .equation [world, num k, tLhs, tRhs, tTy])
      let idSame ← emitSameLevels st.U ls ls
      let (tl, idIL) ← emitInstExpr ls tLhs
      let (tr, idIR) ← emitInstExpr ls tRhs
      let (tA, idIA) ← emitInstExpr ls tTy
      let id ← emitCoreRule .extra
        [world, num st.U, tScope, num k, tLhs, tRhs, tTy, tl, tr, tA, levels ls]
        [idEqn, idSame, idIL, idIR, idIA]
        (op .eq [world, num st.U, tScope, tl, tr, tA])
      return (tl, tr, tA, id)
  | .projEq r i ls _ _ _ _ fieldLvl _ _ dStructTy dS dFieldTy nz => do
      let eST ← emitDeriv scope tScope Γ dStructTy
      let eS ← emitDeriv scope tScope Γ dS
      let eFT ← emitDeriv scope tScope Γ dFieldTy
      let (tl, tr, tFieldTy, args, prems) ←
        emitProjEqCommon tScope r i ls fieldLvl eST eS eFT
          (fun ts1 tRAfterP => emitWalkFields tScope r.tn ts1 i i 0 tRAfterP)
      let st ← get
      let idNZ ← emitNeverZero nz
      let id ← emitRule projEqAxIdx args (prems ++ [idNZ])
        (op .eq [world, num st.U, tScope, tl, tr, tFieldTy])
      return (tl, tr, tFieldTy, id)
  | .projEqProp r i ls _ _ _ _ fieldLvl _ _ dStructTy dS props dFieldTy => do
      let eST ← emitDeriv scope tScope Γ dStructTy
      let eS ← emitDeriv scope tScope Γ dS
      let eFT ← emitDeriv scope tScope Γ dFieldTy
      let (tl, tr, tFieldTy, args, prems) ←
        emitProjEqCommon tScope r i ls fieldLvl eST eS eFT
          (fun ts1 tRAfterP => emitWalkFieldsG scope tScope Γ r.tn ts1 0 i tRAfterP props)
      let st ← get
      let idFieldProp ← emitLevelEquiv st.U fieldLvl .zero
      let id ← emitRule projEqPropAxIdx args (prems ++ [idFieldProp])
        (op .eq [world, num st.U, tScope, tl, tr, tFieldTy])
      return (tl, tr, tFieldTy, id)
  | .projBeta r i ls _ _ _ _ dParams dFields dProj dVal => do
      let st ← get
      let some tCtorTy := projExprApartWith st.natMode r.ctorTy
        | throw "projBeta: failed to encode ctorTy"
      let idSI ← emitHyp (projOp structInfoTermIdx
        [world, encodeName r.tn, encodeName r.ctor, num r.nL, num r.nP, num r.nI, num r.nF,
         tCtorTy, level r.lT])
      let idSame ← emitSameLevels st.U ls ls
      let idBelow ← emitBelow i r.nF
      let (tProjL, tProjR, tFieldTy, idProj0) ← emitDeriv scope tScope Γ dProj
      let idProj ← emitAlignEq tScope tProjL tProjR tFieldTy tProjL tProjL tFieldTy idProj0
      let some (_, _, tCtorApp) := asProj? tProjL | throw "projBeta: expected proj LHS"
      let (tHd, tArgs) := splitAppTerm tCtorApp
      let tConstCtor := op .constant [encodeName r.ctor, levels ls]
      if tHd != tConstCtor || tArgs.length != r.nP + r.nF then
        throw s!"projBeta: ctorApp head/arity mismatch for '{r.ctor}'"
      let tParamList := tArgs.take r.nP
      let tFieldList := tArgs.drop r.nP
      let (tCtorP, tParamsExprs, idAppP) ← emitAppList tConstCtor tParamList
      let (tCtorAppChk, tFieldsExprs, idAppF) ← emitAppList tCtorP tFieldList
      if tCtorAppChk != tCtorApp then throw "projBeta: appList ctorApp mismatch"
      let (tVal, idNth) ← emitNthExpr i tFieldList
      let (tCtorTyI, idInstCtor) ← emitInstExpr ls tCtorTy
      let (tRMid, idWalkP) ← emitWalkArgs scope tScope Γ tCtorTyI tParamList dParams
      let (tROut, idWalkF) ← emitWalkArgs scope tScope Γ tRMid tFieldList dFields
      let (tVal1, tVal2, tValT, idVal0) ← emitDeriv scope tScope Γ dVal
      let idVal ← emitAlignEq tScope tVal1 tVal2 tValT tVal tVal tFieldTy idVal0
      let id ← emitRule projBetaAxIdx
        [world, num st.U, tScope, encodeName r.tn, encodeName r.ctor,
         num r.nL, num r.nP, num r.nI, num r.nF, num i, tCtorTy, tCtorTyI, level r.lT, levels ls,
         tParamsExprs, tFieldsExprs, tCtorP, tCtorApp, tVal, tFieldTy, tRMid, tROut]
        [idSI, idSame, idBelow, idAppP, idAppF, idNth, idInstCtor, idWalkP, idWalkF, idProj, idVal]
        (op .eq [world, num st.U, tScope, tProjL, tVal, tFieldTy])
      return (tProjL, tVal, tFieldTy, id)
  | .structEta r ls _ _ dE dCtorApp => do
      let st ← get
      let idSEI ← emitHyp (projStructEtaInfoApart r.tn r.ctor r.nL r.nP r.nF)
      let idSame ← emitSameLevels st.U ls ls
      let (tE, tE', tStructTy, idE0) ← emitDeriv scope tScope Γ dE
      let idE ← emitAlignEq tScope tE tE' tStructTy tE tE tStructTy idE0
      let (tHd, tParamList) := splitAppTerm tStructTy
      let tConstTn := op .constant [encodeName r.tn, levels ls]
      if tHd != tConstTn || tParamList.length != r.nP then
        throw s!"structEta: structTy head/arity mismatch for '{r.tn}'"
      let (tStructChk, tParamsExprs, idAppStruct) ← emitAppList tConstTn tParamList
      if tStructChk != tStructTy then throw "structEta: appList structTy mismatch"
      let tConstCtor := op .constant [encodeName r.ctor, levels ls]
      let (tCtorP, _, idAppCtor) ← emitAppList tConstCtor tParamList
      let (tCtorApp, idAppProjs) ← emitAppProjs r.tn tE 0 r.nF tCtorP
      let (tCA1, tCA2, tCAT, idCA0) ← emitDeriv scope tScope Γ dCtorApp
      let idCA ← emitAlignEq tScope tCA1 tCA2 tCAT tCtorApp tCtorApp tStructTy idCA0
      let id ← emitRule structEtaAxIdx
        [world, num st.U, tScope, encodeName r.tn, encodeName r.ctor,
         num r.nL, num r.nP, num r.nF, levels ls, tParamsExprs, tStructTy, tCtorP, tCtorApp, tE]
        [idSEI, idSame, idAppStruct, idAppCtor, idAppProjs, idE, idCA]
        (op .eq [world, num st.U, tScope, tE, tCtorApp, tStructTy])
      return (tE, tCtorApp, tStructTy, id)
  | .natLitRefl n => do
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tLit := projOp natLitTermIdx [encodeBnum n]
      let id ← emitNatLitRefl tScope n
      return (tLit, tLit, tNat, id)
  | .natLitZero => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tZero := op .constant [encodeName Spec.natZeroName, levels []]
      let tLit0 := projOp natLitTermIdx [encodeBnum 0]
      let idInd ← emitHyp natLitNatInductApart
      let idZero ← emitNatZeroRefl tScope
      let id ← emitRule natLitZeroAxIdx
        [world, num st.U, tScope,
         encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName]
        [idInd, idZero]
        (op .eq [world, num st.U, tScope, tLit0, tZero, tNat])
      return (tLit0, tZero, tNat, id)
  | .natLitSucc k => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tSucc := op .constant [encodeName Spec.natSuccName, levels []]
      let tLitK := projOp natLitTermIdx [encodeBnum k]
      let tLitK1 := projOp natLitTermIdx [encodeBnum (k + 1)]
      let tSuccK := op .app [tSucc, tLitK]
      let idInd ← emitHyp natLitNatInductApart
      let idBSucc ← emitBSucc k
      let x := smallestFreeVarAvoid (max st.depFloor (max st.worldBound st.minFresh) + 1) [tScope]
      let idSuccRefl ← emitNatSuccRefl tScope x
      let idLitK ← emitNatLitRefl tScope k
      let idSub ← emitCoreRule .substFresh [.var x, tLitK, tNat] [] (op .subst [.var x, tLitK, tNat, tNat])
      let idSuccLit ← emitCoreRule .appEq
        [.var x, world, num st.U, tScope, tSucc, tSucc, tLitK, tLitK, tNat, tNat, tNat]
        [idSuccRefl, idLitK, idSub]
        (op .eq [world, num st.U, tScope, tSuccK, tSuccK, tNat])
      let id ← emitRule natLitSuccAxIdx
        [world, num st.U, tScope,
         encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
         encodeBnum k, encodeBnum (k + 1)]
        [idInd, idBSucc, idSuccLit]
        (op .eq [world, num st.U, tScope, tLitK1, tSuccK, tNat])
      return (tLitK1, tSuccK, tNat, id)
  | .natAddEq addN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName addN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a + b)]
      let idCert ← emitNatCertCite (.add addN)
      let idAdd ← emitBAdd a b
      let id ← emitRule natAddEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName addN,
         encodeBnum a, encodeBnum b, encodeBnum (a + b)]
        [idCert, idAdd]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natPred0 predN => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tLit0 := projOp natLitTermIdx [encodeBnum 0]
      let tl := op .app [op .constant [encodeName predN, levels []], tLit0]
      let idCert ← emitNatCertCite (.pred predN)
      let id ← emitRule natPred0AxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName predN]
        [idCert]
        (op .eq [world, num st.U, tScope, tl, tLit0, tNat])
      return (tl, tLit0, tNat, id)
  | .natPredSucc predN k => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .constant [encodeName predN, levels []],
        projOp natLitTermIdx [encodeBnum (k + 1)]]
      let tr := projOp natLitTermIdx [encodeBnum k]
      let idCert ← emitNatCertCite (.pred predN)
      let idSucc ← emitBSucc k
      let id ← emitRule natPredSuccAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName predN,
         encodeBnum k, encodeBnum (k + 1)]
        [idCert, idSucc]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natSubEq subN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName subN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let idCert ← emitNatCertCite (.sub subN)
      if b ≤ a then
        let c := a - b
        let tr := projOp natLitTermIdx [encodeBnum c]
        let idAdd ← emitBAdd b c
        let id ← emitRule natSubGeEqAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName subN,
           encodeBnum a, encodeBnum b, encodeBnum c]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tNat])
        return (tl, tr, tNat, id)
      else
        let d := b - a
        let tr := projOp natLitTermIdx [encodeBnum 0]
        let idAdd ← emitBAdd a d
        let id ← emitRule natSubLtEqAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName subN,
           encodeBnum a, encodeBnum b, encodeBnum d]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tNat])
        return (tl, tr, tNat, id)
  | .natMulEq mulN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName mulN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a * b)]
      let idCert ← emitNatCertCite (.mul mulN)
      let idMul ← emitBMul a b
      let id ← emitRule natMulEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName mulN,
         encodeBnum a, encodeBnum b, encodeBnum (a * b)]
        [idCert, idMul]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natPowEq powN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName powN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a ^ b)]
      let idCert ← emitNatCertCite (.pow powN)
      let idPow ← emitBPow a b
      let id ← emitRule natPowEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName powN,
         encodeBnum a, encodeBnum b, encodeBnum (a ^ b)]
        [idCert, idPow]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natShlEq shlN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName shlN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a <<< b)]
      let idCert ← emitNatCertCite (.shl shlN)
      let idShl ← emitBShl a b
      let id ← emitRule natShlEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName shlN,
         encodeBnum a, encodeBnum b, encodeBnum (a <<< b)]
        [idCert, idShl]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natBeqEq beqN boolN trueN falseN a b => do
      let st ← get
      let tBool := op .constant [encodeName boolN, levels []]
      let tl := op .app [op .app [op .constant [encodeName beqN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let idCert ← emitNatCertCite (.beq beqN boolN trueN falseN)
      if a == b then
        let tr := op .constant [encodeName trueN, levels []]
        let id ← emitRule natBeqEqAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName beqN,
           encodeName boolN, encodeName trueN, encodeName falseN, encodeBnum a]
          [idCert]
          (op .eq [world, num st.U, tScope, tl, tr, tBool])
        return (tl, tr, tBool, id)
      else if a < b then
        let d := b - a
        let tr := op .constant [encodeName falseN, levels []]
        let idAdd ← emitBAdd a d
        let id ← emitRule natBeqLtAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName beqN,
           encodeName boolN, encodeName trueN, encodeName falseN,
           encodeBnum a, encodeBnum b, encodePos d]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tBool])
        return (tl, tr, tBool, id)
      else
        let d := a - b
        let tr := op .constant [encodeName falseN, levels []]
        let idAdd ← emitBAdd b d
        let id ← emitRule natBeqGtAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName beqN,
           encodeName boolN, encodeName trueN, encodeName falseN,
           encodeBnum a, encodeBnum b, encodePos d]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tBool])
        return (tl, tr, tBool, id)
  | .natBleEq bleN boolN trueN falseN a b => do
      let st ← get
      let tBool := op .constant [encodeName boolN, levels []]
      let tl := op .app [op .app [op .constant [encodeName bleN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let idCert ← emitNatCertCite (.ble bleN boolN trueN falseN)
      if a ≤ b then
        let d := b - a
        let tr := op .constant [encodeName trueN, levels []]
        let idAdd ← emitBAdd a d
        let id ← emitRule natBleLeAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName bleN,
           encodeName boolN, encodeName trueN, encodeName falseN,
           encodeBnum a, encodeBnum b, encodeBnum d]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tBool])
        return (tl, tr, tBool, id)
      else
        let d := a - b
        let tr := op .constant [encodeName falseN, levels []]
        let idAdd ← emitBAdd b d
        let id ← emitRule natBleGtAxIdx
          [world, num st.U, tScope, encodeName Spec.natName, encodeName bleN,
           encodeName boolN, encodeName trueN, encodeName falseN,
           encodeBnum a, encodeBnum b, encodePos d]
          [idCert, idAdd]
          (op .eq [world, num st.U, tScope, tl, tr, tBool])
        return (tl, tr, tBool, id)
  | .strLitRefl s => do
      let st ← get
      let idCert ← emitStrCertCite
      let (tCs, idV) ← emitValidCPs s.toList
      let tLit := projOp strLitTermIdx [tCs]
      let tStr := op .constant [encodeName Spec.stringName, levels []]
      let concl := op .eq [world, num st.U, tScope, tLit, tLit, tStr]
      let id ← emitRule strLitReflAxIdx
        [world, num st.U, tScope,
         encodeName Spec.stringName, encodeName Spec.stringOfListName,
         encodeName Spec.charName, encodeName Spec.charOfNatName,
         encodeName Spec.listName, encodeName Spec.listNilName, encodeName Spec.listConsName,
         tCs]
        [idCert, idV] concl
      return (tLit, tLit, tStr, id)
  | .strLitExpand s => do
      let st ← get
      let idCert ← emitStrCertCite
      let (tCs, tCl, idCl) ← emitCharListOf s.toList
      let tLit := projOp strLitTermIdx [tCs]
      let tStr := op .constant [encodeName Spec.stringName, levels []]
      let tExp := op .app [op .constant [encodeName Spec.stringOfListName, levels []], tCl]
      let concl := op .eq [world, num st.U, tScope, tLit, tExp, tStr]
      let id ← emitRule strLitExpandAxIdx
        [world, num st.U, tScope,
         encodeName Spec.stringName, encodeName Spec.stringOfListName,
         encodeName Spec.charName, encodeName Spec.charOfNatName,
         encodeName Spec.listName, encodeName Spec.listNilName, encodeName Spec.listConsName,
         tCs, tCl]
        [idCert, idCl] concl
      return (tLit, tExp, tStr, id)
  | .strLitExpandDirect strU strTy s dExp => do
      let st ← get
      let some tStrTy := projExprApartWith st.natMode strTy
        | throw "emitDeriv: strLitExpandDirect failed to encode String type"
      let idNames ← emitStrNamesFixed
      let idHasStr ← emitHyp (op .has [world, encodeName Spec.stringName, num strU, tStrTy])
      let (tCs, tCl, idCl) ← emitCharListOf s.toList
      let tLit := projOp strLitTermIdx [tCs]
      let tStr := op .constant [encodeName Spec.stringName, levels []]
      let tExp := op .app [op .constant [encodeName Spec.stringOfListName, levels []], tCl]
      let (tl0, tr0, tA0, id0) ← emitDeriv scope tScope Γ dExp
      let idExp ← emitAlignEq tScope tl0 tr0 tA0 tExp tExp tStr id0
      let concl := op .eq [world, num st.U, tScope, tLit, tExp, tStr]
      let id ← emitRule strLitExpandDirectAxIdx
        [world, num st.U, tScope, num strU, tStrTy,
         encodeName Spec.stringName, encodeName Spec.stringOfListName,
         encodeName Spec.charName, encodeName Spec.charOfNatName,
         encodeName Spec.listName, encodeName Spec.listNilName, encodeName Spec.listConsName,
         tCs, tCl]
        [idNames, idHasStr, idCl, idExp] concl
      return (tLit, tExp, tStr, id)
  | .natDivEq divN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName divN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a / b)]
      let idCert ← emitNatCertCite (.div divN)
      let idDM ← emitBDivMod a b
      let id ← emitRule natDivEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName divN,
         encodeBnum a, encodeBnum b, encodeBnum (a / b), encodeBnum (a % b)]
        [idCert, idDM]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natModEq modN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName modN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (a % b)]
      let idCert ← emitNatCertCite (.mod modN)
      let idDM ← emitBDivMod a b
      let id ← emitRule natModEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName modN,
         encodeBnum a, encodeBnum b, encodeBnum (a / b), encodeBnum (a % b)]
        [idCert, idDM]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natGcdEq gcdN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName gcdN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (Nat.gcd a b)]
      let idCert ← emitNatCertCite (.gcd gcdN)
      let idG ← emitBGcd a b
      let id ← emitRule natGcdEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName gcdN,
         encodeBnum a, encodeBnum b, encodeBnum (Nat.gcd a b)]
        [idCert, idG]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natLog2Eq log2N a => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .constant [encodeName log2N, levels []],
        projOp natLitTermIdx [encodeBnum a]]
      let tr := projOp natLitTermIdx [encodeBnum a.log2]
      let idCert ← emitNatCertCite (.log2 log2N)
      let idL ← emitBLog2 a
      let id ← emitRule natLog2EqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName log2N,
         encodeBnum a, encodeBnum a.log2]
        [idCert, idL]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natLandEq opN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName opN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (Nat.land a b)]
      let idCert ← emitNatCertCite (.land opN)
      let idBw ← emitBBitwise false false true a b
      let id ← emitRule natLandEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName opN,
         encodeBnum a, encodeBnum b, encodeBnum (Nat.land a b)]
        [idCert, idBw]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natLorEq opN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName opN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (Nat.lor a b)]
      let idCert ← emitNatCertCite (.lor opN)
      let idBw ← emitBBitwise true true true a b
      let id ← emitRule natLorEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName opN,
         encodeBnum a, encodeBnum b, encodeBnum (Nat.lor a b)]
        [idCert, idBw]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natXorEq opN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName opN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (Nat.xor a b)]
      let idCert ← emitNatCertCite (.xor opN)
      let idBw ← emitBBitwise true true false a b
      let id ← emitRule natXorEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName opN,
         encodeBnum a, encodeBnum b, encodeBnum (Nat.xor a b)]
        [idCert, idBw]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  | .natShrEq shrN a b => do
      let st ← get
      let tNat := op .constant [encodeName Spec.natName, levels []]
      let tl := op .app [op .app [op .constant [encodeName shrN, levels []],
        projOp natLitTermIdx [encodeBnum a]], projOp natLitTermIdx [encodeBnum b]]
      let tr := projOp natLitTermIdx [encodeBnum (Nat.shiftRight a b)]
      let idCert ← emitNatCertCite (.shr shrN)
      let idSh ← emitBShr a b
      let id ← emitRule natShrEqAxIdx
        [world, num st.U, tScope, encodeName Spec.natName, encodeName shrN,
         encodeBnum a, encodeBnum b, encodeBnum (Nat.shiftRight a b)]
        [idCert, idSh]
        (op .eq [world, num st.U, tScope, tl, tr, tNat])
      return (tl, tr, tNat, id)
  -- Variables are named, so a weakened judgment is the same terms in a larger scope.
  | .weak k d => do
      emitDeriv (scope.hide (← get).baseScope.size k) tScope (Γ.drop k) d
  | .step address d => do
      if let some s := (← get).steps[address]? then
        if let some hit ← emitLemmaCall scope tScope s.kept s.stated then
          return hit
      emitDeriv scope tScope Γ d
termination_by (sizeOf d, 0)

end

/-! ## Global dummy-variable compaction + top-level entry point -/

structure CompiledProjDAG where
  dag : WitnessDAG
  root : Nat
  numDummies : Nat

/-- Compact all dummy variables `≥ base + 1` occurring anywhere in `nodes` bijectively into
`base + 1 .. base + numDummies`, preserving every DV condition identically. -/
def compactProjDummies (base : Nat) (nodes : Array DAGNode) : Array DAGNode × Nat :=
  let floor := base + 1
  let usedSet := nodes.foldl (fun acc nd =>
    match nd with
    | .hyp _ => acc
    | .theoremApp _ args _ => args.foldl (collectVarsFrom floor) acc) (∅ : Std.HashSet Nat)
  let usedSorted := usedSet.toArray.qsort (· < ·)
  if usedSorted.isEmpty then (nodes, 0)
  else
    let renMap : Std.HashMap Nat Nat :=
      (List.range usedSorted.size).foldl (fun m i => m.insert usedSorted[i]! (floor + i)) ∅
    let f (v : Nat) : Nat := if v < floor then v else renMap.getD v v
    let nodes' := nodes.map fun
      | .hyp idx => .hyp idx
      | .theoremApp rule args children =>
          .theoremApp rule (args.map (renameVarWith f)) children
    (nodes', usedSorted.size)

def hashDAGNode (nd : DAGNode) : UInt64 :=
  match nd with
  | .hyp idx => mixHash 71 (hash idx)
  | .theoremApp rule args children =>
      let ha := args.foldl (fun acc t => mixHash acc (hashPreterm t)) 73
      let hc := children.foldl (fun acc c => mixHash acc (hash c)) 79
      mixHash (hash rule) (mixHash ha hc)

local instance : Hashable DAGNode := ⟨hashDAGNode⟩

structure LocalCompactState where
  outNodes : Array DAGNode
  memo : Std.HashMap (Nat × List (Nat × Nat)) Nat
  nodeMap : Std.HashMap DAGNode Nat := ∅
  maxUsed : Nat
  visits : Nat := 0

def applyAssocRen (floor : Nat) (ρ : List (Nat × Nat)) (v : Nat) : Nat :=
  if v < floor then v
  else match ρ.find? (fun p => p.1 == v) with
    | some (_, s) => s
    | none => v

def insertSortedPair (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: rest => if p.1 ≤ q.1 then p :: q :: rest else q :: insertSortedPair p rest

def smallestFreeSlot (floor : Nat) (used : List Nat) : Nat :=
  let rec go (fuel slot : Nat) : Nat :=
    match fuel with
    | 0 => slot
    | fuel' + 1 => if used.contains slot then go fuel' (slot + 1) else slot
  go (used.length + 1) floor

def maxLocalCompactNodes : Nat := 60000
def maxLocalCompactVisits : Nat := 150000

def checkCompactVisit (id : Nat) (ρ : List (Nat × Nat)) :
    StateT LocalCompactState (Except String) (Option Nat) :=
  fun ⟨outNodes, memo, nodeMap, maxUsed, visits⟩ => do
    if visits ≥ maxLocalCompactVisits then
      throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded (local compactor visit limit {maxLocalCompactVisits})"
    let visits := visits + 1
    if let some existing := memo[(id, ρ)]? then
      return (some existing, ⟨outNodes, memo, nodeMap, maxUsed, visits⟩)
    if outNodes.size ≥ maxLocalCompactNodes then
      throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded (local compactor node limit {maxLocalCompactNodes})"
    return (none, ⟨outNodes, memo, nodeMap, maxUsed, visits⟩)

def internCompactNode (id : Nat) (ρ : List (Nat × Nat)) (nd : DAGNode) (localMax : Nat) :
    StateT LocalCompactState (Except String) Nat :=
  fun ⟨outNodes, memo, nodeMap, maxUsed, visits⟩ => do
    let maxUsed := max maxUsed localMax
    match nodeMap[nd]? with
    | some existing =>
        let memo := memo.insert (id, ρ) existing
        return (existing, ⟨outNodes, memo, nodeMap, maxUsed, visits⟩)
    | none =>
        if outNodes.size ≥ maxLocalCompactNodes then
          throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded (local compactor node limit {maxLocalCompactNodes})"
        let nid := outNodes.size
        let outNodes := outNodes.push nd
        let nodeMap := nodeMap.insert nd nid
        let memo := memo.insert (id, ρ) nid
        return (nid, ⟨outNodes, memo, nodeMap, maxUsed, visits⟩)

def compactNodeLocal (floor maxSlot : Nat) (srcNodes : Array DAGNode) (srcConcls : Array Preterm)
    (id : Nat) (ρ : List (Nat × Nat)) : StateT LocalCompactState (Except String) Nat := do
  if let some existing ← checkCompactVisit id ρ then
    return existing
  if hlt : id < srcNodes.size then
    match srcNodes[id] with
    | .hyp idx =>
        internCompactNode id ρ (.hyp idx) 0
    | .theoremApp rule args children =>
        let argVarsSet := args.foldl (collectVarsFrom floor) (∅ : Std.HashSet Nat)
        let argVars := argVarsSet.toArray.qsort (· < ·)
        let mut ρ' := ρ
        let mut usedSlots := ρ.map Prod.snd
        let mut localMax := 0
        for v in argVars do
          if !ρ'.any (fun p => p.1 == v) then
            let s := smallestFreeSlot floor usedSlots
            if s > maxSlot then
              throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {s} needed (base={floor - 1}, rule={rule}, nArgs={argVars.size}, nRho={ρ.length})"
            ρ' := insertSortedPair (v, s) ρ'
            usedSlots := s :: usedSlots
            localMax := max localMax s
        let f := applyAssocRen floor ρ'
        let args' := args.map (renameVarWith f)
        let mut childrenNew : Array Nat := #[]
        for c in children do
          let cConcl := if hc : c < srcConcls.size then srcConcls[c] else .term 0
          let ρc := ρ'.filter (fun (v, _) => occursB v cConcl)
          let cId ←
            if _ : c < id then compactNodeLocal floor maxSlot srcNodes srcConcls c ρc
            else pure 0
          childrenNew := childrenNew.push cId
        internCompactNode id ρ (.theoremApp rule args' childrenNew.toList) localMax
  else return 0
termination_by id

/-- Mark all DAG nodes reachable from `root` in a single reverse-topological pass
(children always have indices `< id`). -/
def computeReachableDAG (nodes : Array DAGNode) (root : Nat) : Array Bool := Id.run do
  let n := nodes.size
  let mut reach : Array Bool := Array.replicate n false
  if root < n then
    reach := reach.set! root true
    for step in [:n] do
      let i := n - 1 - step
      if reach.getD i false then
        if let some (.theoremApp _ _ children) := nodes[i]? then
          for c in children do
            if c < n then
              reach := reach.set! c true
  reach

/-- Try greedy coloring via Welsh-Powell first, then Brélaz DSATUR (highest saturation degree,
optimal on chordal/SSA-like interference graphs) if Welsh-Powell exceeds `maxSlot`. -/
def colorInterferenceGraph (base maxSlot : Nat) (adj : Std.HashMap Nat (Std.HashSet Nat)) :
    Option (Std.HashMap Nat Nat × Nat) := Id.run do
  let floor := base + 1
  let vars := adj.toArray.qsort (fun p q => p.2.size > q.2.size || (p.2.size == q.2.size && p.1 < q.1))
  -- Pass 1: Welsh-Powell
  let mut color : Std.HashMap Nat Nat := ∅
  let mut maxColor : Nat := base
  let mut ok := true
  for (v, nbrs) in vars do
    let mut usedCols : Std.HashSet Nat := ∅
    for w in nbrs do
      if let some c := color[w]? then
        usedCols := usedCols.insert c
    let s := smallestFreeSlotHash floor usedCols
    if s > maxSlot then
      ok := false
      break
    color := color.insert v s
    if s > maxColor then maxColor := s
  if ok then
    return some (color, maxColor - base)
  -- Pass 2: DSATUR (pick uncolored vertex with maximum saturation degree, tie-break by degree)
  let n := vars.size
  let mut dsColor : Std.HashMap Nat Nat := ∅
  let mut satCols : Std.HashMap Nat (Std.HashSet Nat) := ∅
  let mut dsMax : Nat := base
  for _ in [:n] do
    let mut bestV : Nat := 0
    let mut bestSat : Nat := 0
    let mut bestDeg : Nat := 0
    let mut found := false
    for (v, nbrs) in vars do
      if !dsColor.contains v then
        let sDeg := (satCols.getD v ∅).size
        let d := nbrs.size
        if !found || sDeg > bestSat || (sDeg == bestSat && d > bestDeg) then
          found := true
          bestV := v
          bestSat := sDeg
          bestDeg := d
    if !found then break
    let usedCols := satCols.getD bestV ∅
    let s := smallestFreeSlotHash floor usedCols
    if s > maxSlot then
      return none
    dsColor := dsColor.insert bestV s
    if s > dsMax then dsMax := s
    for w in adj.getD bestV ∅ do
      if !dsColor.contains w then
        satCols := satCols.insert w ((satCols.getD w ∅).insert s)
  return some (dsColor, dsMax - base)

/-- O(N) Welsh-Powell + DSATUR interference-graph coloring for dummy variables `≥ base + 1` over
reachable DAG nodes. Two dummies interfere iff they occur together in the `args` of some reachable
rule application, so any proper coloring is strictly injective on every rule application's `args`
(preserving all MM0 DV constraints identically) with zero node duplication.
Returns `.error msg` immediately (by pigeonhole) if any single reachable rule application has
`base + vs.size > maxSlot`, since no slot-renaming compaction can ever fit that node. -/
def compactProjDAGColoring (base maxSlot : Nat) (nodes : Array DAGNode) (reach : Array Bool) :
    Except String (Option (Array DAGNode × Nat)) := do
  let floor := base + 1
  let mut adj : Std.HashMap Nat (Std.HashSet Nat) := ∅
  for i in [:nodes.size] do
    if reach.getD i false then
      if let some (.theoremApp rule args _) := nodes[i]? then
        let vs := (args.foldl (collectVarsFrom floor) (∅ : Std.HashSet Nat)).toArray
        if base + vs.size > maxSlot then
          throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded: {base + vs.size} needed (base={base}, rule={rule}, nArgs={vs.size})"
        for a in [:vs.size] do
          let u := vs[a]!
          let mut s := adj.getD u ∅
          for b in [:vs.size] do
            if a != b then
              s := s.insert vs[b]!
          adj := adj.insert u s
  if adj.isEmpty then
    return some (nodes, 0)
  match colorInterferenceGraph base maxSlot adj with
  | none => return none
  | some (color, numDummies) =>
      let f (v : Nat) : Nat := if v < floor then v else color.getD v v
      return some (renameDAGNodesInPlace nodes reach f, numDummies)

/-- 3-tier dummy-slot compaction:
1. Reachable bijective compaction (O(N), zero duplication) when `base + gDummies ≤ maxSlot`;
2. Reachable Welsh-Powell interference-graph coloring (O(N), zero duplication, preserves every
   node's injectivity and DV constraints); immediately rejects via pigeonhole if any single node
   exceeds `maxSlot`;
3. Top-down local slot compaction (`compactNodeLocal`) fallback only when `allowLocalFallback`
   is true and graph coloring exceeds `maxSlot`. -/
def compactProjDAGLocal (base : Nat) (srcNodes : Array DAGNode) (srcConcls : Array Preterm)
    (root : Nat) (maxSlot : Nat := ProofEncoding.maxBoundVars)
    (allowLocalFallback : Bool := true) :
    Except String (Array DAGNode × Nat × Nat) := do
  let reach := computeReachableDAG srcNodes root
  let floor := base + 1
  let mut usedSet : Std.HashSet Nat := ∅
  for i in [:srcNodes.size] do
    if reach.getD i false then
      if let some (.theoremApp _ args _) := srcNodes[i]? then
        usedSet := args.foldl (collectVarsFrom floor) usedSet
  if base + usedSet.size ≤ maxSlot then
    if usedSet.isEmpty then
      return (srcNodes, root, 0)
    else
      let usedSorted := usedSet.toArray.qsort (· < ·)
      let renMap : Std.HashMap Nat Nat :=
        (List.range usedSorted.size).foldl (fun m i => m.insert usedSorted[i]! (floor + i)) ∅
      let f (v : Nat) : Nat := if v < floor then v else renMap.getD v v
      return (renameDAGNodesInPlace srcNodes reach f, root, usedSorted.size)
  else
    match ← compactProjDAGColoring base maxSlot srcNodes reach with
    | some (cNodes, cDummies) => return (cNodes, root, cDummies)
    | none =>
        if !allowLocalFallback then
          throw s!"MMB bound-variable limit {ProofEncoding.maxBoundVars} exceeded in coloring (base={base}, maxSlot={maxSlot})"
        let (newRoot, stFinal) ← (compactNodeLocal floor maxSlot srcNodes srcConcls root []).run
          { outNodes := #[], memo := ∅, maxUsed := 0 }
        let numDummies := if stFinal.maxUsed < floor then 0 else stFinal.maxUsed - base
        return (stFinal.outNodes, newRoot, numDummies)

/-- Filter a lemma table to keep only lemmas whose `worldBound` fits within the cap
(separately capping open `k > 0` and closed `k == 0` lemmas). -/
def filterLemmaWorldBound (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (maxOpenWB maxClosedWB : Nat) (keepOpen : Bool) : Std.HashMap CanonFactKey EmittedLemma :=
  lemmaTable.fold (fun acc k lem =>
    if lem.k == 0 then
      if lem.worldBound ≤ maxClosedWB then acc.insert k lem else acc
    else if keepOpen && lem.worldBound ≤ maxOpenWB then acc.insert k lem
    else acc) ∅

/-- Return the exact `(Γ, deriv)` pairs checked by `compileNatOpCertDAG` for `cert`. -/
def natOpCertDerivScopes (cert : NatOpCert) : List (List Spec.Expr × ProjDeriv) :=
  let natE : Spec.Expr := .const Spec.natName []
  let propE : Spec.Expr := .sort .zero
  let eqScopes : List (List Spec.Expr × ProjDeriv) :=
    match cert.key, cert.certVariant, cert.extraExprs, cert.eqDerivs with
    | .pred _, _, _, [d0, d1] => [([], d0), ([natE], d1)]
    | .add _, _, _, [d0, dS] | .sub _, _, _, [d0, dS] | .mul _, _, _, [d0, dS]
    | .pow _, _, _, [d0, dS] | .shl _, _, _, [d0, dS] | .shr _, _, _, [d0, dS] =>
        [([natE], d0), ([natE, natE], dS)]
    | .beq _ _ _ _, _, _, [d00, d01, d10, d11] | .ble _ _ _ _, _, _, [d00, d01, d10, d11] =>
        [([], d00), ([natE], d01), ([natE], d10), ([natE, natE], d11)]
    | .boolCond _ _ _ _, _, _, [dT, dF, dTEq, dFEq] =>
        [([], dT), ([], dF), ([natE, natE], dTEq), ([natE, natE], dFEq)]
    | .boolBranch _ trueN falseN _ _, _, [R, _], [dT, dF, dR, dTEq, dFEq] =>
        let rTrue0 := .app (.app R (.const trueN [])) (.bvar 0)
        let rFalse0 := .app (.app R (.const falseN [])) (.bvar 0)
        let rTrue1 := .app (.app R (.const trueN [])) (.bvar 1)
        let rFalse2 := .app (.app R (.const falseN [])) (.bvar 2)
        [([], dT), ([], dF), ([], dR),
         ([.forallE rFalse2 natE, .forallE rTrue1 natE, rTrue0, propE], dTEq),
         ([.forallE rFalse2 natE, .forallE rTrue1 natE, rFalse0, propE], dFEq)]
    | .natEager _, _, _, [dEq] => [([natE], dEq)]
    | .div _, _, [R, _, ltP, _, _, _, _, _, _], [dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dEq, dGoEq] =>
        let trueN := match cert.depKeys with | [_, _, .ble _ _ t _, _] => t | _ => `Bool.true
        let zeroE := .const Spec.natZeroName []
        let succE (e : Spec.Expr) := .app (.const Spec.natSuccName []) e
        let hyTy := .app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))
        let hfTy := .app (.app ltP (.bvar 0)) (succE (.bvar 1))
        [([], dLt), ([], dLe), ([], dDLt), ([], dDLe), ([], dLS), ([], dFS), ([], dGo),
         ([natE, natE], dEq), ([hfTy, natE, natE, hyTy, natE], dGoEq)]
    | .mod _, 0, [R, _, ltP, _, _, _, _, _, _], [dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dEq, dGoEq] =>
        let trueN := match cert.depKeys with | [_, .ble _ _ t _, _] => t | _ => `Bool.true
        let zeroE := .const Spec.natZeroName []
        let succE (e : Spec.Expr) := .app (.const Spec.natSuccName []) e
        let hyTy := .app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))
        let hfTy := .app (.app ltP (.bvar 0)) (succE (.bvar 1))
        [([], dLt), ([], dLe), ([], dDLt), ([], dDLe), ([], dLS), ([], dFS), ([], dGo),
         ([natE, natE], dEq), ([hfTy, natE, natE, hyTy, natE], dGoEq)]
    | .mod _, 1, _, [dLe, dDLe, d0, dS] =>
        [([], dLe), ([], dDLe), ([natE], d0), ([natE, natE], dS)]
    | .gcd _, _, [_, _, _, ltP, _, _, _, _, _], [dLt, dEqP, dDEq, dLS, dFS, dGo, dEq, dGoEq] =>
        let succE (e : Spec.Expr) := .app (.const Spec.natSuccName []) e
        let hfTy := .app (.app ltP (.bvar 1)) (succE (.bvar 2))
        [([], dLt), ([], dEqP), ([], dDEq), ([], dLS), ([], dFS), ([], dGo),
         ([natE, natE], dEq), ([hfTy, natE, natE, natE], dGoEq)]
    | .log2 _, _, _, [dGo, dEq, d0, dS] =>
        [([], dGo), ([natE], dEq), ([natE], d0), ([natE, natE], dS)]
    | .bitwise _ boolN _ _, _, [_, _, _, _, ltP, _, _, _, _, _],
        [dLt, dEqP, dDEq, dLS, dFS, dGo, dEq, dGoEq] =>
        let boolE := .const boolN []
        let gTy := .forallE boolE (.forallE boolE boolE)
        let succE (e : Spec.Expr) := .app (.const Spec.natSuccName []) e
        let hfTy := .app (.app ltP (.bvar 1)) (succE (.bvar 2))
        [([], dLt), ([], dEqP), ([], dDEq), ([], dLS), ([], dFS), ([], dGo),
         ([natE, natE, gTy], dEq), ([hfTy, natE, natE, natE, gTy], dGoEq)]
    | .land _, _, _, [dG, dFF, dFT, dTF, dTT, dEq]
    | .lor _, _, _, [dG, dFF, dFT, dTF, dTT, dEq]
    | .xor _, _, _, [dG, dFF, dFT, dTF, dTT, dEq] =>
        [([], dG), ([], dFF), ([], dFT), ([], dTF), ([], dTT), ([natE, natE], dEq)]
    | _, _, _, _ => []
  ([], cert.dOpTy) :: eqScopes

/-- Compile a self-certified `NatOpCert` into a `0x0E` local MM0 theorem `(decl, worldBound, dag)`
proving `isNat*` / `isBool*` from `cert.worldFacts` using `mkNatAdd` .. `mkNatBle` /
`mkBoolCond` .. `mkNatShr` with internal dummy variables disjoint from all regular arguments,
citing earlier local lemmas from `lemmaTable` whenever applicable. -/
def compileNatOpCertDAG (cert : NatOpCert)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅)
    (natMode : LitMode := .compactNat maxNatLitInputDigits) (steps : StepTheorems := ∅) :
    Except String (Kernel.TheoremDecl × Nat × CompiledProjDAG × Std.HashMap Nat Nat) := do
  let depKeys := cert.depKey?.toList ++ cert.depKeys
  let depClaims := depKeys.map NatOpCertKey.claimTerm
  let allHyps := depClaims ++ cert.worldFacts
  if allHyps.length > maxDirectWorldHyps then
    throw s!"MMB proof DAG limit: nat_cert hypothesis count {allHyps.length} exceeds {maxDirectWorldHyps}"
  let extraPreterms ← cert.extraExprs.mapM fun e =>
    match projExprApartWith natMode e with
    | some t => Except.ok t
    | none => Except.error s!"compileNatOpCertDAG: failed to encode closed witness expr for '{cert.key.opName}'"
  let claim := cert.key.claimTerm
  let H_wf := allHyps.foldl (fun acc wf => max acc (maxVar wf)) 0
  let H_c := max H_wf (maxVar claim)
  let depBound := depKeys.foldl
    (fun acc k => max acc (natCertTable[k]?.map (·.worldBound) |>.getD 0)) 0
  let H_exprs := extraPreterms.foldl (fun acc t => max acc (maxVar t)) 0
  let H_base := max H_c (max depBound H_exprs)
  let decl : Kernel.TheoremDecl := ⟨pubCtx H_c, allHyps, claim⟩
  let natE : Spec.Expr := .const Spec.natName []
  let propE : Spec.Expr := .sort .zero
  let zeroE : Spec.Expr := .const Spec.natZeroName []
  let succE (e : Spec.Expr) : Spec.Expr := .app (.const Spec.natSuccName []) e
  let tEmpty := op .empty []
  let tProp := op .univ [level .zero]
  let tNat := op .constant [encodeName Spec.natName, levels []]
  let tZero := op .constant [encodeName Spec.natZeroName, levels []]
  let tSucc := op .constant [encodeName Spec.natSuccName, levels []]
  let tOne := op .app [tSucc, tZero]
  let tTwo := op .app [tSucc, tOne]
  let tLit0 := projOp natLitTermIdx [encodeBnum 0]
  let tLit1 := projOp natLitTermIdx [encodeBnum 1]
  let tLit2 := projOp natLitTermIdx [encodeBnum 2]
  let x := H_base + 1
  let y := H_base + 2
  let v0 := H_base + 1
  let v1 := H_base + 2
  let v2 := H_base + 3
  let v3 := H_base + 4
  let v4 := H_base + 5
  let v5 := H_base + 6
  let v6 := H_base + 7
  let tScopeX := op .push [tEmpty, .var x, tNat]
  let tScopeY := op .push [tEmpty, .var y, tNat]
  let tScopeXY := op .push [tScopeX, .var y, tNat]
  let scopeX : List (Nat × Preterm × Preterm) := [(x, tNat, tEmpty)]
  let scopeY : List (Nat × Preterm × Preterm) := [(y, tNat, tEmpty)]
  let scopeXY : List (Nat × Preterm × Preterm) := [(y, tNat, tScopeX), (x, tNat, tEmpty)]
  let callTab : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) :=
    if lemmaTable.isEmpty then ∅
    else (natOpCertDerivScopes cert).foldl (fun acc (Γ, d) =>
      (buildCallTable 0 Γ d lemmaTable).entries.fold (fun m k v => m.insert k v) acc) ∅
  let run : EmitM Nat := do
    let emitAndAlign (scope : List (Nat × Preterm × Preterm)) (tScope : Preterm)
        (Γ : List Spec.Expr) (d : ProjDeriv) (tL tR tA : Preterm) : EmitM Nat := do
      let (tl0, tr0, tA0, id0) ← emitDeriv { entries := scope } tScope Γ d
      emitAlignEq tScope tl0 tr0 tA0 tL tR tA id0
    let mkApp2 (f a b : Preterm) := op .app [op .app [f, a], b]
    let mkApp3 (f a b c : Preterm) := op .app [mkApp2 f a b, c]
    let mkApp4 (f a b c d : Preterm) := op .app [mkApp3 f a b c, d]
    let mkApp5 (f a b c d e : Preterm) := op .app [mkApp4 f a b c d, e]
    let mkApp6 (f a b c d e g : Preterm) := op .app [mkApp5 f a b c d e, g]
    match cert.key with
    | .add addN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: add expects 2 eqDerivs"
        let tOp := op .constant [encodeName addN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) (.var x) tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (op .app [tSucc, mkApp2 tOp (.var x) (.var y)]) tNat
        emitRule mkNatAddAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName addN]
          [idInd, idZero, idSucc, idTy, id0, idS] claim
    | .pred predN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let [d0, d1] := cert.eqDerivs | throw "compileNatOpCertDAG: pred expects 2 eqDerivs"
        let tOp := op .constant [encodeName predN, levels []]
        let tTy := op .pi [.var x, tNat, tNat]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign [] tEmpty [] d0 (op .app [tOp, tZero]) tLit0 tNat
        let id1 ← emitAndAlign scopeX tScopeX [natE] d1
          (op .app [tOp, op .app [tSucc, .var x]]) (.var x) tNat
        emitRule mkNatPredAxIdx
          [.var x, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName predN]
          [idInd, idZero, idSucc, idTy, id0, id1] claim
    | .sub subN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let some (.pred predN) := cert.depKey? | throw "compileNatOpCertDAG: sub missing pred dep"
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: sub expects 2 eqDerivs"
        let tOp := op .constant [encodeName subN, levels []]
        let tPred := op .constant [encodeName predN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]]
        let idDep ← emitNatCertCite (.pred predN)
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) (.var x) tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (op .app [tPred, mkApp2 tOp (.var x) (.var y)]) tNat
        emitRule mkNatSubAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName predN, encodeName subN]
          [idInd, idZero, idSucc, idDep, idTy, id0, idS] claim
    | .mul mulN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let some (.add addN) := cert.depKey? | throw "compileNatOpCertDAG: mul missing add dep"
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: mul expects 2 eqDerivs"
        let tOp := op .constant [encodeName mulN, levels []]
        let tAdd := op .constant [encodeName addN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]]
        let idDep ← emitNatCertCite (.add addN)
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) tLit0 tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (mkApp2 tAdd (mkApp2 tOp (.var x) (.var y)) (.var x)) tNat
        emitRule mkNatMulAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName addN, encodeName mulN]
          [idInd, idZero, idSucc, idDep, idTy, id0, idS] claim
    | .pow powN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let some (.mul mulN) := cert.depKey? | throw "compileNatOpCertDAG: pow missing mul dep"
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: pow expects 2 eqDerivs"
        let tOp := op .constant [encodeName powN, levels []]
        let tMul := op .constant [encodeName mulN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]]
        let idDep ← emitNatCertCite (.mul mulN)
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) tLit1 tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (mkApp2 tMul (mkApp2 tOp (.var x) (.var y)) (.var x)) tNat
        emitRule mkNatPowAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName mulN, encodeName powN]
          [idInd, idZero, idSucc, idDep, idTy, id0, idS] claim
    | .shl shlN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let some (.mul mulN) := cert.depKey? | throw "compileNatOpCertDAG: shl missing mul dep"
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: shl expects 2 eqDerivs"
        let tOp := op .constant [encodeName shlN, levels []]
        let tMul := op .constant [encodeName mulN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]]
        let idDep ← emitNatCertCite (.mul mulN)
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) (.var x) tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (mkApp2 tOp (mkApp2 tMul tLit2 (.var x)) (.var y)) tNat
        emitRule mkNatShlAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName mulN, encodeName shlN]
          [idInd, idZero, idSucc, idDep, idTy, id0, idS] claim
    | .beq beqN boolN trueN falseN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let [d00, d01, d10, d11] := cert.eqDerivs | throw "compileNatOpCertDAG: beq expects 4 eqDerivs"
        let tOp := op .constant [encodeName beqN, levels []]
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tBool]]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id00 ← emitAndAlign [] tEmpty [] d00 (mkApp2 tOp tZero tZero) tTrue tBool
        let id01 ← emitAndAlign scopeY tScopeY [natE] d01
          (mkApp2 tOp tZero (op .app [tSucc, .var y])) tFalse tBool
        let id10 ← emitAndAlign scopeX tScopeX [natE] d10
          (mkApp2 tOp (op .app [tSucc, .var x]) tZero) tFalse tBool
        let id11 ← emitAndAlign scopeXY tScopeXY [natE, natE] d11
          (mkApp2 tOp (op .app [tSucc, .var x]) (op .app [tSucc, .var y]))
          (mkApp2 tOp (.var x) (.var y)) tBool
        emitRule mkNatBeqAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName beqN, encodeName boolN,
           encodeName trueN, encodeName falseN]
          [idInd, idZero, idSucc, idTy, id00, id01, id10, id11] claim
    | .ble bleN boolN trueN falseN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let [d00, d01, d10, d11] := cert.eqDerivs | throw "compileNatOpCertDAG: ble expects 4 eqDerivs"
        let tOp := op .constant [encodeName bleN, levels []]
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tTy := op .pi [.var x, tNat, op .pi [.var y, tNat, tBool]]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp tTy
        let id00 ← emitAndAlign [] tEmpty [] d00 (mkApp2 tOp tZero tZero) tTrue tBool
        let id01 ← emitAndAlign scopeY tScopeY [natE] d01
          (mkApp2 tOp tZero (op .app [tSucc, .var y])) tTrue tBool
        let id10 ← emitAndAlign scopeX tScopeX [natE] d10
          (mkApp2 tOp (op .app [tSucc, .var x]) tZero) tFalse tBool
        let id11 ← emitAndAlign scopeXY tScopeXY [natE, natE] d11
          (mkApp2 tOp (op .app [tSucc, .var x]) (op .app [tSucc, .var y]))
          (mkApp2 tOp (.var x) (.var y)) tBool
        emitRule mkNatBleAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName bleN, encodeName boolN,
           encodeName trueN, encodeName falseN]
          [idInd, idZero, idSucc, idTy, id00, id01, id10, id11] claim
    | .boolCond boolN trueN falseN tCond => do
        let [dT, dF, dTEq, dFEq] := cert.eqDerivs | throw "compileNatOpCertDAG: boolCond expects 4 eqDerivs"
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let vx := v0; let vy := v1; let vz := v2
        let tCondTy := op .pi [.var vx, tBool, op .pi [.var vy, tNat, op .pi [.var vz, tNat, tNat]]]
        let idT ← emitAndAlign [] tEmpty [] dT tTrue tTrue tBool
        let idF ← emitAndAlign [] tEmpty [] dF tFalse tFalse tBool
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tCond tCond tCondTy
        let idTEq ← emitAndAlign scopeXY tScopeXY [natE, natE] dTEq
          (mkApp3 tCond tTrue (.var vx) (.var vy)) (.var vx) tNat
        let idFEq ← emitAndAlign scopeXY tScopeXY [natE, natE] dFEq
          (mkApp3 tCond tFalse (.var vx) (.var vy)) (.var vy) tNat
        emitRule mkBoolCondAxIdx
          [.var vx, .var vy, .var vz, world, encodeName Spec.natName,
           encodeName boolN, encodeName trueN, encodeName falseN, tCond]
          [idT, idF, idTy, idTEq, idFEq] claim
    | .boolBranch boolN trueN falseN tR tBr => do
        let [R, _] := cert.extraExprs | throw "compileNatOpCertDAG: boolBranch expects 2 extraExprs"
        let [dT, dF, dRTy, dTEq, dFEq] := cert.eqDerivs | throw "compileNatOpCertDAG: boolBranch expects 5 eqDerivs"
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let vP := v0; let vb := v1; let vr := v2; let vt := v3; let ve := v4; let vu := v5
        let tRTy := op .pi [.var vb, tBool, op .pi [.var vP, tProp, tProp]]
        let tRTrueP := mkApp2 tR tTrue (.var vP)
        let tRFalseP := mkApp2 tR tFalse (.var vP)
        let tBranchT := op .pi [.var vu, tRTrueP, tNat]
        let tBranchE := op .pi [.var vu, tRFalseP, tNat]
        let tBrTy := op .pi [.var vP, tProp, op .pi [.var vb, tBool,
          op .pi [.var vr, mkApp2 tR (.var vb) (.var vP),
            op .pi [.var vt, tBranchT, op .pi [.var ve, tBranchE, tNat]]]]]
        let idT ← emitAndAlign [] tEmpty [] dT tTrue tTrue tBool
        let idF ← emitAndAlign [] tEmpty [] dF tFalse tFalse tBool
        let idR ← emitAndAlign [] tEmpty [] dRTy tR tR tRTy
        let idBr ← emitAndAlign [] tEmpty [] cert.dOpTy tBr tBr tBrTy
        let tScP := op .push [tEmpty, .var vP, tProp]
        let tScRT := op .push [tScP, .var vr, tRTrueP]
        let tScTT := op .push [tScRT, .var vt, tBranchT]
        let tScET := op .push [tScTT, .var ve, tBranchE]
        let scT : List (Nat × Preterm × Preterm) :=
          [(ve, tBranchE, tScTT), (vt, tBranchT, tScRT), (vr, tRTrueP, tScP), (vP, tProp, tEmpty)]
        let tScRF := op .push [tScP, .var vr, tRFalseP]
        let tScTF := op .push [tScRF, .var vt, tBranchT]
        let tScEF := op .push [tScTF, .var ve, tBranchE]
        let scF : List (Nat × Preterm × Preterm) :=
          [(ve, tBranchE, tScTF), (vt, tBranchT, tScRF), (vr, tRFalseP, tScP), (vP, tProp, tEmpty)]
        let rTrue0 := .app (.app R (.const trueN [])) (.bvar 0)
        let rFalse0 := .app (.app R (.const falseN [])) (.bvar 0)
        let rTrue1 := .app (.app R (.const trueN [])) (.bvar 1)
        let rFalse2 := .app (.app R (.const falseN [])) (.bvar 2)
        let ΓT : List Spec.Expr := [.forallE rFalse2 natE, .forallE rTrue1 natE, rTrue0, propE]
        let ΓF : List Spec.Expr := [.forallE rFalse2 natE, .forallE rTrue1 natE, rFalse0, propE]
        let idTEq ← emitAndAlign scT tScET ΓT dTEq
          (mkApp5 tBr (.var vP) tTrue (.var vr) (.var vt) (.var ve)) (op .app [.var vt, .var vr]) tNat
        let idFEq ← emitAndAlign scF tScEF ΓF dFEq
          (mkApp5 tBr (.var vP) tFalse (.var vr) (.var vt) (.var ve)) (op .app [.var ve, .var vr]) tNat
        emitRule mkBoolBranchAxIdx
          [.var vP, .var vb, .var vr, .var vt, .var ve, .var vu,
           world, encodeName Spec.natName, encodeName boolN, encodeName trueN, encodeName falseN, tR, tBr]
          [idT, idF, idR, idBr, idTEq, idFEq] claim
    | .natEager tEager => do
        let [dEq] := cert.eqDerivs | throw "compileNatOpCertDAG: natEager expects 1 eqDeriv"
        let tTy := op .pi [.var x, tNat, tNat]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tEager tEager tTy
        if cert.certVariant == 0 then
          let idInd ← emitHyp natLitNatInductApart
          let idZero ← emitNatZeroRefl tEmpty
          let idSucc ← emitNatSuccRefl tEmpty x
          let idEq ← emitAndAlign scopeX tScopeX [natE] dEq (op .app [tEager, .var x]) (.var x) tNat
          emitRule mkNatEagerIdAxIdx
            [.var x, world, encodeName Spec.natName, encodeName Spec.natZeroName,
             encodeName Spec.natSuccName, tEager]
            [idInd, idZero, idSucc, idTy, idEq] claim
        else
          let [kBeq@(.beq beqN boolN trueN falseN), kCond@(.boolCond _ _ _ tCond)] := cert.depKeys
            | throw "compileNatOpCertDAG: natEagerBeq expects [beq, boolCond] deps"
          let idBeq ← emitNatCertCite kBeq
          let idCond ← emitNatCertCite kCond
          let tBeq := op .constant [encodeName beqN, levels []]
          let idEq ← emitAndAlign scopeX tScopeX [natE] dEq
            (op .app [tEager, .var x]) (mkApp3 tCond (mkApp2 tBeq (.var x) (.var x)) (.var x) (.var x)) tNat
          emitRule mkNatEagerBeqAxIdx
            [.var x, world, encodeName Spec.natName, encodeName beqN,
             encodeName boolN, encodeName trueN, encodeName falseN, tCond, tEager]
            [idBeq, idCond, idTy, idEq] claim
    | .div divN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let vy := v0; let vhy := v1; let vf := v2; let vx := v3; let vhf := v4; let vh := v5
        let idSucc ← emitNatSuccRefl tEmpty vx
        let [kAdd@(.add addN), kSub@(.sub subN), kBle@(.ble bleN boolN trueN falseN),
             kBr@(.boolBranch _ _ _ _ _)] := cert.depKeys
          | throw "compileNatOpCertDAG: div expects [add, sub, ble, boolBranch] deps"
        let [tR, tBr, tLtP, tLeP, tDecLtR, tDecLeR, tLtSucc, tFuelStep, tGo] := extraPreterms
          | throw "compileNatOpCertDAG: div expects 9 extraExprs"
        let [R, _, ltP, _, _, _, _, _, _] := cert.extraExprs
          | throw "compileNatOpCertDAG: div expects 9 extraExprs"
        let [dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dDivEq, dGoEq] := cert.eqDerivs
          | throw "compileNatOpCertDAG: div expects 9 eqDerivs"
        let idAdd ← emitNatCertCite kAdd
        let idSub ← emitNatCertCite kSub
        let idBle ← emitNatCertCite kBle
        let idBr ← emitNatCertCite kBr
        let tAdd := op .constant [encodeName addN, levels []]
        let tSub := op .constant [encodeName subN, levels []]
        let tBle := op .constant [encodeName bleN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tDiv := op .constant [encodeName divN, levels []]
        let tRelTy := op .pi [.var vx, tNat, op .pi [.var vy, tNat, tProp]]
        let idLt ← emitAndAlign [] tEmpty [] dLt tLtP tLtP tRelTy
        let idLe ← emitAndAlign [] tEmpty [] dLe tLeP tLeP tRelTy
        let idDLt ← emitAndAlign [] tEmpty [] dDLt tDecLtR tDecLtR
          (op .pi [.var vy, tNat, mkApp2 tR (mkApp2 tBle tOne (.var vy)) (mkApp2 tLtP tZero (.var vy))])
        let idDLe ← emitAndAlign [] tEmpty [] dDLe tDecLeR tDecLeR
          (op .pi [.var vy, tNat, op .pi [.var vx, tNat, mkApp2 tR (mkApp2 tBle (.var vy) (.var vx)) (mkApp2 tLeP (.var vy) (.var vx))]])
        let idLS ← emitAndAlign [] tEmpty [] dLS tLtSucc tLtSucc
          (op .pi [.var vx, tNat, mkApp2 tLtP (.var vx) (op .app [tSucc, .var vx])])
        let tHyTy := mkApp2 tR tTrue (mkApp2 tLtP tZero (.var vy))
        let tHfTy := mkApp2 tLtP (.var vx) (op .app [tSucc, .var vf])
        let tHTy := mkApp2 tR tTrue (mkApp2 tLeP (.var vy) (.var vx))
        let idFS ← emitAndAlign [] tEmpty [] dFS tFuelStep tFuelStep
          (op .pi [.var vy, tNat, op .pi [.var vhy, tHyTy, op .pi [.var vf, tNat,
            op .pi [.var vx, tNat, op .pi [.var vhf, tHfTy, op .pi [.var vh, tHTy,
              mkApp2 tLtP (mkApp2 tSub (.var vx) (.var vy)) (.var vf)]]]]]])
        let idGo ← emitAndAlign [] tEmpty [] dGo tGo tGo
          (op .pi [.var vy, tNat, op .pi [.var vhy, tHyTy, op .pi [.var vf, tNat,
            op .pi [.var vx, tNat, op .pi [.var vhf, mkApp2 tLtP (.var vx) (.var vf), tNat]]]]])
        let idDiv ← emitAndAlign [] tEmpty [] cert.dOpTy tDiv tDiv
          (op .pi [.var vx, tNat, op .pi [.var vy, tNat, tNat]])
        let tSc1 := op .push [tEmpty, .var vx, tNat]
        let tSc2 := op .push [tSc1, .var vy, tNat]
        let scXY : List (Nat × Preterm × Preterm) := [(vy, tNat, tSc1), (vx, tNat, tEmpty)]
        let idDivEq ← emitAndAlign scXY tSc2 [natE, natE] dDivEq
          (mkApp2 tDiv (.var vx) (.var vy))
          (mkApp5 tBr (mkApp2 tLtP tZero (.var vy)) (mkApp2 tBle tOne (.var vy)) (op .app [tDecLtR, .var vy])
            (op .lam [.var vhy, tHyTy, mkApp5 tGo (.var vy) (.var vhy) (op .app [tSucc, .var vx]) (.var vx) (op .app [tLtSucc, .var vx])])
            (op .lam [.var vhy, mkApp2 tR tFalse (mkApp2 tLtP tZero (.var vy)), tZero]))
          tNat
        let tScY := op .push [tEmpty, .var vy, tNat]
        let tScHy := op .push [tScY, .var vhy, tHyTy]
        let tScF := op .push [tScHy, .var vf, tNat]
        let tScX := op .push [tScF, .var vx, tNat]
        let tScHf := op .push [tScX, .var vhf, tHfTy]
        let scGo : List (Nat × Preterm × Preterm) :=
          [(vhf, tHfTy, tScX), (vx, tNat, tScF), (vf, tNat, tScHy), (vhy, tHyTy, tScY), (vy, tNat, tEmpty)]
        let hyTyS := .app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))
        let hfTyS := .app (.app ltP (.bvar 0)) (succE (.bvar 1))
        let idGoEq ← emitAndAlign scGo tScHf [hfTyS, natE, natE, hyTyS, natE] dGoEq
          (mkApp5 tGo (.var vy) (.var vhy) (op .app [tSucc, .var vf]) (.var vx) (.var vhf))
          (mkApp5 tBr (mkApp2 tLeP (.var vy) (.var vx)) (mkApp2 tBle (.var vy) (.var vx)) (mkApp2 tDecLeR (.var vy) (.var vx))
            (op .lam [.var vh, tHTy,
              mkApp2 tAdd (mkApp5 tGo (.var vy) (.var vhy) (.var vf) (mkApp2 tSub (.var vx) (.var vy))
                (mkApp6 tFuelStep (.var vy) (.var vhy) (.var vf) (.var vx) (.var vhf) (.var vh))) tOne])
            (op .lam [.var vh, mkApp2 tR tFalse (mkApp2 tLeP (.var vy) (.var vx)), tZero]))
          tNat
        emitRule mkNatDivAxIdx
          [.var vy, .var vhy, .var vf, .var vx, .var vhf, .var vh,
           world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
           encodeName addN, encodeName subN, encodeName bleN,
           encodeName boolN, encodeName trueN, encodeName falseN, encodeName divN,
           tR, tBr, tLtP, tLeP, tDecLtR, tDecLeR, tLtSucc, tFuelStep, tGo]
          [idInd, idZero, idSucc, idAdd, idSub, idBle, idBr,
           idLt, idLe, idDLt, idDLe, idLS, idFS, idGo, idDiv, idDivEq, idGoEq] claim
    | .mod modN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        if cert.certVariant == 0 then
          let vy := v0; let vhy := v1; let vf := v2; let vx := v3; let vhf := v4; let vh := v5
          let idSucc ← emitNatSuccRefl tEmpty vx
          let [kSub@(.sub subN), kBle@(.ble bleN boolN trueN falseN),
               kBr@(.boolBranch _ _ _ _ _)] := cert.depKeys
            | throw "compileNatOpCertDAG: modCore expects [sub, ble, boolBranch] deps"
          let [tR, tBr, tLtP, tLeP, tDecLtR, tDecLeR, tLtSucc, tFuelStep, tGo] := extraPreterms
            | throw "compileNatOpCertDAG: modCore expects 9 extraExprs"
          let [R, _, ltP, _, _, _, _, _, _] := cert.extraExprs
            | throw "compileNatOpCertDAG: modCore expects 9 extraExprs"
          let [dLt, dLe, dDLt, dDLe, dLS, dFS, dGo, dModEq, dGoEq] := cert.eqDerivs
            | throw "compileNatOpCertDAG: modCore expects 9 eqDerivs"
          let idSub ← emitNatCertCite kSub
          let idBle ← emitNatCertCite kBle
          let idBr ← emitNatCertCite kBr
          let tSub := op .constant [encodeName subN, levels []]
          let tBle := op .constant [encodeName bleN, levels []]
          let tTrue := op .constant [encodeName trueN, levels []]
          let tFalse := op .constant [encodeName falseN, levels []]
          let tMod := op .constant [encodeName modN, levels []]
          let tRelTy := op .pi [.var vx, tNat, op .pi [.var vy, tNat, tProp]]
          let idLt ← emitAndAlign [] tEmpty [] dLt tLtP tLtP tRelTy
          let idLe ← emitAndAlign [] tEmpty [] dLe tLeP tLeP tRelTy
          let idDLt ← emitAndAlign [] tEmpty [] dDLt tDecLtR tDecLtR
            (op .pi [.var vy, tNat, mkApp2 tR (mkApp2 tBle tOne (.var vy)) (mkApp2 tLtP tZero (.var vy))])
          let idDLe ← emitAndAlign [] tEmpty [] dDLe tDecLeR tDecLeR
            (op .pi [.var vy, tNat, op .pi [.var vx, tNat, mkApp2 tR (mkApp2 tBle (.var vy) (.var vx)) (mkApp2 tLeP (.var vy) (.var vx))]])
          let idLS ← emitAndAlign [] tEmpty [] dLS tLtSucc tLtSucc
            (op .pi [.var vx, tNat, mkApp2 tLtP (.var vx) (op .app [tSucc, .var vx])])
          let tHyTy := mkApp2 tR tTrue (mkApp2 tLtP tZero (.var vy))
          let tHfTy := mkApp2 tLtP (.var vx) (op .app [tSucc, .var vf])
          let tHTy := mkApp2 tR tTrue (mkApp2 tLeP (.var vy) (.var vx))
          let idFS ← emitAndAlign [] tEmpty [] dFS tFuelStep tFuelStep
            (op .pi [.var vy, tNat, op .pi [.var vhy, tHyTy, op .pi [.var vf, tNat,
              op .pi [.var vx, tNat, op .pi [.var vhf, tHfTy, op .pi [.var vh, tHTy,
                mkApp2 tLtP (mkApp2 tSub (.var vx) (.var vy)) (.var vf)]]]]]])
          let idGo ← emitAndAlign [] tEmpty [] dGo tGo tGo
            (op .pi [.var vy, tNat, op .pi [.var vhy, tHyTy, op .pi [.var vf, tNat,
              op .pi [.var vx, tNat, op .pi [.var vhf, mkApp2 tLtP (.var vx) (.var vf), tNat]]]]])
          let idMod ← emitAndAlign [] tEmpty [] cert.dOpTy tMod tMod
            (op .pi [.var vx, tNat, op .pi [.var vy, tNat, tNat]])
          let tSc1 := op .push [tEmpty, .var vx, tNat]
          let tSc2 := op .push [tSc1, .var vy, tNat]
          let scXY : List (Nat × Preterm × Preterm) := [(vy, tNat, tSc1), (vx, tNat, tEmpty)]
          let idModEq ← emitAndAlign scXY tSc2 [natE, natE] dModEq
            (mkApp2 tMod (.var vx) (.var vy))
            (mkApp5 tBr (mkApp2 tLtP tZero (.var vy)) (mkApp2 tBle tOne (.var vy)) (op .app [tDecLtR, .var vy])
              (op .lam [.var vhy, tHyTy, mkApp5 tGo (.var vy) (.var vhy) (op .app [tSucc, .var vx]) (.var vx) (op .app [tLtSucc, .var vx])])
              (op .lam [.var vhy, mkApp2 tR tFalse (mkApp2 tLtP tZero (.var vy)), .var vx]))
            tNat
          let tScY := op .push [tEmpty, .var vy, tNat]
          let tScHy := op .push [tScY, .var vhy, tHyTy]
          let tScF := op .push [tScHy, .var vf, tNat]
          let tScX := op .push [tScF, .var vx, tNat]
          let tScHf := op .push [tScX, .var vhf, tHfTy]
          let scGo : List (Nat × Preterm × Preterm) :=
            [(vhf, tHfTy, tScX), (vx, tNat, tScF), (vf, tNat, tScHy), (vhy, tHyTy, tScY), (vy, tNat, tEmpty)]
          let hyTyS := .app (.app R (.const trueN [])) (.app (.app ltP zeroE) (.bvar 0))
          let hfTyS := .app (.app ltP (.bvar 0)) (succE (.bvar 1))
          let idGoEq ← emitAndAlign scGo tScHf [hfTyS, natE, natE, hyTyS, natE] dGoEq
            (mkApp5 tGo (.var vy) (.var vhy) (op .app [tSucc, .var vf]) (.var vx) (.var vhf))
            (mkApp5 tBr (mkApp2 tLeP (.var vy) (.var vx)) (mkApp2 tBle (.var vy) (.var vx)) (mkApp2 tDecLeR (.var vy) (.var vx))
              (op .lam [.var vh, tHTy,
                mkApp5 tGo (.var vy) (.var vhy) (.var vf) (mkApp2 tSub (.var vx) (.var vy))
                  (mkApp6 tFuelStep (.var vy) (.var vhy) (.var vf) (.var vx) (.var vhf) (.var vh))])
              (op .lam [.var vh, mkApp2 tR tFalse (mkApp2 tLeP (.var vy) (.var vx)), .var vx]))
            tNat
          emitRule mkNatModCoreAxIdx
            [.var vy, .var vhy, .var vf, .var vx, .var vhf, .var vh,
             world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
             encodeName subN, encodeName bleN,
             encodeName boolN, encodeName trueN, encodeName falseN, encodeName modN,
             tR, tBr, tLtP, tLeP, tDecLtR, tDecLeR, tLtSucc, tFuelStep, tGo]
            [idInd, idZero, idSucc, idSub, idBle, idBr,
             idLt, idLe, idDLt, idDLe, idLS, idFS, idGo, idMod, idModEq, idGoEq] claim
        else
          let vx := v0; let vy := v1; let vh := v2
          let idSucc ← emitNatSuccRefl tEmpty vx
          let [kBle@(.ble bleN boolN trueN falseN), kBr@(.boolBranch _ _ _ _ _),
               kCore@(.mod modCoreN)] := cert.depKeys
            | throw "compileNatOpCertDAG: modWrap expects [ble, boolBranch, modCore] deps"
          let [tR, tBr, tLeP, tDecLeR] := extraPreterms
            | throw "compileNatOpCertDAG: modWrap expects 4 extraExprs"
          let [dLe, dDLe, dMod0, dModS] := cert.eqDerivs
            | throw "compileNatOpCertDAG: modWrap expects 4 eqDerivs"
          let idBle ← emitNatCertCite kBle
          let idBr ← emitNatCertCite kBr
          let idCore ← emitNatCertCite kCore
          let tBle := op .constant [encodeName bleN, levels []]
          let tTrue := op .constant [encodeName trueN, levels []]
          let tFalse := op .constant [encodeName falseN, levels []]
          let tCore := op .constant [encodeName modCoreN, levels []]
          let tMod := op .constant [encodeName modN, levels []]
          let idLe ← emitAndAlign [] tEmpty [] dLe tLeP tLeP
            (op .pi [.var vx, tNat, op .pi [.var vy, tNat, tProp]])
          let idDLe ← emitAndAlign [] tEmpty [] dDLe tDecLeR tDecLeR
            (op .pi [.var vy, tNat, op .pi [.var vx, tNat, mkApp2 tR (mkApp2 tBle (.var vy) (.var vx)) (mkApp2 tLeP (.var vy) (.var vx))]])
          let idMod ← emitAndAlign [] tEmpty [] cert.dOpTy tMod tMod
            (op .pi [.var vx, tNat, op .pi [.var vy, tNat, tNat]])
          let id0 ← emitAndAlign scopeY tScopeY [natE] dMod0
            (mkApp2 tMod tZero (.var vy)) tZero tNat
          let tSx := op .app [tSucc, .var vx]
          let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dModS
            (mkApp2 tMod tSx (.var vy))
            (mkApp5 tBr (mkApp2 tLeP (.var vy) tSx) (mkApp2 tBle (.var vy) tSx) (mkApp2 tDecLeR (.var vy) tSx)
              (op .lam [.var vh, mkApp2 tR tTrue (mkApp2 tLeP (.var vy) tSx), mkApp2 tCore tSx (.var vy)])
              (op .lam [.var vh, mkApp2 tR tFalse (mkApp2 tLeP (.var vy) tSx), tSx]))
            tNat
          emitRule mkNatModWrapAxIdx
            [.var vx, .var vy, .var vh,
             world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
             encodeName bleN, encodeName boolN, encodeName trueN, encodeName falseN,
             encodeName modCoreN, encodeName modN, tR, tBr, tLeP, tDecLeR]
            [idInd, idZero, idSucc, idBle, idBr, idCore, idLe, idDLe, idMod, id0, idS] claim
    | .gcd gcdN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let vf := v0; let vm := v1; let vn := v2; let vhf := v3; let vh := v4
        let idSucc ← emitNatSuccRefl tEmpty vm
        let [kAdd@(.add addN), kMod@(.mod modN), kBeq@(.beq beqN boolN trueN falseN),
             kBr@(.boolBranch _ _ _ _ _), kEag@(.natEager _)] := cert.depKeys
          | throw "compileNatOpCertDAG: gcd expects [add, mod, beq, boolBranch, natEager] deps"
        let [tR, tBr, tEager, tLtP, tEqP, tDecEqR, tLtSucc, tFuelStep, tGo] := extraPreterms
          | throw "compileNatOpCertDAG: gcd expects 9 extraExprs"
        let [_, _, _, ltP, _, _, _, _, _] := cert.extraExprs
          | throw "compileNatOpCertDAG: gcd expects 9 extraExprs"
        let [dLt, dEqP, dDEq, dLS, dFS, dGo, dGcdEq, dGoEq] := cert.eqDerivs
          | throw "compileNatOpCertDAG: gcd expects 8 eqDerivs"
        let idAdd ← emitNatCertCite kAdd
        let idMod ← emitNatCertCite kMod
        let idBeq ← emitNatCertCite kBeq
        let idBr ← emitNatCertCite kBr
        let idEag ← emitNatCertCite kEag
        let tAdd := op .constant [encodeName addN, levels []]
        let tMod := op .constant [encodeName modN, levels []]
        let tBeq := op .constant [encodeName beqN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tGcd := op .constant [encodeName gcdN, levels []]
        let tRelTy := op .pi [.var vm, tNat, op .pi [.var vn, tNat, tProp]]
        let idLt ← emitAndAlign [] tEmpty [] dLt tLtP tLtP tRelTy
        let idEqP ← emitAndAlign [] tEmpty [] dEqP tEqP tEqP tRelTy
        let idDEq ← emitAndAlign [] tEmpty [] dDEq tDecEqR tDecEqR
          (op .pi [.var vm, tNat, mkApp2 tR (mkApp2 tBeq (.var vm) tZero) (mkApp2 tEqP (.var vm) tZero)])
        let tFuelInit := op .app [tEager, mkApp2 tAdd (.var vm) tOne]
        let idLS ← emitAndAlign [] tEmpty [] dLS tLtSucc tLtSucc
          (op .pi [.var vm, tNat, op .pi [.var vn, tNat, mkApp2 tLtP (.var vm) tFuelInit]])
        let tHfTy := mkApp2 tLtP (.var vm) (op .app [tSucc, .var vf])
        let tHFalse := mkApp2 tR tFalse (mkApp2 tEqP (.var vm) tZero)
        let idFS ← emitAndAlign [] tEmpty [] dFS tFuelStep tFuelStep
          (op .pi [.var vf, tNat, op .pi [.var vm, tNat, op .pi [.var vn, tNat,
            op .pi [.var vhf, tHfTy, op .pi [.var vh, tHFalse,
              mkApp2 tLtP (mkApp2 tMod (.var vn) (.var vm)) (.var vf)]]]]])
        let idGo ← emitAndAlign [] tEmpty [] dGo tGo tGo
          (op .pi [.var vf, tNat, op .pi [.var vm, tNat, op .pi [.var vn, tNat,
            op .pi [.var vhf, mkApp2 tLtP (.var vm) (.var vf), tNat]]]])
        let idGcd ← emitAndAlign [] tEmpty [] cert.dOpTy tGcd tGcd
          (op .pi [.var vm, tNat, op .pi [.var vn, tNat, tNat]])
        let tScM := op .push [tEmpty, .var vm, tNat]
        let tScMN := op .push [tScM, .var vn, tNat]
        let scMN : List (Nat × Preterm × Preterm) := [(vn, tNat, tScM), (vm, tNat, tEmpty)]
        let idGcdEq ← emitAndAlign scMN tScMN [natE, natE] dGcdEq
          (mkApp2 tGcd (.var vm) (.var vn))
          (mkApp4 tGo tFuelInit (.var vm) (.var vn) (mkApp2 tLtSucc (.var vm) (.var vn)))
          tNat
        let tScF := op .push [tEmpty, .var vf, tNat]
        let tScFM := op .push [tScF, .var vm, tNat]
        let tScFMN := op .push [tScFM, .var vn, tNat]
        let tScHf := op .push [tScFMN, .var vhf, tHfTy]
        let scGo : List (Nat × Preterm × Preterm) :=
          [(vhf, tHfTy, tScFMN), (vn, tNat, tScFM), (vm, tNat, tScF), (vf, tNat, tEmpty)]
        let hfTyS := .app (.app ltP (.bvar 1)) (succE (.bvar 2))
        let idGoEq ← emitAndAlign scGo tScHf [hfTyS, natE, natE, natE] dGoEq
          (mkApp4 tGo (op .app [tSucc, .var vf]) (.var vm) (.var vn) (.var vhf))
          (mkApp5 tBr (mkApp2 tEqP (.var vm) tZero) (mkApp2 tBeq (.var vm) tZero) (op .app [tDecEqR, .var vm])
            (op .lam [.var vh, mkApp2 tR tTrue (mkApp2 tEqP (.var vm) tZero), .var vn])
            (op .lam [.var vh, tHFalse,
              mkApp4 tGo (.var vf) (mkApp2 tMod (.var vn) (.var vm)) (.var vm)
                (mkApp5 tFuelStep (.var vf) (.var vm) (.var vn) (.var vhf) (.var vh))]))
          tNat
        emitRule mkNatGcdAxIdx
          [.var vf, .var vm, .var vn, .var vhf, .var vh,
           world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
           encodeName addN, encodeName modN, encodeName beqN,
           encodeName boolN, encodeName trueN, encodeName falseN, encodeName gcdN,
           tR, tBr, tEager, tLtP, tEqP, tDecEqR, tLtSucc, tFuelStep, tGo]
          [idInd, idZero, idSucc, idAdd, idMod, idBeq, idBr, idEag,
           idLt, idEqP, idDEq, idLS, idFS, idGo, idGcd, idGcdEq, idGoEq] claim
    | .log2 log2N => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let vf := v0; let vx := v1
        let idSucc ← emitNatSuccRefl tEmpty vx
        let [kDiv@(.div divN), kBle@(.ble bleN boolN trueN falseN),
             kCond@(.boolCond _ _ _ _)] := cert.depKeys
          | throw "compileNatOpCertDAG: log2 expects [div, ble, boolCond] deps"
        let [tCond, tGo] := extraPreterms | throw "compileNatOpCertDAG: log2 expects 2 extraExprs"
        let [dGo, dLogEq, dGo0, dGoS] := cert.eqDerivs | throw "compileNatOpCertDAG: log2 expects 4 eqDerivs"
        let idDiv ← emitNatCertCite kDiv
        let idBle ← emitNatCertCite kBle
        let idCond ← emitNatCertCite kCond
        let tDiv := op .constant [encodeName divN, levels []]
        let tBle := op .constant [encodeName bleN, levels []]
        let tLog := op .constant [encodeName log2N, levels []]
        let idGo ← emitAndAlign [] tEmpty [] dGo tGo tGo
          (op .pi [.var vf, tNat, op .pi [.var vx, tNat, tNat]])
        let idLog ← emitAndAlign [] tEmpty [] cert.dOpTy tLog tLog (op .pi [.var vx, tNat, tNat])
        let tScX := op .push [tEmpty, .var vx, tNat]
        let scX : List (Nat × Preterm × Preterm) := [(vx, tNat, tEmpty)]
        let idLogEq ← emitAndAlign scX tScX [natE] dLogEq
          (op .app [tLog, .var vx]) (mkApp2 tGo (.var vx) (.var vx)) tNat
        let idGo0 ← emitAndAlign scX tScX [natE] dGo0
          (mkApp2 tGo tZero (.var vx)) tZero tNat
        let tScF := op .push [tEmpty, .var vf, tNat]
        let tScFX := op .push [tScF, .var vx, tNat]
        let scFX : List (Nat × Preterm × Preterm) := [(vx, tNat, tScF), (vf, tNat, tEmpty)]
        let idGoS ← emitAndAlign scFX tScFX [natE, natE] dGoS
          (mkApp2 tGo (op .app [tSucc, .var vf]) (.var vx))
          (mkApp3 tCond (mkApp2 tBle tTwo (.var vx))
            (op .app [tSucc, mkApp2 tGo (.var vf) (mkApp2 tDiv (.var vx) tTwo)]) tZero)
          tNat
        emitRule mkNatLog2AxIdx
          [.var vf, .var vx,
           world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
           encodeName divN, encodeName bleN, encodeName boolN, encodeName trueN, encodeName falseN,
           encodeName log2N, tCond, tGo]
          [idInd, idZero, idSucc, idDiv, idBle, idCond, idGo, idLog, idLogEq, idGo0, idGoS] claim
    | .bitwise bwN boolN trueN falseN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let vg := v0; let vf := v1; let vn := v2; let vm := v3; let vhf := v4; let vh := v5; let vh2 := v6
        let idSucc ← emitNatSuccRefl tEmpty vn
        let [kAdd@(.add addN), kDiv@(.div divN), kMod@(.mod modN), kBeq@(.beq beqN _ _ _),
             kCond@(.boolCond _ _ _ _), kBr@(.boolBranch _ _ _ _ _), kEag@(.natEager _)] := cert.depKeys
          | throw "compileNatOpCertDAG: bitwise expects 7 deps"
        let [tR, tBr, tCond, tEager, tLtP, tEqP, tDecEqR, tLtSucc, tFuelStep, tGo] := extraPreterms
          | throw "compileNatOpCertDAG: bitwise expects 10 extraExprs"
        let [_, _, _, _, ltP, _, _, _, _, _] := cert.extraExprs
          | throw "compileNatOpCertDAG: bitwise expects 10 extraExprs"
        let [dLt, dEqP, dDEq, dLS, dFS, dGo, dBwEq, dGoEq] := cert.eqDerivs
          | throw "compileNatOpCertDAG: bitwise expects 8 eqDerivs"
        let idAdd ← emitNatCertCite kAdd
        let idDiv ← emitNatCertCite kDiv
        let idMod ← emitNatCertCite kMod
        let idBeq ← emitNatCertCite kBeq
        let idCond ← emitNatCertCite kCond
        let idBr ← emitNatCertCite kBr
        let idEag ← emitNatCertCite kEag
        let tAdd := op .constant [encodeName addN, levels []]
        let tDiv := op .constant [encodeName divN, levels []]
        let tMod := op .constant [encodeName modN, levels []]
        let tBeq := op .constant [encodeName beqN, levels []]
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tBw := op .constant [encodeName bwN, levels []]
        let tGTy := op .pi [.var vh, tBool, op .pi [.var vh2, tBool, tBool]]
        let tRelTy := op .pi [.var vn, tNat, op .pi [.var vm, tNat, tProp]]
        let idLt ← emitAndAlign [] tEmpty [] dLt tLtP tLtP tRelTy
        let idEqP ← emitAndAlign [] tEmpty [] dEqP tEqP tEqP tRelTy
        let idDEq ← emitAndAlign [] tEmpty [] dDEq tDecEqR tDecEqR
          (op .pi [.var vn, tNat, mkApp2 tR (mkApp2 tBeq (.var vn) tZero) (mkApp2 tEqP (.var vn) tZero)])
        let tFuelInit := op .app [tEager, mkApp2 tAdd (.var vn) tOne]
        let idLS ← emitAndAlign [] tEmpty [] dLS tLtSucc tLtSucc
          (op .pi [.var vn, tNat, op .pi [.var vm, tNat, mkApp2 tLtP (.var vn) tFuelInit]])
        let tHfTy := mkApp2 tLtP (.var vn) (op .app [tSucc, .var vf])
        let tHFalseN := mkApp2 tR tFalse (mkApp2 tEqP (.var vn) tZero)
        let idFS ← emitAndAlign [] tEmpty [] dFS tFuelStep tFuelStep
          (op .pi [.var vf, tNat, op .pi [.var vn, tNat, op .pi [.var vm, tNat,
            op .pi [.var vhf, tHfTy, op .pi [.var vh, tHFalseN,
              mkApp2 tLtP (mkApp2 tDiv (.var vn) tTwo) (.var vf)]]]]])
        let idGo ← emitAndAlign [] tEmpty [] dGo tGo tGo
          (op .pi [.var vg, tGTy, op .pi [.var vf, tNat, op .pi [.var vn, tNat,
            op .pi [.var vm, tNat, op .pi [.var vhf, mkApp2 tLtP (.var vn) (.var vf), tNat]]]]])
        let idBw ← emitAndAlign [] tEmpty [] cert.dOpTy tBw tBw
          (op .pi [.var vg, tGTy, op .pi [.var vn, tNat, op .pi [.var vm, tNat, tNat]]])
        let boolE := .const boolN []
        let gTyS := .forallE boolE (.forallE boolE boolE)
        let tScG := op .push [tEmpty, .var vg, tGTy]
        let tScGN := op .push [tScG, .var vn, tNat]
        let tScGNM := op .push [tScGN, .var vm, tNat]
        let scGNM : List (Nat × Preterm × Preterm) :=
          [(vm, tNat, tScGN), (vn, tNat, tScG), (vg, tGTy, tEmpty)]
        let idBwEq ← emitAndAlign scGNM tScGNM [natE, natE, gTyS] dBwEq
          (mkApp3 tBw (.var vg) (.var vn) (.var vm))
          (mkApp5 tGo (.var vg) tFuelInit (.var vn) (.var vm) (mkApp2 tLtSucc (.var vn) (.var vm)))
          tNat
        let tScGF := op .push [tScG, .var vf, tNat]
        let tScGFN := op .push [tScGF, .var vn, tNat]
        let tScGFNM := op .push [tScGFN, .var vm, tNat]
        let tScHf := op .push [tScGFNM, .var vhf, tHfTy]
        let scGo : List (Nat × Preterm × Preterm) :=
          [(vhf, tHfTy, tScGFNM), (vm, tNat, tScGFN), (vn, tNat, tScGF), (vf, tNat, tScG), (vg, tGTy, tEmpty)]
        let hfTyS := .app (.app ltP (.bvar 1)) (succE (.bvar 2))
        let tRec := mkApp5 tGo (.var vg) (.var vf) (mkApp2 tDiv (.var vn) tTwo) (mkApp2 tDiv (.var vm) tTwo)
          (mkApp5 tFuelStep (.var vf) (.var vn) (.var vm) (.var vhf) (.var vh))
        let tBit := mkApp2 (.var vg)
          (mkApp2 tBeq (mkApp2 tMod (.var vn) tTwo) tOne)
          (mkApp2 tBeq (mkApp2 tMod (.var vm) tTwo) tOne)
        let tInner := mkApp3 tCond tBit
          (mkApp2 tAdd (mkApp2 tAdd tRec tRec) tOne)
          (mkApp2 tAdd tRec tRec)
        let idGoEq ← emitAndAlign scGo tScHf [hfTyS, natE, natE, natE, gTyS] dGoEq
          (mkApp5 tGo (.var vg) (op .app [tSucc, .var vf]) (.var vn) (.var vm) (.var vhf))
          (mkApp5 tBr (mkApp2 tEqP (.var vn) tZero) (mkApp2 tBeq (.var vn) tZero) (op .app [tDecEqR, .var vn])
            (op .lam [.var vh, mkApp2 tR tTrue (mkApp2 tEqP (.var vn) tZero),
              mkApp3 tCond (mkApp2 (.var vg) tFalse tTrue) (.var vm) tZero])
            (op .lam [.var vh, tHFalseN,
              mkApp5 tBr (mkApp2 tEqP (.var vm) tZero) (mkApp2 tBeq (.var vm) tZero) (op .app [tDecEqR, .var vm])
                (op .lam [.var vh2, mkApp2 tR tTrue (mkApp2 tEqP (.var vm) tZero),
                  mkApp3 tCond (mkApp2 (.var vg) tTrue tFalse) (.var vn) tZero])
                (op .lam [.var vh2, mkApp2 tR tFalse (mkApp2 tEqP (.var vm) tZero), tInner])]))
          tNat
        emitRule mkNatBitwiseAxIdx
          [.var vg, .var vf, .var vn, .var vm, .var vhf, .var vh, .var vh2,
           world, encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
           encodeName addN, encodeName divN, encodeName modN, encodeName beqN,
           encodeName boolN, encodeName trueN, encodeName falseN, encodeName bwN,
           tR, tBr, tCond, tEager, tLtP, tEqP, tDecEqR, tLtSucc, tFuelStep, tGo]
          [idInd, idZero, idSucc, idAdd, idDiv, idMod, idBeq, idCond, idBr, idEag,
           idLt, idEqP, idDEq, idLS, idFS, idGo, idBw, idBwEq, idGoEq] claim
    | .land opN | .lor opN | .xor opN => do
        let [kBw@(.bitwise bwN boolN trueN falseN)] := cert.depKeys
          | throw "compileNatOpCertDAG: land/lor/xor expects [bitwise] dep"
        let [tG] := extraPreterms | throw "compileNatOpCertDAG: land/lor/xor expects 1 extraExpr"
        let [dGTy, dFF, dFT, dTF, dTT, dOpEq] := cert.eqDerivs
          | throw "compileNatOpCertDAG: land/lor/xor expects 6 eqDerivs"
        let idBw ← emitNatCertCite kBw
        let tBool := op .constant [encodeName boolN, levels []]
        let tTrue := op .constant [encodeName trueN, levels []]
        let tFalse := op .constant [encodeName falseN, levels []]
        let tBw := op .constant [encodeName bwN, levels []]
        let tOp := op .constant [encodeName opN, levels []]
        let (axIdx, tFTRes, tTFRes, tTTRes) := match cert.key with
          | .land _ => (mkNatLandAxIdx, tFalse, tFalse, tTrue)
          | .lor _  => (mkNatLorAxIdx,  tTrue,  tTrue,  tTrue)
          | _       => (mkNatXorAxIdx,  tTrue,  tTrue,  tFalse)
        let idG ← emitAndAlign [] tEmpty [] dGTy tG tG
          (op .pi [.var x, tBool, op .pi [.var y, tBool, tBool]])
        let idFF ← emitAndAlign [] tEmpty [] dFF (mkApp2 tG tFalse tFalse) tFalse tBool
        let idFT ← emitAndAlign [] tEmpty [] dFT (mkApp2 tG tFalse tTrue) tFTRes tBool
        let idTF ← emitAndAlign [] tEmpty [] dTF (mkApp2 tG tTrue tFalse) tTFRes tBool
        let idTT ← emitAndAlign [] tEmpty [] dTT (mkApp2 tG tTrue tTrue) tTTRes tBool
        let idOp ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp
          (op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]])
        let idOpEq ← emitAndAlign scopeXY tScopeXY [natE, natE] dOpEq
          (mkApp2 tOp (.var x) (.var y)) (mkApp3 tBw tG (.var x) (.var y)) tNat
        emitRule axIdx
          [.var x, .var y, world, encodeName Spec.natName,
           encodeName boolN, encodeName trueN, encodeName falseN, encodeName bwN, encodeName opN, tG]
          [idBw, idG, idFF, idFT, idTF, idTT, idOp, idOpEq] claim
    | .shr shrN => do
        let idInd ← emitHyp natLitNatInductApart
        let idZero ← emitNatZeroRefl tEmpty
        let idSucc ← emitNatSuccRefl tEmpty x
        let [kDiv@(.div divN)] := cert.depKeys | throw "compileNatOpCertDAG: shr expects [div] dep"
        let [d0, dS] := cert.eqDerivs | throw "compileNatOpCertDAG: shr expects 2 eqDerivs"
        let idDiv ← emitNatCertCite kDiv
        let tDiv := op .constant [encodeName divN, levels []]
        let tOp := op .constant [encodeName shrN, levels []]
        let idTy ← emitAndAlign [] tEmpty [] cert.dOpTy tOp tOp
          (op .pi [.var x, tNat, op .pi [.var y, tNat, tNat]])
        let id0 ← emitAndAlign scopeX tScopeX [natE] d0
          (mkApp2 tOp (.var x) tZero) (.var x) tNat
        let idS ← emitAndAlign scopeXY tScopeXY [natE, natE] dS
          (mkApp2 tOp (.var x) (op .app [tSucc, .var y]))
          (mkApp2 tDiv (mkApp2 tOp (.var x) (.var y)) tTwo) tNat
        emitRule mkNatShrAxIdx
          [.var x, .var y, world, encodeName Spec.natName, encodeName Spec.natZeroName,
           encodeName Spec.natSuccName, encodeName divN, encodeName shrN]
          [idInd, idZero, idSucc, idDiv, idTy, id0, idS] claim
  let attempt (tab : Std.HashMap CanonFactKey EmittedLemma) :
      Except String (Kernel.TheoremDecl × Nat × CompiledProjDAG × Std.HashMap Nat Nat) := do
    let tabCall :=
      if tab.isEmpty then ∅
      else if tab.size == lemmaTable.size then callTab
      else (natOpCertDerivScopes cert).foldl (fun acc (Γ, d) =>
        (buildCallTable 0 Γ d tab).entries.fold (fun m k v => m.insert k v) acc) ∅
    let st0 := {
      initProjDAGState 0 H_c allHyps tab tabCall natMode natCertTable (steps := steps) with
      freshHint := H_c + 1
      minFresh := H_c
    }
    let (root, nodes, concls, citeCounts) ← do
      let (r, stFinal) ← run.run st0
      pure (r, stFinal.nodes, stFinal.concls, stFinal.citeCounts)
    let (nodesCompact, rootCompact, numDummies) ←
      compactProjDAGLocal H_c nodes concls root
    return (decl, H_c, { dag := ⟨nodesCompact⟩, root := rootCompact, numDummies := numDummies }, citeCounts)
  match attempt lemmaTable with
  | .ok res => return res
  | .error msg =>
      if msg.startsWith "MMB bound-variable limit" && !lemmaTable.isEmpty && lemmaTable.size ≤ 2000 then
        match attempt (filterLemmaWorldBound lemmaTable 0 40 false) with
        | .ok res => return res
        | .error msg2 =>
            if lemmaTable.size ≤ 500 then
              match attempt ∅ with
              | .ok res => return res
              | .error msg3 => throw s!"{msg3} [f0_40: {msg2}; full: {msg}]"
            else
              throw s!"{msg2} [full: {msg}]"
      else
        throw msg

/-- Return the exact `(Γ, deriv)` pairs checked by `compileStrLitCertDAG` for `cert`. -/
def strLitCertDerivScopes (cert : StrLitCert) : List (List Spec.Expr × ProjDeriv) :=
  [([], cert.dZero), ([], cert.dSucc), ([], cert.dChar), ([], cert.dCharOfNat),
   ([], cert.dNil), ([], cert.dCons), ([], cert.dOfList)]

/-- Compile a self-certified `StrLitCert` into a `0x0E` local MM0 theorem `(decl, worldBound, dag)`
proving `isStrLit E String String.ofList Char Char.ofNat List List.nil List.cons` from
`cert.worldFacts` via `mkStrLit` (zero new world axioms, internal dummy variables `{x, y, z}`). -/
def compileStrLitCertDAG (cert : StrLitCert)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma := ∅)
    (natMode : LitMode := .compact maxNatLitInputDigits maxStrLitLen) :
    Except String (Kernel.TheoremDecl × Nat × CompiledProjDAG × Std.HashMap Nat Nat) := do
  if cert.worldFacts.length > maxDirectWorldHyps then
    throw s!"MMB proof DAG limit: str_cert hypothesis count {cert.worldFacts.length} exceeds {maxDirectWorldHyps}"
  let some tStrTy := projExprApartWith natMode cert.strTy
    | throw "compileStrLitCertDAG: failed to encode String type"
  let H_c := cert.worldFacts.foldl (fun acc wf => max acc (maxVar wf)) 0
  let decl : Kernel.TheoremDecl := ⟨pubCtx H_c, cert.worldFacts, strLitCertClaimTerm⟩
  let tEmpty := op .empty []
  let tNat := op .constant [encodeName Spec.natName, levels []]
  let tZero := op .constant [encodeName Spec.natZeroName, levels []]
  let tSucc := op .constant [encodeName Spec.natSuccName, levels []]
  let tStr := op .constant [encodeName Spec.stringName, levels []]
  let tOfList := op .constant [encodeName Spec.stringOfListName, levels []]
  let tChar := op .constant [encodeName Spec.charName, levels []]
  let tCharOfNat := op .constant [encodeName Spec.charOfNatName, levels []]
  let tList0 := op .constant [encodeName Spec.listName, levels [.zero]]
  let tNil0 := op .constant [encodeName Spec.listNilName, levels [.zero]]
  let tCons0 := op .constant [encodeName Spec.listConsName, levels [.zero]]
  let tUniv1 := op .univ [level (.succ .zero)]
  let x := H_c + 1
  let y := H_c + 2
  let z := H_c + 3
  let callTab : Std.HashMap LocalVisitKey (Array Nat × CanonFactKey) :=
    if lemmaTable.isEmpty then ∅
    else (strLitCertDerivScopes cert).foldl (fun acc (Γ, d) =>
      (buildCallTable 0 Γ d lemmaTable).entries.fold (fun m k v => m.insert k v) acc) ∅
  let run : EmitM Nat := do
    let idNames ← emitStrNamesFixed
    let idInd ← emitHyp natLitNatInductApart
    let idHasStr ← emitHyp (op .has [world, encodeName Spec.stringName, num cert.strU, tStrTy])
    let emitAndAlign (d : ProjDeriv) (tL tR tA : Preterm) : EmitM Nat := do
      let (tl0, tr0, tA0, id0) ← emitDeriv {} tEmpty [] d
      emitAlignEq tEmpty tl0 tr0 tA0 tL tR tA id0
    let idZero ← emitAndAlign cert.dZero tZero tZero tNat
    let idSucc ← emitAndAlign cert.dSucc tSucc tSucc (op .pi [.var x, tNat, tNat])
    let idChar ← emitAndAlign cert.dChar tChar tChar tUniv1
    let idCharOfNat ← emitAndAlign cert.dCharOfNat tCharOfNat tCharOfNat
      (op .pi [.var x, tNat, tChar])
    let idNil ← emitAndAlign cert.dNil tNil0 tNil0
      (op .pi [.var x, tUniv1, op .app [tList0, .var x]])
    let idCons ← emitAndAlign cert.dCons tCons0 tCons0
      (op .pi [.var x, tUniv1,
        op .pi [.var y, .var x,
          op .pi [.var z, op .app [tList0, .var x], op .app [tList0, .var x]]]])
    let idOfList ← emitAndAlign cert.dOfList tOfList tOfList
      (op .pi [.var x, op .app [tList0, tChar], tStr])
    emitRule mkStrLitAxIdx
      [.var x, .var y, .var z,
       world, num cert.strU, tStrTy,
       encodeName Spec.natName, encodeName Spec.natZeroName, encodeName Spec.natSuccName,
       encodeName Spec.stringName, encodeName Spec.stringOfListName,
       encodeName Spec.charName, encodeName Spec.charOfNatName,
       encodeName Spec.listName, encodeName Spec.listNilName, encodeName Spec.listConsName]
      [idNames, idInd, idHasStr, idZero, idSucc, idChar, idCharOfNat, idNil, idCons, idOfList]
      strLitCertClaimTerm
  let attempt (tab : Std.HashMap CanonFactKey EmittedLemma) :
      Except String (Kernel.TheoremDecl × Nat × CompiledProjDAG × Std.HashMap Nat Nat) := do
    let st0 := {
      initProjDAGState 0 H_c cert.worldFacts tab callTab natMode natCertTable none with
      freshHint := H_c + 4
      minFresh := H_c + 3
    }
    let (root, nodes, concls, citeCounts) ← do
      let (r, stFinal) ← run.run st0
      pure (r, stFinal.nodes, stFinal.concls, stFinal.citeCounts)
    let (nodesCompact, rootCompact, numDummies) ←
      compactProjDAGLocal H_c nodes concls root
    return (decl, H_c, { dag := ⟨nodesCompact⟩, root := rootCompact, numDummies := numDummies }, citeCounts)
  match attempt lemmaTable with
  | .ok res => return res
  | .error msg =>
      if msg.startsWith "MMB bound-variable limit" && !lemmaTable.isEmpty && lemmaTable.size ≤ 2000 then
        match attempt (filterLemmaWorldBound lemmaTable 0 40 false) with
        | .ok res => return res
        | .error msg2 =>
            if lemmaTable.size ≤ 500 then
              match attempt ∅ with
              | .ok res => return res
              | .error msg3 => throw s!"{msg3} [f0_40: {msg2}; full: {msg}]"
            else
              throw s!"{msg2} [full: {msg}]"
      else
        throw msg

/-- Compile a local shared-fact lemma `spec` (with abstract scope `G` and `baseScope` entries),
allowing citations of strictly earlier emitted local lemmas in `lemmaTable`. -/
def compileLocalLemmaDAG (spec : LocalLemmaSpec)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (natMode : LitMode := .unary natLitUnaryBound)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅)
    (emittedStrCert? : Option EmittedStrCert := none) (steps : StepTheorems := ∅) :
    Except String (CompiledProjDAG × Std.HashMap Nat Nat) := do
  let callTab := if lemmaTable.isEmpty then ∅ else (buildCallTable spec.key.U spec.origCtx spec.deriv lemmaTable).entries
  let st0 := initLocalLemmaState spec lemmaTable callTab natMode natCertTable emittedStrCert? steps
  let tG := Preterm.var spec.gIdx
  let run : EmitM Nat := do
    let (tl0, tr0, tA0, id0) ← emitDeriv {} tG spec.origCtx spec.deriv
    emitAlignEq tG tl0 tr0 tA0 spec.tL spec.tR spec.tT id0
  let (root, stFinal) ← run.run st0
  let maxSlot := ProofEncoding.maxBoundVars + (spec.base - spec.boundArgCount)
  let (nodesCompact, rootCompact, numDummies) ←
    compactProjDAGLocal spec.base stFinal.nodes stFinal.concls root maxSlot false
  return ({ dag := ⟨nodesCompact⟩, root := rootCompact, numDummies := numDummies }, stFinal.citeCounts)

/-- Compile a closed `ProjDeriv` (`Γ = []`) into a compacted `CompiledProjDAG` whose root
concludes the exact `targetConcl = projJudgmentApartWith natMode U l r A`, citing earlier local lemmas
from `lemmaTable` whenever applicable. If an open lemma with high `worldBound` pushes bound
variables past 55, gracefully retries with capped open-lemma `worldBound` (retaining closed
lemmas) so valid declarations never fail spuriously. -/
def compileProjDerivDAGWithLemmas (U base : Nat) (facts : List Preterm) (l r A : Spec.Expr)
    (d : ProjDeriv) (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (natMode : LitMode := .unary natLitUnaryBound)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅)
    (emittedStrCert? : Option EmittedStrCert := none) (steps : StepTheorems := ∅) :
    Except String (CompiledProjDAG × Std.HashMap Nat Nat) := do
  let some tL := projExprApartWith natMode l | throw "compileProjDerivDAG: failed to encode LHS"
  let some tR := projExprApartWith natMode r | throw "compileProjDerivDAG: failed to encode RHS"
  let some tA := projExprApartWith natMode A | throw "compileProjDerivDAG: failed to encode type"
  let tEmpty := op .empty []
  let callTab := if lemmaTable.isEmpty then ∅ else (buildCallTable U [] d lemmaTable).entries
  let attempt (tab : Std.HashMap CanonFactKey EmittedLemma) :
      Except String (CompiledProjDAG × Std.HashMap Nat Nat) := do
    let st0 := initProjDAGState U base facts tab callTab natMode natCertTable emittedStrCert? steps
    let run : EmitM Nat := do
      let (tl0, tr0, tA0, id0) ← emitDeriv {} tEmpty [] d
      emitAlignEq tEmpty tl0 tr0 tA0 tL tR tA id0
    let (root, nodes, concls, citeCounts) ← do
      let (r, stFinal) ← run.run st0
      pure (r, stFinal.nodes, stFinal.concls, stFinal.citeCounts)
    let (nodesCompact, rootCompact, numDummies) ←
      compactProjDAGLocal base nodes concls root
    return ({ dag := ⟨nodesCompact⟩, root := rootCompact, numDummies := numDummies }, citeCounts)
  match attempt lemmaTable with
  | .ok res => return res
  | .error msg =>
      if msg.startsWith "MMB bound-variable limit" && !lemmaTable.isEmpty && lemmaTable.size ≤ 2000 then
        match attempt (filterLemmaWorldBound lemmaTable 0 40 false) with
        | .ok res => return res
        | .error msg2 =>
            if lemmaTable.size ≤ 500 then
              match attempt ∅ with
              | .ok res => return res
              | .error msg3 => throw s!"{msg3} [f0_40: {msg2}; full: {msg}]"
            else
              throw s!"{msg2} [full: {msg}]"
      else
        throw msg

/-- Compile a closed `ProjDeriv` (`Γ = []`) into a compacted `CompiledProjDAG` whose root
concludes the exact `targetConcl = projJudgmentApart U l r A`. -/
def compileProjDerivDAG (U base : Nat) (facts : List Preterm) (l r A : Spec.Expr)
    (d : ProjDeriv) : Except String CompiledProjDAG :=
  (compileProjDerivDAGWithLemmas U base facts l r A d ∅).map Prod.fst

/-- Build `(scopeEntries, tScope)` matching `projScopeApartWith natMode H Γ` (innermost binder first). -/
def buildProjScopeEntriesAux (H next : Nat) (natMode : LitMode := .unary natLitUnaryBound) :
    List Spec.Expr → Option (List (Nat × Preterm × Preterm) × Preterm)
  | [] => some ([], op .empty [])
  | A :: Γ => do
      let (entries, tG) ← buildProjScopeEntriesAux H next natMode Γ
      let (tA, _) ← projApartTermWith natMode (projScopeVarSubst H Γ.length) next A
      let x := H + Γ.length + 1
      pure ((x, tA, tG) :: entries, op .push [tG, .var x, tA])

/-- Compile an open `ProjDeriv` in context `Γ` into a compacted `CompiledProjDAG` whose root
concludes the exact `targetConcl = projJudgmentApartInScopeWith natMode U H Γ l r A`, citing
earlier local lemmas from `lemmaTable` whenever applicable. -/
def compileProjDerivDAGInScopeWithLemmas (U H base : Nat) (facts : List Preterm)
    (Γ : List Spec.Expr) (l r A : Spec.Expr) (d : ProjDeriv)
    (lemmaTable : Std.HashMap CanonFactKey EmittedLemma)
    (natMode : LitMode := .unary natLitUnaryBound)
    (natCertTable : Std.HashMap NatOpCertKey EmittedNatCert := ∅)
    (emittedStrCert? : Option EmittedStrCert := none) (steps : StepTheorems := ∅) :
    Except String (CompiledProjDAG × Std.HashMap Nat Nat) := do
  let some (scopeEntries, tScope) := buildProjScopeEntriesAux H (H + Γ.length + 1) natMode Γ
    | throw "compileProjDerivDAGInScope: failed to encode scope"
  let some tL := projExprApartInScopeWith natMode H Γ l
    | throw "compileProjDerivDAGInScope: failed to encode LHS"
  let some tR := projExprApartInScopeWith natMode H Γ r
    | throw "compileProjDerivDAGInScope: failed to encode RHS"
  let some tA := projExprApartInScopeWith natMode H Γ A
    | throw "compileProjDerivDAGInScope: failed to encode type"
  let callTab := if lemmaTable.isEmpty then ∅ else (buildCallTable U Γ d lemmaTable).entries
  let attempt (tab : Std.HashMap CanonFactKey EmittedLemma) :
      Except String (CompiledProjDAG × Std.HashMap Nat Nat) := do
    let st0 := initProjDAGState U base facts tab callTab natMode natCertTable emittedStrCert? steps
    let run : EmitM Nat := do
      let (tl0, tr0, tA0, id0) ← emitDeriv { entries := scopeEntries } tScope Γ d
      emitAlignEq tScope tl0 tr0 tA0 tL tR tA id0
    let (root, nodes, concls, citeCounts) ← do
      let (r, stFinal) ← run.run st0
      pure (r, stFinal.nodes, stFinal.concls, stFinal.citeCounts)
    let (nodesCompact, rootCompact, numDummies) ←
      compactProjDAGLocal base nodes concls root
    return ({ dag := ⟨nodesCompact⟩, root := rootCompact, numDummies := numDummies }, citeCounts)
  match attempt lemmaTable with
  | .ok res => return res
  | .error msg =>
      if msg.startsWith "MMB bound-variable limit" && !lemmaTable.isEmpty && lemmaTable.size ≤ 2000 then
        match attempt (filterLemmaWorldBound lemmaTable 0 40 false) with
        | .ok res => return res
        | .error msg2 =>
            if lemmaTable.size ≤ 500 then
              match attempt ∅ with
              | .ok res => return res
              | .error msg3 => throw s!"{msg3} [f0_40: {msg2}; full: {msg}]"
            else
              throw s!"{msg2} [full: {msg}]"
      else
        throw msg

/-- Compile an open `ProjDeriv` in context `Γ` into a compacted `CompiledProjDAG` whose root
concludes the exact `targetConcl = projJudgmentApartInScope U H Γ l r A`. -/
def compileProjDerivDAGInScope (U H base : Nat) (facts : List Preterm)
    (Γ : List Spec.Expr) (l r A : Spec.Expr) (d : ProjDeriv) : Except String CompiledProjDAG :=
  (compileProjDerivDAGInScopeWithLemmas U H base facts Γ l r A d ∅).map Prod.fst

end Mettapedia.Languages.MM0.LeanLogic.ProjDAGEmitter
