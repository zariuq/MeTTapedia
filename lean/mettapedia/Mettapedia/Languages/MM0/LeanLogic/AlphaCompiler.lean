module

public import Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness
public import Mettapedia.Languages.MM0.LeanLogic.Compiler

/-!
# Alpha-aware compiler from `LeanHypothetical.Derives` into `core.mm0` + `alpha.mm0`

Compiles any `LeanHypothetical.Derives` tree into an MM0 `ProofWitness` checked
against `core.mm0` + `alpha.mm0`. When no binder collision occurs (e.g. closed
non-binder arguments and empty-context constants), emits pure `core.mm0` proofs
with zero dummies and zero `alpha` steps. When a constant citation under a
binder or an application to an argument containing binders causes an MM0
disjoint-variable clash or alpha-variant substitution result, allocates internal
MM0 dummy bound variables and emits explicit `alpha`/`eqAlpha` steps.

The compiler is untrusted: `translateAlphaDerivation` retains an output only
when `Kernel.ProofWitness.check` accepts it against the exact public statement.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler

open Lean4Lean Kernel
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.GSLT.Compilation.Correctness
open LeanHypothetical (LVal EnvOp formalE formal1 formalL hyps eqJ leanRows)
open Instantiation
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.AlphaSoundness

/-! ## Syntactic term inspection and fresh variable helpers -/

def occursVar (v : Nat) : Term → Bool
  | .var i => i == v
  | .term _ => false
  | .app f a => occursVar v f || occursVar v a

def maxVar : Term → Nat
  | .var i => i
  | .term _ => 0
  | .app f a => max (maxVar f) (maxVar a)

def matchApp? : Term → Option (Term × Term)
  | .app (.app (.term i) f) a =>
    if i == Symbol.app.ctorIdx then some (f, a) else none
  | _ => none

def matchLam? : Term → Option (Nat × Term × Term)
  | .app (.app (.app (.term i) (.var x)) A) b =>
    if i == Symbol.lam.ctorIdx then some (x, A, b) else none
  | _ => none

def matchPi? : Term → Option (Nat × Term × Term)
  | .app (.app (.app (.term i) (.var x)) A) b =>
    if i == Symbol.pi.ctorIdx then some (x, A, b) else none
  | _ => none

def mkAlphaRefl (a : Term) : Proof :=
  fireAlpha .alphaRefl [a]

def mkAlphaTrans (a b c : Term) (p q : Proof) : Proof :=
  if a == b then q
  else if b == c then p
  else fireAlpha .alphaTrans [a, b, c] [p, q]

def mkEqAlpha (U : Nat) (G : Term) (a b a1 b1 A B : Term)
    (pEq pA pB pT : Proof) : Proof :=
  if a == a1 && b == b1 && A == B then pEq
  else fireAlpha .eqAlpha [world, num U, G, a, b, a1, b1, A, B] [pEq, pA, pB, pT]

/-! ## Constructive `subst` proof builder on MM0 preterms -/

/-- Build `(result, pf)` proving `subst x a body result` in `core.mm0`, respecting
all MM0 disjoint-variable constraints (`x ∉ a`, and every traversed binder `z ∉ a, z ≠ x`). -/
def substProof (x : Nat) (a : Term) (body : Term) : Option (Term × Proof) :=
  if occursVar x a then none
  else if !occursVar x body then
    some (body, fire .substFresh [.var x, a, body])
  else
    match body with
    | .var i =>
      if i == x then some (a, fire .substVar [.var x, a])
      else some (body, fire .substFresh [.var x, a, body])
    | .app (.app (.term i) f) t =>
      if i == Symbol.app.ctorIdx then do
        let (g, pf) ← substProof x a f
        let (u, pt) ← substProof x a t
        return (op .app [g, u], fire .substApp [.var x, a, f, t, g, u] [pf, pt])
      else none
    | .app (.app (.app (.term i) (.var z)) A) s =>
      if i == Symbol.lam.ctorIdx then
        if z == x || occursVar z a then none
        else do
          let (A', pA) ← substProof x a A
          let (s', ps) ← substProof x a s
          return (op .lam [.var z, A', s'],
            fire .substLam [.var x, .var z, a, A, A', s, s'] [pA, ps])
      else if i == Symbol.pi.ctorIdx then
        if z == x || occursVar z a then none
        else do
          let (A', pA) ← substProof x a A
          let (s', ps) ← substProof x a s
          return (op .pi [.var z, A', s'],
            fire .substPi [.var x, .var z, a, A, A', s, s'] [pA, ps])
      else none
    | _ => none

/-! ## Freshening binders and general `alpha` proof synthesis -/

/-- Rename every binder inside `t` to fresh dummy variables `≥ nextVar`, returning
`(t', pf, nextVar')` with `pf` proving `alpha t t'`. -/
def freshenBinders (t : Term) (nextVar : Nat) : Option (Term × Proof × Nat) :=
  let base := max nextVar (maxVar t + 1)
  match t with
  | .app (.app (.term i) f) a =>
    if i == Symbol.app.ctorIdx then do
      let (f', pf, n1) ← freshenBinders f base
      let (a', pa, n2) ← freshenBinders a n1
      let res := op .app [f', a']
      let p := if f == f' && a == a' then mkAlphaRefl t
        else fireAlpha .alphaApp [f, f', a, a'] [pf, pa]
      return (res, p, n2)
    else some (t, mkAlphaRefl t, nextVar)
  | .app (.app (.app (.term i) (.var x)) A) b =>
    if i == Symbol.lam.ctorIdx then do
      let (A', pA, n1) ← freshenBinders A base
      let (b', pb, n2) ← freshenBinders b n1
      let z := n2
      let n3 := n2 + 1
      let mid := op .lam [.var x, A', b']
      let pCong := if A == A' && b == b' then mkAlphaRefl t
        else fireAlpha .alphaLamCong [.var x, A, A', b, b'] [pA, pb]
      let (b'', pSub) ← substProof x (.var z) b'
      let res := op .lam [.var z, A', b'']
      let pRen := fireAlpha .alphaLamRename [.var x, .var z, A', b', b''] [pSub]
      return (res, mkAlphaTrans t mid res pCong pRen, n3)
    else if i == Symbol.pi.ctorIdx then do
      let (A', pA, n1) ← freshenBinders A base
      let (b', pb, n2) ← freshenBinders b n1
      let z := n2
      let n3 := n2 + 1
      let mid := op .pi [.var x, A', b']
      let pCong := if A == A' && b == b' then mkAlphaRefl t
        else fireAlpha .alphaPiCong [.var x, A, A', b, b'] [pA, pb]
      let (b'', pSub) ← substProof x (.var z) b'
      let res := op .pi [.var z, A', b'']
      let pRen := fireAlpha .alphaPiRename [.var x, .var z, A', b', b''] [pSub]
      return (res, mkAlphaTrans t mid res pCong pRen, n3)
    else some (t, mkAlphaRefl t, nextVar)
  | _ => some (t, mkAlphaRefl t, nextVar)

/-- Synthesize a proof of `alpha t u` for arbitrary alpha-equivalent preterms `t` and `u`,
allocating fresh dummy variables from `nextVar` only when needed. -/
def proveAlpha (fuel : Nat) (t u : Term) (nextVar : Nat) : Option (Proof × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if t == u then some (mkAlphaRefl t, nextVar)
    else if let some (f1, a1) := matchApp? t then
      if let some (f2, a2) := matchApp? u then do
        let (pf, n1) ← proveAlpha fuel f1 f2 nextVar
        let (pa, n2) ← proveAlpha fuel a1 a2 n1
        return (fireAlpha .alphaApp [f1, f2, a1, a2] [pf, pa], n2)
      else none
    else if let some (x, A1, b1) := matchLam? t then
      if let some (y, A2, b2) := matchLam? u then do
        let (pA, n1) ← proveAlpha fuel A1 A2 nextVar
        if x == y then do
          let (pb, n2) ← proveAlpha fuel b1 b2 n1
          return (fireAlpha .alphaLamCong [.var x, A1, A2, b1, b2] [pA, pb], n2)
        else if !occursVar y b1 then do
          let (c, pSub) ← substProof x (.var y) b1
          let mid := op .lam [.var y, A1, c]
          let pRen := fireAlpha .alphaLamRename [.var x, .var y, A1, b1, c] [pSub]
          if A1 == A2 && c == b2 then return (pRen, n1)
          else do
            let (pb, n2) ← proveAlpha fuel c b2 n1
            let pCong := fireAlpha .alphaLamCong [.var y, A1, A2, c, b2] [pA, pb]
            return (mkAlphaTrans t mid u pRen pCong, n2)
        else if !occursVar x b1 && !occursVar y b2 then do
          -- Rename body under x first to eliminate bound occurrences of y, avoiding extra dummies.
          let (pb, n2) ← proveAlpha fuel b1 b2 n1
          let mid := op .lam [.var x, A2, b2]
          let pCong := fireAlpha .alphaLamCong [.var x, A1, A2, b1, b2] [pA, pb]
          let (b2', pSub) ← substProof x (.var y) b2
          if b2' != b2 then none
          else
            let pRen := fireAlpha .alphaLamRename [.var x, .var y, A2, b2, b2] [pSub]
            return (mkAlphaTrans t mid u pCong pRen, n2)
        else do
          let base := max n1 (max (maxVar t) (maxVar u) + 1)
          let (b1', pb1, n2) ← freshenBinders b1 base
          if occursVar y b1' then none
          else do
            let mid1 := op .lam [.var x, A1, b1']
            let p1 := fireAlpha .alphaLamCong [.var x, A1, A1, b1, b1'] [mkAlphaRefl A1, pb1]
            let (c, pSub) ← substProof x (.var y) b1'
            let mid2 := op .lam [.var y, A1, c]
            let p2 := fireAlpha .alphaLamRename [.var x, .var y, A1, b1', c] [pSub]
            let (pb, n3) ← proveAlpha fuel c b2 n2
            let p3 := fireAlpha .alphaLamCong [.var y, A1, A2, c, b2] [pA, pb]
            return (mkAlphaTrans t mid2 u (mkAlphaTrans t mid1 mid2 p1 p2) p3, n3)
      else none
    else if let some (x, A1, b1) := matchPi? t then
      if let some (y, A2, b2) := matchPi? u then do
        let (pA, n1) ← proveAlpha fuel A1 A2 nextVar
        if x == y then do
          let (pb, n2) ← proveAlpha fuel b1 b2 n1
          return (fireAlpha .alphaPiCong [.var x, A1, A2, b1, b2] [pA, pb], n2)
        else if !occursVar y b1 then do
          let (c, pSub) ← substProof x (.var y) b1
          let mid := op .pi [.var y, A1, c]
          let pRen := fireAlpha .alphaPiRename [.var x, .var y, A1, b1, c] [pSub]
          if A1 == A2 && c == b2 then return (pRen, n1)
          else do
            let (pb, n2) ← proveAlpha fuel c b2 n1
            let pCong := fireAlpha .alphaPiCong [.var y, A1, A2, c, b2] [pA, pb]
            return (mkAlphaTrans t mid u pRen pCong, n2)
        else if !occursVar x b1 && !occursVar y b2 then do
          let (pb, n2) ← proveAlpha fuel b1 b2 n1
          let mid := op .pi [.var x, A2, b2]
          let pCong := fireAlpha .alphaPiCong [.var x, A1, A2, b1, b2] [pA, pb]
          let (b2', pSub) ← substProof x (.var y) b2
          if b2' != b2 then none
          else
            let pRen := fireAlpha .alphaPiRename [.var x, .var y, A2, b2, b2] [pSub]
            return (mkAlphaTrans t mid u pCong pRen, n2)
        else do
          let base := max n1 (max (maxVar t) (maxVar u) + 1)
          let (b1', pb1, n2) ← freshenBinders b1 base
          if occursVar y b1' then none
          else do
            let mid1 := op .pi [.var x, A1, b1']
            let p1 := fireAlpha .alphaPiCong [.var x, A1, A1, b1, b1'] [mkAlphaRefl A1, pb1]
            let (c, pSub) ← substProof x (.var y) b1'
            let mid2 := op .pi [.var y, A1, c]
            let p2 := fireAlpha .alphaPiRename [.var x, .var y, A1, b1', c] [pSub]
            let (pb, n3) ← proveAlpha fuel c b2 n2
            let p3 := fireAlpha .alphaPiCong [.var y, A1, A2, c, b2] [pA, pb]
            return (mkAlphaTrans t mid2 u (mkAlphaTrans t mid1 mid2 p1 p2) p3, n3)
      else none
    else none

/-! ## Alpha-aware compiler over `LeanHypothetical` call trees -/

def alphaFuel : Nat := 128

def compileExternal (U : Nat) (Γ : List VExpr) (hs : List Term)
    (o : EnvOp) (x : o.Data) (ks : List Proof) (nextVar : Nat) : Option (Proof × Nat) := do
  let G := context Γ
  let d := Γ.length
  let args := ambient U Γ
  match o, x with
  | .level, (a, b) =>
    let p ← Universe.prove U a b
    return (p, nextVar)
  | .const c k, (ci, ls, ms) =>
    let T := ci.type
    let T0 := expr 0 (T.instL ls)
    let Td := expr d (T.instL ls)
    let cL := expr d (.const c ls)
    let cR := expr d (.const c ms)
    let pConst := fire .constEq (args ++ [encodeName c, num k, expr 0 T, T0,
      levels ls, levels ms])
      [← cite hs (declaration c ci), ← levelList U ls ms ks, expression ls 0 T]
    if T0 == Td then return (pConst, nextVar)
    else do
      let (pAlp, n1) ← proveAlpha alphaFuel T0 Td nextVar
      return (mkEqAlpha U G cL cR cL cR T0 Td pConst (mkAlphaRefl cL) (mkAlphaRefl cR) pAlp, n1)
  | .defeq k, (df, ls) =>
    let a := df.lhs
    let b := df.rhs
    let T := df.type
    let a0 := expr 0 (a.instL ls)
    let b0 := expr 0 (b.instL ls)
    let T0 := expr 0 (T.instL ls)
    let ad := expr d (a.instL ls)
    let bd := expr d (b.instL ls)
    let Td := expr d (T.instL ls)
    let pExtra := fire .extra (args ++ [num k, expr 0 a, expr 0 b, expr 0 T, a0, b0, T0, levels ls])
      [← cite hs (equation df), ← levelList U ls ls ks,
       expression ls 0 a, expression ls 0 b, expression ls 0 T]
    if a0 == ad && b0 == bd && T0 == Td then return (pExtra, nextVar)
    else do
      let (pa, n1) ← proveAlpha alphaFuel a0 ad nextVar
      let (pb, n2) ← proveAlpha alphaFuel b0 bd n1
      let (pT, n3) ← proveAlpha alphaFuel T0 Td n2
      return (mkEqAlpha U G a0 b0 ad bd T0 Td pExtra pa pb pT, n3)

def compileAuthored (U : Nat) (Γ : List VExpr) (label : String) (s : Assignment)
    (ks : List Proof) (nextVar : Nat) : Option (Proof × Nat) := do
  let G := context Γ
  let args := ambient U Γ
  let d := Γ.length
  let xIdx := d + 1
  let x := fresh d
  let e := fun k => (formalE s k).map (expr d)
  let body := fun k => (formal1 s k).map (expr (d + 1))
  let l := fun k => (formalL s k).map level
  match label with
  | "Var" =>
    let xV ← formalE s "x"
    let TV ← formalE s "T"
    let xTerm := expr d xV
    let TTarget := expr d TV
    -- Look up the exact domain stored in `context Γ` for `bvar i`
    let .bvar i := xV | return (fire .var ([xTerm] ++ args ++ [TTarget]) ks, nextVar)
    let some rawTy := Γ[i]? | none
    let TStored := domain (d - i - 1) rawTy
    let pVar := fire .var ([xTerm] ++ args ++ [TStored]) ks
    if TStored == TTarget then return (pVar, nextVar)
    else do
      let (pAlp, n1) ← proveAlpha alphaFuel TStored TTarget nextVar
      return (mkEqAlpha U G xTerm xTerm xTerm xTerm TStored TTarget
        pVar (mkAlphaRefl xTerm) (mkAlphaRefl xTerm) pAlp, n1)
  | "Symm" => return (fire .symm (args ++ [← e "a", ← e "b", ← e "T"]) ks, nextVar)
  | "Trans" => return (fire .trans (args ++ [← e "a", ← e "b", ← e "c", ← e "T"]) ks, nextVar)
  | "SortEq" => return (fire .sortEq (args ++ [← l "l", ← l "m"]) ks, nextVar)
  | "Conv" => return (fire .conv (args ++ [← e "A", ← e "B", ← e "e", ← e "f", ← l "u"]) ks, nextVar)
  | "ProofIrrel" => return (fire .proofIrrel (args ++ [← e "p", ← e "h", ← e "k"]) ks, nextVar)
  | "Eta" => return (fire .eta (x :: args ++ [← e "A", ← e "e", ← body "B"]) ks, nextVar)
  | "Lam" =>
    let AV ← formalE s "A"
    let CV ← formalE s "C"
    let AExp := expr d AV
    let CExp := expr d CV
    let ADom := domain d AV
    let CDom := domain d CV
    let bT ← body "b"
    let dT ← body "d"
    let BT ← body "B"
    let uL ← l "u"
    if !occursVar xIdx AExp && !occursVar xIdx CExp && AExp == ADom then
      return (fire .lamEq (x :: args ++ [AExp, CExp, bT, dT, BT, uL]) ks, nextVar)
    else do
      let [pA, pBody] := ks | none
      let (pAA, n1) ← proveAlpha alphaFuel AExp ADom nextVar
      let (pCC, n2) ← proveAlpha alphaFuel CExp CDom n1
      let uTerm := op .univ [uL]
      let pA' := mkEqAlpha U G AExp CExp ADom CDom uTerm uTerm pA pAA pCC (mkAlphaRefl uTerm)
      let pLam := fire .lamEq (x :: args ++ [ADom, CDom, bT, dT, BT, uL]) [pA', pBody]
      let lhs0 := op .lam [x, ADom, bT]
      let rhs0 := op .lam [x, CDom, dT]
      let ty0 := op .pi [x, ADom, BT]
      let lhs1 := op .lam [x, AExp, bT]
      let rhs1 := op .lam [x, CExp, dT]
      let ty1 := op .pi [x, AExp, BT]
      let (pL, n3) ← proveAlpha alphaFuel lhs0 lhs1 n2
      let (pR, n4) ← proveAlpha alphaFuel rhs0 rhs1 n3
      let (pT, n5) ← proveAlpha alphaFuel ty0 ty1 n4
      return (mkEqAlpha U G lhs0 rhs0 lhs1 rhs1 ty0 ty1 pLam pL pR pT, n5)
  | "Pi" =>
    let AV ← formalE s "A"
    let CV ← formalE s "C"
    let AExp := expr d AV
    let CExp := expr d CV
    let ADom := domain d AV
    let CDom := domain d CV
    let bT ← body "b"
    let dT ← body "d"
    let uL ← l "u"
    let vL ← l "v"
    if !occursVar xIdx AExp && !occursVar xIdx CExp && AExp == ADom then
      return (fire .piEq (x :: args ++ [AExp, CExp, bT, dT, uL, vL]) ks, nextVar)
    else do
      let [pA, pBody] := ks | none
      let (pAA, n1) ← proveAlpha alphaFuel AExp ADom nextVar
      let (pCC, n2) ← proveAlpha alphaFuel CExp CDom n1
      let uTerm := op .univ [uL]
      let pA' := mkEqAlpha U G AExp CExp ADom CDom uTerm uTerm pA pAA pCC (mkAlphaRefl uTerm)
      let pPi := fire .piEq (x :: args ++ [ADom, CDom, bT, dT, uL, vL]) [pA', pBody]
      let lhs0 := op .pi [x, ADom, bT]
      let rhs0 := op .pi [x, CDom, dT]
      let ty0 := op .univ [op .imax [uL, vL]]
      let lhs1 := op .pi [x, AExp, bT]
      let rhs1 := op .pi [x, CExp, dT]
      let (pL, n3) ← proveAlpha alphaFuel lhs0 lhs1 n2
      let (pR, n4) ← proveAlpha alphaFuel rhs0 rhs1 n3
      return (mkEqAlpha U G lhs0 rhs0 lhs1 rhs1 ty0 ty0 pPi pL pR (mkAlphaRefl ty0), n4)
  | "App" =>
    let [pf, pa] := ks | none
    let fT ← e "f"
    let gT ← e "g"
    let aV ← formalE s "a"
    let aT := expr d aV
    let cT ← e "c"
    let AT ← e "A"
    let BV ← formal1 s "B"
    let BT := expr (d + 1) BV
    let targetR := expr d (BV.inst aV)
    let appL := op .app [fT, aT]
    let appR := op .app [gT, cT]
    -- Try direct core.mm0 appEq when x is disjoint from G, a, c, A and substProof succeeds
    let directOk := !occursVar xIdx G && !occursVar xIdx aT && !occursVar xIdx cT && !occursVar xIdx AT
    if directOk then
      match substProof xIdx aT BT with
      | some (rT, pSub) =>
        let pApp := fire .appEq (x :: args ++ [fT, gT, aT, cT, AT, BT, rT]) [pf, pa, pSub]
        if rT == targetR then return (pApp, nextVar)
        else do
          let (pAlp, n1) ← proveAlpha alphaFuel rT targetR nextVar
          return (mkEqAlpha U G appL appR appL appR rT targetR
            pApp (mkAlphaRefl appL) (mkAlphaRefl appR) pAlp, n1)
      | none =>
        -- Fall through to binder freshening
        let base := max nextVar (max (maxVar G) (max (maxVar aT) (max (maxVar cT) (max (maxVar AT) (maxVar BT)))) + 1)
        let (B1, pB1, n1) ← freshenBinders BT base
        let xFresh := n1
        let n2 := n1 + 1
        let (BFresh, pSubX) ← substProof xIdx (.var xFresh) B1
        let piOrig := op .pi [x, AT, BT]
        let piMid := op .pi [x, AT, B1]
        let piFresh := op .pi [.var xFresh, AT, BFresh]
        let pCong := if BT == B1 then mkAlphaRefl piOrig
          else fireAlpha .alphaPiCong [x, AT, AT, BT, B1] [mkAlphaRefl AT, pB1]
        let pRen := fireAlpha .alphaPiRename [x, .var xFresh, AT, B1, BFresh] [pSubX]
        let pPi := mkAlphaTrans piOrig piMid piFresh pCong pRen
        let pf' := mkEqAlpha U G fT gT fT gT piOrig piFresh pf (mkAlphaRefl fT) (mkAlphaRefl gT) pPi
        let (rT, pSub) ← substProof xFresh aT BFresh
        let pApp := fire .appEq (.var xFresh :: args ++ [fT, gT, aT, cT, AT, BFresh, rT]) [pf', pa, pSub]
        if rT == targetR then return (pApp, n2)
        else do
          let (pAlp, n3) ← proveAlpha alphaFuel rT targetR n2
          return (mkEqAlpha U G appL appR appL appR rT targetR
            pApp (mkAlphaRefl appL) (mkAlphaRefl appR) pAlp, n3)
    else do
      let base := max nextVar (max (maxVar G) (max (maxVar aT) (max (maxVar cT) (max (maxVar AT) (maxVar BT)))) + 1)
      let (B1, pB1, n1) ← freshenBinders BT base
      let xFresh := n1
      let n2 := n1 + 1
      let (BFresh, pSubX) ← substProof xIdx (.var xFresh) B1
      let piOrig := op .pi [x, AT, BT]
      let piMid := op .pi [x, AT, B1]
      let piFresh := op .pi [.var xFresh, AT, BFresh]
      let pCong := if BT == B1 then mkAlphaRefl piOrig
        else fireAlpha .alphaPiCong [x, AT, AT, BT, B1] [mkAlphaRefl AT, pB1]
      let pRen := fireAlpha .alphaPiRename [x, .var xFresh, AT, B1, BFresh] [pSubX]
      let pPi := mkAlphaTrans piOrig piMid piFresh pCong pRen
      let pf' := mkEqAlpha U G fT gT fT gT piOrig piFresh pf (mkAlphaRefl fT) (mkAlphaRefl gT) pPi
      let (rT, pSub) ← substProof xFresh aT BFresh
      let pApp := fire .appEq (.var xFresh :: args ++ [fT, gT, aT, cT, AT, BFresh, rT]) [pf', pa, pSub]
      if rT == targetR then return (pApp, n2)
      else do
        let (pAlp, n3) ← proveAlpha alphaFuel rT targetR n2
        return (mkEqAlpha U G appL appR appL appR rT targetR
          pApp (mkAlphaRefl appL) (mkAlphaRefl appR) pAlp, n3)
  | "Beta" =>
    let [pb, pa] := ks | none
    let AV ← formalE s "A"
    let aV ← formalE s "a"
    let eV ← formal1 s "e"
    let BV ← formal1 s "B"
    let AExp := expr d AV
    let ADom := domain d AV
    let aT := expr d aV
    let eT := expr (d + 1) eV
    let BT := expr (d + 1) BV
    let targetR := expr d (eV.inst aV)
    let targetT := expr d (BV.inst aV)
    let (pa', n1) ←
      if AExp == ADom then pure (pa, nextVar)
      else do
        let (pAA, n1) ← proveAlpha alphaFuel AExp ADom nextVar
        pure (mkEqAlpha U G aT aT aT aT AExp ADom pa (mkAlphaRefl aT) (mkAlphaRefl aT) pAA, n1)
    let (rT, pSubE) ← substProof xIdx aT eT
    let (tT, pSubB) ← substProof xIdx aT BT
    let pBeta := fire .beta (x :: args ++ [ADom, aT, eT, BT, rT, tT]) [pb, pa', pSubE, pSubB]
    let lhs0 := op .app [op .lam [x, ADom, eT], aT]
    let lhs1 := op .app [op .lam [x, AExp, eT], aT]
    if lhs0 == lhs1 && rT == targetR && tT == targetT then return (pBeta, n1)
    else do
      let (pL, n2) ← proveAlpha alphaFuel lhs0 lhs1 n1
      let (pR, n3) ← proveAlpha alphaFuel rT targetR n2
      let (pT, n4) ← proveAlpha alphaFuel tT targetT n3
      return (mkEqAlpha U G lhs0 rT lhs1 targetR tT targetT pBeta pL pR pT, n4)
  | _ => none

mutual
def compileAlphaTree {env : VEnv} {U : Nat} (hs : List Term) (Γ : List VExpr)
    (nextVar : Nat) : Tree env U → Option (Proof × Nat)
  | .node p r children => do
    match r with
    | .inl _ =>
      let [.expr (.bvar i), _] := (p.concl.2 : List LVal) | none
      let pf ← nameLookup Γ i
      return (pf, nextVar)
    | .inr ⟨.inl i, u⟩ =>
      let label := (leanRows.get i).name
      let (ks, n1) ← compileAlphaList hs (under Γ label u.assign) 0 nextVar children
      compileAuthored U Γ label u.assign ks n1
    | .inr ⟨.inr o, u⟩ =>
      let (ks, n1) ← compileAlphaList hs (fun _ => some Γ) 0 nextVar children
      compileExternal U Γ hs o u.val ks n1
termination_by structural tree => tree

def compileAlphaList {env : VEnv} {U : Nat} (hs : List Term)
    (child : Nat → Option (List VExpr)) (i : Nat) (nextVar : Nat) :
    List (Tree env U) → Option (List Proof × Nat)
  | [] => some ([], nextVar)
  | t :: ts => do
    let Γ' ← child i
    let (h, n1) ← compileAlphaTree hs Γ' nextVar t
    let (rest, n2) ← compileAlphaList hs child (i + 1) n1 ts
    return (h :: rest, n2)
termination_by structural ts => ts
end

def compileAlpha {env : VEnv} {U : Nat} (hs : List Term) (publicBound : Nat)
    {Γ : List VExpr} {a b T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨Γ.length, hyps Γ, eqJ a b T⟩) :
    Option (Proof × Nat) := do
  let startVar := 1 + publicBound
  let (pf, endVar) ← compileAlphaTree hs Γ startVar
    (JudgmentCalls.emit (LeanHypotheticalCalls.layout env U) d)
  return (pf, endVar - startVar)

/-- A compiled, kernel-checked MM0 witness for a public statement (with internal dummies). -/
structure CheckedAlphaProof (sig : TermSignature) (rules : TheoremSignature)
    (publicBound : Nat) (facts : List Term) (conclusion : Term) where
  proof : Proof
  numDummies : Nat
  checked : ProofWitness.Checks sig (fun _ => none) rules
    ((.regular 7 ∅ :: List.replicate publicBound (.bound 9)) ++
      List.replicate numDummies (.bound 9))
    facts proof conclusion

/-- Compile `d` into `core.mm0` + `alpha.mm0` and keep the witness only when
`Kernel.ProofWitness.check` accepts it against the exact public statement. -/
def translateAlphaDerivation {env : VEnv} {U : Nat} {Γ : List VExpr} {a b T : VExpr}
    (d : LeanHypothetical.Derives env U ⟨Γ.length, hyps Γ, eqJ a b T⟩)
    (publicBound : Nat) (facts : List Term)
    (sig : TermSignature) (rules : TheoremSignature) :
    Option (CheckedAlphaProof sig rules publicBound facts (judgment U Γ a b T)) := do
  let (pf, numDummies) ← compileAlpha (Γ := Γ) facts publicBound d
  let ctx : Kernel.Context :=
    (.regular 7 ∅ :: List.replicate publicBound (.bound 9)) ++
      List.replicate numDummies (.bound 9)
  if hit : ProofWitness.check sig (fun _ => none) rules ctx facts pf (judgment U Γ a b T) then
    return ⟨pf, numDummies, (ProofWitness.check_iff _ _ _ _ _ _ _).mp hit⟩
  else none

/-! ## MM1 renderer for `core.mm0` + `alpha.mm0` (supports internal `.xN` dummies) -/

def renderAlphaTerm (idents : List String) (t : Term) (args : List String := []) :
    Except String String := do
  match t with
  | .var i =>
    unless args.isEmpty do throw "MM0 variable in function position"
    let some x := idents[i]? | throw s!"unbound variable {i}"
    return x
  | .term i =>
    let some name := allSymbolNames[i]? | throw s!"unknown symbol {i}"
    return if args.isEmpty then name else "(" ++ String.intercalate " " (name :: args) ++ ")"
  | .app f a => renderAlphaTerm idents f ((← renderAlphaTerm idents a []) :: args)
termination_by structural t

def renderAlphaMath (idents : List String) (t : Term) : Except String String := do
  return "$ " ++ (← renderAlphaTerm idents t) ++ " $"

def appText (indent name : String) (args children : List String) : String := Id.run do
  let mut result := "(! " ++ name
  let mut col := indent.length + result.length
  for x in args do
    if col + x.length + 1 > 100 then
      result := result ++ "\n" ++ indent ++ "  " ++ x
      col := indent.length + 2 + x.length
    else
      result := result ++ " " ++ x
      col := col + 1 + x.length
  for child in children do
    result := result ++ "\n" ++ indent ++ "  " ++ child
  return result ++ ")"

mutual
def renderAlphaProof (idents : List String) (indent : String) :
    ProofWitness → Except String String
  | .hyp i => pure s!"h{i}"
  | .theoremApp i args children => do
    let some name := allRuleNames[i]? | throw s!"unknown rule {i}"
    let xs ← args.mapM (renderAlphaMath idents)
    let ps ← renderAlphaChildren idents (indent ++ "  ") children
    return appText indent name xs ps
  | .conversion .. => throw "MM0 definition conversion outside the Lean rule signature"
termination_by structural p => p

def renderAlphaChildren (idents : List String) (indent : String) :
    List ProofWitness → Except String (List String)
  | [] => pure []
  | x :: xs => do
    return (← renderAlphaProof idents indent x) :: (← renderAlphaChildren idents indent xs)
termination_by structural ps => ps
end

/-- Render a `pub theorem` in MM1 syntax with public bound variables `{x0 .. x_{b-1}}`
and internal dummy bound variables `{.x_b .. .x_{b+d-1}}`. -/
def renderAlphaTheoremText (label : String) (publicBound numDummies : Nat)
    (facts : List Term) (conclusion : Term) (proof : ProofWitness) : Except String String := do
  let pubXs := (List.range publicBound).map fun i => s!"x{i}"
  let dumXs := (List.range numDummies).map fun i => s!"x{publicBound + i}"
  let dumDecls := dumXs.map fun x => "." ++ x
  let allDecls := pubXs ++ dumDecls
  let idents := "E" :: pubXs ++ dumXs
  let binders := if allDecls.isEmpty then "" else " {" ++ String.intercalate " " allDecls ++ ": expr}"
  let hs ← facts.zipIdx.mapM fun (f, i) => do
    return s!"\n  (h{i}: {← renderAlphaMath idents f})"
  return "pub theorem " ++ label ++ " (E: world)" ++ binders ++ String.join hs ++
    ":\n  " ++ (← renderAlphaMath idents conclusion) ++ " =\n  '" ++
    (← renderAlphaProof idents "   " proof) ++ ";\n"

mutual
/-- Count total rule-application nodes in a `ProofWitness` (proof steps). -/
def proofStepCount : ProofWitness → Nat
  | .hyp _ => 1
  | .theoremApp _ _ children => 1 + proofStepCountList children
  | .conversion _ p => 1 + proofStepCount p
termination_by structural p => p

def proofStepCountList : List ProofWitness → Nat
  | [] => 0
  | p :: ps => proofStepCount p + proofStepCountList ps
termination_by structural ps => ps
end

end Mettapedia.Languages.MM0.LeanLogic.AlphaCompiler
