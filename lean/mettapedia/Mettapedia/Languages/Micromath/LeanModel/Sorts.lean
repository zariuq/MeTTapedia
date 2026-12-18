module

public import Mettapedia.Languages.Micromath.LeanModel.Levels

/-!
# Sorts at a level, one law instance per inference

A declaration with level parameters is read under its guard: each parameter
is a natural number, and the chain covers the bound `B` computed from the
export. Every level fact is proved at the root, under the guard, by the level
calculus (`Levels`), and weakened to the depth where it is used by the
weakening laws of implication, conjunction, equality and membership. A sort
whose level has parameters is the weakening, to its depth, of the sort at the
root; a sort of a closed level is the same term at every depth, which the
substitution laws of the level operations show.

`sortEqFull` reads the judgment `Sort l ≡ Sort m : Sort (succ l)`: the sort of
`l` lies in the next sort because the chain covers `l` (`sort-in-sort`), and the
two sorts are equal because the levels are (`Universe.prove`, rule by rule).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

/-- Level `n` as a level. -/
def ofNat : Nat → VLevel
  | 0 => .zero
  | n+1 => .succ (ofNat n)

theorem lvlT_ofNat (V : Vocab) (ps : List Term) : (n : Nat) → lvlT V ps (ofNat n) = numeral V n
  | 0 => rfl
  | n+1 => by simp [ofNat, lvlT, numeral, lvlT_ofNat V ps n]

namespace Library

variable {base : Facts} (L : Library base)

/-! ## Weakening to a depth -/

/-- A fact of the root predicate holds at every depth, weakened: from
`G ⇒ φ`, `sat Γ ⇒ liftN |Γ| φ`. -/
def liftFact (R : Root base L.K.V) {φ : Term} (p : L.Truth (imp L.K.V R.G φ)) :
    (g : List Term) → L.Truth (imp L.K.V (sat L.K.V R.G g) (liftN L.K.V g.length φ))
  | [] => p
  | a :: g =>
    let w : L.Truth (lift L.K.V (imp L.K.V (sat L.K.V R.G g) (liftN L.K.V g.length φ))) := L.weaken (liftFact R p g)
    L.weakenAt (mem L.K.V (bv L.K.V) (lift L.K.V a)) (w.trans (L.liftImpAt _ _))

/-- Weakening `d` times through a binary operation with a weakening law. -/
def liftNBin (op : KOp)
    (law : ∀ a b : Term, TDeriv base (eqn (lift L.K.V (L.K.V.bin op a b)) (L.K.V.bin op (lift L.K.V a) (lift L.K.V b)))) :
    (d : Nat) → (a b : Term) →
    TDeriv base (eqn (liftN L.K.V d (L.K.V.bin op a b)) (L.K.V.bin op (liftN L.K.V d a) (liftN L.K.V d b)))
  | 0, _, _ => .refl _
  | d+1, a, b => (L.congrUn .lift (liftNBin op law d a b)).trans (law _ _)

/-- Weakening through a unary operation, from its substitution law. -/
def liftUn (op : KOp) (law : ∀ a S : Term, TDeriv base (eqn (comp L.K.V (L.K.V.un op a) S) (L.K.V.un op (comp L.K.V a S))))
    (a : Term) : TDeriv base (eqn (lift L.K.V (L.K.V.un op a)) (L.K.V.un op (lift L.K.V a))) :=
  (L.compTail _).trans ((law a (tail L.K.V)).trans (L.congrUn op (L.compTail a).symm))

/-- Weakening through a binary operation, from its substitution law. -/
def liftBin (op : KOp) (law : ∀ a b S : Term,
      TDeriv base (eqn (comp L.K.V (L.K.V.bin op a b) S) (L.K.V.bin op (comp L.K.V a S) (comp L.K.V b S))))
    (a b : Term) : TDeriv base (eqn (lift L.K.V (L.K.V.bin op a b)) (L.K.V.bin op (lift L.K.V a) (lift L.K.V b))) :=
  (L.compTail _).trans ((law a b (tail L.K.V)).trans (L.congrBin op (L.compTail a).symm (L.compTail b).symm))

/-- Weakening `d` times through a unary operation. -/
def liftNUn (op : KOp) (law : ∀ a S : Term, TDeriv base (eqn (comp L.K.V (L.K.V.un op a) S) (L.K.V.un op (comp L.K.V a S)))) :
    (d : Nat) → (a : Term) → TDeriv base (eqn (liftN L.K.V d (L.K.V.un op a)) (L.K.V.un op (liftN L.K.V d a)))
  | 0, _ => .refl _
  | d+1, a => (L.congrUn .lift (liftNUn op law d a)).trans (L.liftUn op law _)

/-- A term that every substitution leaves unchanged is unchanged by weakening. -/
def liftNClosed {t : Term} (h : ∀ S, TDeriv base (eqn (comp L.K.V t S) t)) :
    (d : Nat) → TDeriv base (eqn (liftN L.K.V d t) t)
  | 0 => .refl _
  | d+1 => (L.congrUn .lift (liftNClosed h d)).trans ((L.compTail t).trans (h _))

/-- A term that every substitution leaves unchanged, as far as its proofs go,
is unchanged by weakening. -/
def liftNClosedOpt {t : Term} (h : (S : Term) → Option (TDeriv base (eqn (comp L.K.V t S) t))) :
    (d : Nat) → Option (TDeriv base (eqn (liftN L.K.V d t) t))
  | 0 => some (.refl _)
  | d+1 => do
    let p ← liftNClosedOpt h d
    let c ← h (tail L.K.V)
    return (L.congrUn .lift p).trans ((L.compTail t).trans c)

/-- Weakening respects equations. -/
def liftNCongr {a b : Term} (e : TDeriv base (eqn a b)) : (d : Nat) → TDeriv base (eqn (liftN L.K.V d a) (liftN L.K.V d b))
  | 0 => e
  | d+1 => L.congrUn .lift (liftNCongr e d)

/-- A reading weakened to a depth. -/
def liftReadR (d : Nat) (a b t : Term) :
    TDeriv base (eqn (liftN L.K.V d (conj L.K.V (equ L.K.V a b) (mem L.K.V a t)))
      (conj L.K.V (equ L.K.V (liftN L.K.V d a) (liftN L.K.V d b)) (mem L.K.V (liftN L.K.V d a) (liftN L.K.V d t)))) :=
  (L.liftNBin .and L.liftAndAt d _ _).trans
    (L.congrBin .and (L.liftNBin .eq L.liftEqAt d a b) (L.liftNBin .mem L.liftInAt d a t))

/-- A guarded truth whose formula is rewritten by an equation. -/
def reImp {g φ ψ : Term} (p : L.Truth (imp L.K.V g φ)) (h : TDeriv base (eqn φ ψ)) : L.Truth (imp L.K.V g ψ) :=
  p.trans (L.congrBin .imp (.refl g) h)

/-! ## Level facts of a declaration -/

variable (Lv : LevelLaws base L.K)

/-- The levels of the declaration being compiled: its root environment, its
root predicate, the terms of its parameters, the naturality of each under the
root predicate, and the chain with its bound. A monomorphic declaration has no
parameters; its chain, if any, comes from its guard or from `chain-one`. -/
structure LevelCtx where
  ρ0 : Option LevelEnv
  R : Root base L.K.V
  ps : List Term
  nparams : Nat
  natP : (i : Nat) → Option (L.Truth (imp L.K.V R.G (natT L.K.V (ps.getD i (falsity L.K.V)))))
  bound : VLevel
  chain : Option (L.Truth (imp L.K.V R.G (chainT L.K.V (lvlT L.K.V ps bound))))

variable {L} (C : LevelCtx L)

/-- The facts of the parameters before any case is decided. -/
def LevelCtx.facts : (i : Nat) → Option (ParamFacts L C.ps C.R.G i) :=
  fun i => (C.natP i).map fun n => ⟨n, none⟩

/-- A level is natural under the root predicate. -/
def LevelCtx.nat (x : VLevel) : Option (L.Truth (imp L.K.V C.R.G (natT L.K.V (lvlT L.K.V C.ps x)))) :=
  L.natL Lv C.R.G C.facts x

/-- Two levels are equal under the root predicate. -/
def LevelCtx.eq (x y : VLevel) : Option (L.Truth (readE L.K.V C.R.G (lvlT L.K.V C.ps x) (lvlT L.K.V C.ps y))) :=
  L.eqProof Lv C.nparams C.R.G C.natP x y

/-- A level is below another under the root predicate. -/
def LevelCtx.le (x y : VLevel) :
    Option (L.Truth (imp L.K.V C.R.G (subsetT L.K.V (lvlT L.K.V C.ps x) (lvlT L.K.V C.ps y)))) :=
  L.leProof Lv C.nparams C.R.G C.natP x y

variable (Sr : SortLaws base L.K)

/-- The chain covers a level below the bound. -/
def LevelCtx.chainFor (x : VLevel) : Option (L.Truth (imp L.K.V C.R.G (chainT L.K.V (lvlT L.K.V C.ps x)))) := do
  let c ← C.chain
  let le ← C.le Lv x C.bound
  return L.mp (L.mp (L.K.truthAt Sr.chainMono (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps x, lvlT L.K.V C.ps C.bound])) c) le

/-- `Sort x : Sort (succ x)` at the root, for a level the chain covers. -/
def LevelCtx.sortInSort (x : VLevel) :
    Option (L.Truth (readR L.K.V C.R.G (sortOfT L.K.V (lvlT L.K.V C.ps x)) (sortOfT L.K.V (lvlT L.K.V C.ps x))
      (sortOfT L.K.V (succT L.K.V (lvlT L.K.V C.ps x))))) := do
  let c ← C.chain
  let nx ← C.nat Lv x
  let nb ← C.nat Lv C.bound
  let le ← C.le Lv (.succ x) C.bound
  let m := L.leMemAt Lv nx nb le
  let N := lvlT L.K.V C.ps C.bound
  return L.mp (L.mp (L.mp (L.K.truthAt Sr.sortInSort (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps x, N])) c) nx) m

/-! ## Sorts at the root and at a depth -/

/-- The sort of a level at depth `d` below the root. -/
abbrev LevelCtx.sortAt (d : Nat) (l : VLevel) : Option Term := sortTerm L.K.V (LevelEnv.at C.ρ0 d) l

/-- The sort of a level at the root is the sort of its level term. -/
def LevelCtx.sortOfLevel (l : VLevel) (t : Term) :
    Option (L.Truth (readE L.K.V C.R.G (sortOfT L.K.V (lvlT L.K.V C.ps l)) t)) :=
  match levelNat l with
  | some 0 =>
    if h : t = two L.K.V then do
      let e ← C.eq Lv l .zero
      let z := L.K.truthAt Sr.sortZero (Args.ofList 1 [C.R.G])
      let s : L.Truth (readE L.K.V C.R.G (sortOfT L.K.V (lvlT L.K.V C.ps l)) (sortOfT L.K.V (falsity L.K.V))) :=
        L.mp (L.K.truthAt Sr.congSort (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps l, falsity L.K.V])) e
      return h ▸ L.transEq s z
    else none
  | some n =>
    if h : t = sortOfT L.K.V (numeral L.K.V n) then do
      let e ← C.eq Lv l (ofNat n)
      let e' : L.Truth (readE L.K.V C.R.G (lvlT L.K.V C.ps l) (numeral L.K.V n)) := lvlT_ofNat L.K.V C.ps n ▸ e
      let s := L.mp (L.K.truthAt Sr.congSort (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps l, numeral L.K.V n])) e'
      return h ▸ s
    else none
  | none =>
    if h : t = sortOfT L.K.V (lvlT L.K.V C.ps l) then some (h ▸ L.reflE C.R.G _) else none

/-- A closed level term does not depend on the context. -/
def lvlClosed (ps : List Term) : (x : VLevel) → Option ((S : Term) →
    TDeriv base (eqn (comp L.K.V (lvlT L.K.V ps x) S) (lvlT L.K.V ps x)))
  | .zero => some fun S => L.K.eqnAt Lv.compFalse (Args.ofList 1 [S])
  | .succ x => (lvlClosed ps x).map fun h S =>
      (L.K.eqnAt Lv.compSucc (Args.ofList 2 [lvlT L.K.V ps x, S])).trans (L.congrUn .succ (h S))
  | .max a b => do
    let ha ← lvlClosed ps a
    let hb ← lvlClosed ps b
    return fun S => (L.K.eqnAt Lv.compJoin (Args.ofList 3 [lvlT L.K.V ps a, lvlT L.K.V ps b, S])).trans
      (L.congrBin .join (ha S) (hb S))
  | .imax a b => do
    let ha ← lvlClosed ps a
    let hb ← lvlClosed ps b
    return fun S => (L.K.eqnAt Lv.compImax (Args.ofList 3 [lvlT L.K.V ps a, lvlT L.K.V ps b, S])).trans
      (L.congrBin .imax (ha S) (hb S))
  | .param _ => none

/-- A sort at the root, weakened to depth `d`, is the sort at depth `d`. -/
def liftSortTo (d : Nat) (l : VLevel) (t0 td : Term) : Option (TDeriv base (eqn (liftN L.K.V d t0) td)) :=
  match levelNat l with
  | some 0 =>
    if h : t0 = two L.K.V ∧ td = two L.K.V then
      some (h.1 ▸ h.2 ▸ L.liftNClosed (fun S => L.compTwoAt S) d)
    else none
  | some n =>
    if h : t0 = sortOfT L.K.V (numeral L.K.V n) ∧ td = sortOfT L.K.V (numeral L.K.V n) then
      some (h.1 ▸ h.2 ▸ L.liftNClosed (fun S => L.sortClosed Lv Sr n S) d)
    else none
  | none =>
    if h : liftN L.K.V d t0 = td then some (h ▸ .refl _) else none

/-- `Sort l : Sort (succ l)` at the root, for a level the chain covers. -/
def LevelCtx.sortInSortRoot (l : VLevel) (tl ts : Term) : Option (L.Truth (readR L.K.V C.R.G tl tl ts)) :=
  match levelNat l with
  | some 0 =>
    if h : tl = two L.K.V ∧ ts = sortOfT L.K.V (succT L.K.V (falsity L.K.V)) then
      let one := L.K.truthAt Sr.chainOne (Args.ofList 1 [C.R.G])
      let n0 := L.natZeroAt Lv C.R.G
      let m := L.leMemAt Lv n0 (L.natSuccAt Lv n0) (L.leReflAt Lv C.R.G (succT L.K.V (falsity L.K.V)))
      let p : L.Truth (readR L.K.V C.R.G (sortOfT L.K.V (falsity L.K.V)) (sortOfT L.K.V (falsity L.K.V))
          (sortOfT L.K.V (succT L.K.V (falsity L.K.V)))) :=
        L.mp (L.mp (L.mp (L.K.truthAt Sr.sortInSort
          (Args.ofList 3 [C.R.G, falsity L.K.V, succT L.K.V (falsity L.K.V)])) one) n0) m
      let z : L.Truth (readE L.K.V C.R.G (sortOfT L.K.V (falsity L.K.V)) (two L.K.V)) :=
        L.K.truthAt Sr.sortZero (Args.ofList 1 [C.R.G])
      -- rewrite both sides of `sortOf ∅` to `two`
      let p2 := L.symmFull (L.transFull (L.symmFull (L.transFull p z)) z)
      some (by rw [h.1, h.2]; exact p2)
    else none
  | some n =>
    if h : tl = sortOfT L.K.V (numeral L.K.V n) ∧ ts = sortOfT L.K.V (succT L.K.V (numeral L.K.V n)) then
      (C.sortInSort Lv Sr (ofNat n)).map fun p => by rw [h.1, h.2, ← lvlT_ofNat L.K.V C.ps n]; exact p
    else none
  | none =>
    if h : tl = sortOfT L.K.V (lvlT L.K.V C.ps l) ∧ ts = sortOfT L.K.V (succT L.K.V (lvlT L.K.V C.ps l)) then
      (C.sortInSort Lv Sr l).map fun p => by rw [h.1, h.2]; exact p
    else none

/-- `Sort l ≡ Sort m : Sort (succ l)` at the root. -/
def LevelCtx.sortEqRoot (l m : VLevel) (tl tm ts : Term) : Option (L.Truth (readR L.K.V C.R.G tl tm ts)) := do
  let inS ← C.sortInSortRoot Lv Sr l tl ts
  if h : tl = tm then return h ▸ inS
  let el ← C.sortOfLevel Lv Sr l tl
  let em ← C.sortOfLevel Lv Sr m tm
  let e ← C.eq Lv l m
  let s := L.mp (L.K.truthAt Sr.congSort (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps l, lvlT L.K.V C.ps m])) e
  return L.transFull inS (L.transEq (L.transEq (L.symmEq el) s) em)

/-- The equation reading of `Sort l ≡ Sort m` at the root. -/
def LevelCtx.sortEqnRoot (l m : VLevel) (tl tm : Term) : Option (L.Truth (readE L.K.V C.R.G tl tm)) := do
  if h : tl = tm then return h ▸ L.reflE C.R.G tl
  let el ← C.sortOfLevel Lv Sr l tl
  let em ← C.sortOfLevel Lv Sr m tm
  let e ← C.eq Lv l m
  let s := L.mp (L.K.truthAt Sr.congSort (Args.ofList 3 [C.R.G, lvlT L.K.V C.ps l, lvlT L.K.V C.ps m])) e
  return L.transEq (L.transEq (L.symmEq el) s) em

/-- A root reading weakened to the depth of a context, with its terms moved to
that depth. -/
def LevelCtx.atDepthR (g : List Term) {a b t a' b' t' : Term} (p : L.Truth (readR L.K.V C.R.G a b t))
    (ha : TDeriv base (eqn (liftN L.K.V g.length a) a')) (hb : TDeriv base (eqn (liftN L.K.V g.length b) b'))
    (ht : TDeriv base (eqn (liftN L.K.V g.length t) t')) : L.Truth (readR L.K.V (sat L.K.V C.R.G g) a' b' t') :=
  let q := L.reImp (L.liftFact C.R p g) (L.liftReadR g.length a b t)
  L.reR q ha hb ht

/-- A root equation reading weakened to the depth of a context. -/
def LevelCtx.atDepthE (g : List Term) {a b a' b' : Term} (p : L.Truth (readE L.K.V C.R.G a b))
    (ha : TDeriv base (eqn (liftN L.K.V g.length a) a')) (hb : TDeriv base (eqn (liftN L.K.V g.length b) b')) :
    L.Truth (readE L.K.V (sat L.K.V C.R.G g) a' b') :=
  let q := L.reImp (L.liftFact C.R p g) (L.liftNBin .eq L.liftEqAt g.length a b)
  L.reE q ha hb

/-! ## Sorts at a depth -/

/-- `Sort l ≡ Sort m : Sort (succ l)` at the depth of a context. -/
def LevelCtx.sortEqFull (g : List Term) (l m : VLevel) (tl tm ts : Term) :
    Option (L.Truth (readR L.K.V (sat L.K.V C.R.G g) tl tm ts)) := do
  let tl0 ← C.sortAt 0 l
  let tm0 ← C.sortAt 0 m
  let ts0 ← C.sortAt 0 (.succ l)
  let p ← C.sortEqRoot Lv Sr l m tl0 tm0 ts0
  let el ← L.liftSortTo Lv Sr g.length l tl0 tl
  let em ← L.liftSortTo Lv Sr g.length m tm0 tm
  let es ← L.liftSortTo Lv Sr g.length (.succ l) ts0 ts
  return C.atDepthR g p el em es

/-- The sorts of two equal levels are equal at the depth of a context. -/
def LevelCtx.convSort (g : List Term) (l m : VLevel) (tl tm : Term) :
    Option (L.Truth (readE L.K.V (sat L.K.V C.R.G g) tl tm)) := do
  if h : tl = tm then return h ▸ L.reflE _ tl
  let tl0 ← C.sortAt 0 l
  let tm0 ← C.sortAt 0 m
  let p ← C.sortEqnRoot Lv Sr l m tl0 tm0
  let el ← L.liftSortTo Lv Sr g.length l tl0 tl
  let em ← L.liftSortTo Lv Sr g.length m tm0 tm
  return C.atDepthE g p el em

/-! ## Products -/

/-- The level of a sort at depth `d`, as the product law reads it: a closed
level is its numeral, a level with parameters its root term weakened. -/
def LevelCtx.lvlAt (d : Nat) (x : VLevel) : Term :=
  match levelNat x with
  | some n => numeral L.K.V n
  | none => liftN L.K.V d (lvlT L.K.V C.ps x)

/-- A closed level is its numeral; a level with parameters stays. -/
def fold (x : VLevel) : VLevel :=
  match levelNat x with
  | some n => ofNat n
  | none => x

/-- Weakening through `sortOf`, `nat`, `chain`, `join` and `imax`. -/
def liftSortOf (Sr : SortLaws base L.K) := L.liftNUn .sortOf fun a S => L.K.eqnAt Sr.compSort (Args.ofList 2 [a, S])
def liftNat := L.liftNUn .nat fun a S => L.K.eqnAt Lv.compNat (Args.ofList 2 [a, S])
def liftChain (Sr : SortLaws base L.K) := L.liftNUn .chain fun a S => L.K.eqnAt Sr.compChain (Args.ofList 2 [a, S])
def liftJoin := L.liftNBin .join (L.liftBin .join fun a b S => L.K.eqnAt Lv.compJoin (Args.ofList 3 [a, b, S]))
def liftImax := L.liftNBin .imax (L.liftBin .imax fun a b S => L.K.eqnAt Lv.compImax (Args.ofList 3 [a, b, S]))

/-- The level term at depth `d` is the root term weakened (closed levels are
unchanged by weakening). -/
def LevelCtx.lvlAtLift (d : Nat) (x : VLevel) :
    Option (TDeriv base (eqn (liftN L.K.V d (lvlT L.K.V C.ps (fold x))) (C.lvlAt d x))) :=
  match h : levelNat x with
  | some n =>
    have e : fold x = ofNat n := by simp [fold, h]
    have e2 : C.lvlAt d x = numeral L.K.V n := by simp [LevelCtx.lvlAt, h]
    some (by rw [e, e2, lvlT_ofNat]; exact L.liftNClosed (fun S => L.numeralClosed Lv n S) d)
  | none =>
    have e : fold x = x := by simp [fold, h]
    have e2 : C.lvlAt d x = liftN L.K.V d (lvlT L.K.V C.ps x) := by simp [LevelCtx.lvlAt, h]
    some (by rw [e, e2]; exact .refl _)

/-- A level at depth `d` is natural. -/
def LevelCtx.natAt (g : List Term) (x : VLevel) :
    Option (L.Truth (imp L.K.V (sat L.K.V C.R.G g) (natT L.K.V (C.lvlAt g.length x)))) := do
  let n ← C.nat Lv (fold x)
  let e ← C.lvlAtLift Lv g.length x
  return L.reImp (L.liftFact C.R n g) ((L.liftNat Lv g.length _).trans (L.congrUn .nat e))

/-- The sort of a level at depth `d` above zero is the sort of its level term at
that depth (unguarded). -/
def LevelCtx.sortIsSortOf (d : Nat) (x : VLevel) (t : Term) :
    Option (TDeriv base (eqn t (sortOfT L.K.V (C.lvlAt d x)))) :=
  match h : levelNat x with
  | some 0 => none
  | some n =>
    if ht : t = sortOfT L.K.V (numeral L.K.V n) then
      some (by rw [ht]; simp only [LevelCtx.lvlAt, h]; exact .refl _)
    else none
  | none =>
    if ht : t = liftN L.K.V d (sortOfT L.K.V (lvlT L.K.V C.ps x)) then
      some (by rw [ht]; simp only [LevelCtx.lvlAt, h]; exact L.liftSortOf Sr d _)
    else none

/-- A product at levels `u` and `v` whose body is not a proposition: it lies in
the sort of `imax u v` (`pi-r-sort`, which decides both cases of `imax`). -/
def LevelCtx.piSort (g : List Term) (u v : VLevel) {A A' B B' tu tv : Term} (t : Term)
    (ha : L.Truth (readR L.K.V (sat L.K.V C.R.G g) A A' tu))
    (hb : L.Truth (readR L.K.V (sat L.K.V C.R.G (A :: g)) B B' tv)) :
    Option (L.Truth (readR L.K.V (sat L.K.V C.R.G g) (pi L.K.V A B) (pi L.K.V A' B') t)) := do
  let d := g.length
  let G := sat L.K.V C.R.G g
  let u' := C.lvlAt d u
  let v' := C.lvlAt d v
  -- the domain, in the sort of u'
  let ha' : L.Truth (readR L.K.V G A A' (sortOfT L.K.V u')) ←
    match levelNat u with
    | some 0 =>
      if htu : tu = two L.K.V ∧ u' = falsity L.K.V then
        let z : L.Truth (readE L.K.V G (sortOfT L.K.V (falsity L.K.V)) (two L.K.V)) :=
          L.K.truthAt Sr.sortZero (Args.ofList 1 [G])
        some (by rw [htu.2]; exact L.conv (L.symmEq z) (htu.1 ▸ ha))
      else none
    | _ => (C.sortIsSortOf Sr d u tu).map (L.retype ha)
  -- the body, in the sort of v' weakened past the binder
  let hb' : L.Truth (readR L.K.V (sat L.K.V C.R.G (A :: g)) B B' (lift L.K.V (sortOfT L.K.V v'))) ←
    match hv : levelNat v with
    | some 0 => none
    | some n =>
      if htv : tv = sortOfT L.K.V (numeral L.K.V n) then
        have e : v' = numeral L.K.V n := by simp [v', LevelCtx.lvlAt, hv]
        some (by
          rw [e]; rw [htv] at hb
          exact L.retype hb (L.liftNClosed (d := 1) (fun S => L.sortClosed Lv Sr n S)).symm)
      else none
    | none =>
      if htv : tv = liftN L.K.V (d + 1) (sortOfT L.K.V (lvlT L.K.V C.ps v)) then
        have e : v' = liftN L.K.V d (lvlT L.K.V C.ps v) := by simp [v', LevelCtx.lvlAt, hv]
        some (by
          rw [e]; rw [htv] at hb
          exact L.retype hb (L.congrUn .lift (L.liftSortOf Sr d _)))
      else none
  -- the levels: natural, and covered by the chain
  let nu ← C.natAt Lv g u
  let nv ← C.natAt Lv g v
  let c0 ← C.chainFor Lv Sr (.max (fold u) (fold v))
  let eu ← C.lvlAtLift Lv d u
  let ev ← C.lvlAtLift Lv d v
  let hc : L.Truth (imp L.K.V G (chainT L.K.V (joinT L.K.V u' v'))) :=
    L.reImp (L.liftFact C.R c0 g) ((L.liftChain Sr d _).trans (L.congrUn .chain ((L.liftJoin Lv d _ _).trans
      (L.congrBin .join eu ev))))
  let p := L.piSortFull C.R Sr g nu nv hc ha' hb'
  -- the sort of `imax u' v'`, as the sort of `imax u v` at depth d
  match hk : levelNat (.imax u v) with
  | some k =>
    match hu : levelNat u, hv : levelNat v with
    | some a, some b =>
      have e1 : u' = numeral L.K.V a := by simp [u', LevelCtx.lvlAt, hu]
      have e2 : v' = numeral L.K.V b := by simp [v', LevelCtx.lvlAt, hv]
      let e ← L.eqProof Lv (ps := C.ps) 0 G (fun _ => none) (.imax (ofNat a) (ofNat b)) (ofNat k)
      let e' : L.Truth (readE L.K.V G (imaxT L.K.V (numeral L.K.V a) (numeral L.K.V b)) (numeral L.K.V k)) := by
        simpa [lvlT, lvlT_ofNat] using e
      let s : L.Truth (readE L.K.V G (sortOfT L.K.V (imaxT L.K.V u' v')) (sortOfT L.K.V (numeral L.K.V k))) := by
        rw [e1, e2]
        exact L.mp (L.K.truthAt Sr.congSort (Args.ofList 3 [G, imaxT L.K.V (numeral L.K.V a) (numeral L.K.V b),
          numeral L.K.V k])) e'
      if ht : t = sortOfT L.K.V (numeral L.K.V k) then return ht ▸ L.conv s p else none
    | _, _ => none
  | none =>
    -- the folded product level at depth d, then the conversion to `imax u v`
    let w := VLevel.imax (fold u) (fold v)
    let tw := liftN L.K.V d (sortOfT L.K.V (lvlT L.K.V C.ps w))
    let br : TDeriv base (eqn tw (sortOfT L.K.V (imaxT L.K.V u' v'))) :=
      (L.liftSortOf Sr d _).trans (L.congrUn .sortOf ((L.liftImax Lv d _ _).trans (L.congrBin .imax eu ev)))
    let q := L.retype p br.symm
    if ht : t = tw then return ht ▸ q
    let tw' ← C.sortAt d w
    if hw : tw' = tw then
      let cv ← C.convSort Lv Sr g w (.imax u v) tw' t
      return L.conv (hw ▸ cv) q
    else none

end Library

end Mettapedia.Languages.Micromath.LeanModel
