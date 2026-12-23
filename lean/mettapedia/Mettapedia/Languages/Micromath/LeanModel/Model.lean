module

public import Mettapedia.Languages.Micromath.Setup
public import Mettapedia.Languages.Micromath.LeanModel.Laws
public import Lean4Lean.Theory.Telescope

/-!
# The Aczel model of Lean's core in Micromath

`tr` reads a `VExpr` as a Micromath term: a de Bruijn variable `i` is
`ctxLift^i bvar0`, `Prop` is `two` and `Sort (n+1)` is the next universe of
`Sort n`, abstraction, product and application are `leanLam`, `leanPi` and
`leanApp`, and a constant is the term of its value. Universe parameters are
outside this fragment, and so is every sort above Prop when the dump has no
universes, so `tr` is partial.

The reading of a judgment in a context is an implication from the context
predicate `sat`. `Library` holds every proved law of the C library, checked
against its template, with instances at given arguments.

`instPush` and `shiftPush` turn Lean's substitution into Micromath's: the
explicit substitution `comp(e, S)` equals the term of the substituted
expression, one substitution law per node. Each returns the target term with
a proof that it is the translation of the substituted expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

/-! ## Terms -/

section Builders
variable (V : Vocab)
abbrev imp (a b : Term) : Term := V.bin .imp a b
abbrev conj (a b : Term) : Term := V.bin .and a b
abbrev equ (a b : Term) : Term := V.bin .eq a b
abbrev mem (a b : Term) : Term := V.bin .mem a b
abbrev comp (a b : Term) : Term := V.bin .comp a b
abbrev pair (a b : Term) : Term := V.bin .pair a b
abbrev app (a b : Term) : Term := V.bin .app a b
abbrev lam (a b : Term) : Term := V.bin .lam a b
abbrev pi (a b : Term) : Term := V.bin .pi a b
abbrev lett (a b : Term) : Term := V.bin .lett a b
abbrev lift (a : Term) : Term := V.un .lift a
abbrev every (a : Term) : Term := V.un .all a
abbrev round (a : Term) : Term := V.un .round a
abbrev next (a : Term) : Term := V.un .next a
abbrev trunc (a : Term) : Term := V.un .trunc a
abbrev sum (a b : Term) : Term := V.bin .sum a b
abbrev sigma (a b : Term) : Term := V.bin .sigma a b
abbrev bv : Term := V.c .bvar0
abbrev two : Term := V.c .two
/-- The empty set: the proof of every proposition, and the empty type. -/
abbrev falsity : Term := V.c .falsity
abbrev ctxId : Term := V.c .ctxId
abbrev tail : Term := V.c .ctxTail
abbrev notT (a : Term) : Term := V.un .not a
abbrev natT (a : Term) : Term := V.un .nat a
abbrev succT (a : Term) : Term := V.un .succ a
abbrev joinT (a b : Term) : Term := V.bin .join a b
abbrev predT (a : Term) : Term := V.un .pred a
abbrev subsetT (a b : Term) : Term := V.bin .subset a b
abbrev imaxT (a b : Term) : Term := V.bin .imax a b
abbrev sortOfT (a : Term) : Term := V.un .sortOf a
abbrev chainT (a : Term) : Term := V.un .chain a

/-- The full reading of `Γ ⊢ e ≡ e' : T` under the context predicate `g`. -/
abbrev readR (g e e' t : Term) : Term := imp V g (conj V (equ V e e') (mem V e t))
/-- The equation reading of `Γ ⊢ e ≡ e' : T`. -/
abbrev readE (g e e' : Term) : Term := imp V g (equ V e e')

/-- De Bruijn variable `i`. -/
def lifts : Nat → Term
  | 0 => bv V
  | i+1 => lift V (lifts i)

/-- A term weakened past `n` binders. -/
def liftN : Nat → Term → Term
  | 0, t => t
  | n+1, t => lift V (liftN n t)

/-- `⇑^k S`: a substitution moved under `k` binders. -/
def ups (S : Term) : Nat → Term
  | 0 => S
  | k+1 => pair V (bv V) (lift V (ups S k))

/-- The context predicate of a translated context, innermost type first, over
the predicate `G` of the empty context: `true`, or the guard of a polymorphic
declaration. -/
def sat (G : Term) : List Term → Term
  | [] => G
  | a :: g => conj V (mem V (bv V) (lift V a)) (lift V (sat G g))

/-- Level `n` as a term: zero is the empty set, then successors. -/
def numeral : Nat → Term
  | 0 => falsity V
  | n+1 => succT V (numeral n)
end Builders

theorem lifts_eq (V : Vocab) : (i : Nat) → lifts V i = liftN V i (bv V)
  | 0 => rfl
  | i+1 => by simp [lifts, liftN, lifts_eq V i]

theorem liftN_add (V : Vocab) (t : Term) : (m n : Nat) → liftN V m (liftN V n t) = liftN V (m + n) t
  | 0, n => by simp [liftN]
  | m+1, n => by rw [Nat.add_right_comm]; simp [liftN, liftN_add V t m n]

/-- The predicate of a context is that of its inner part over that of its outer part. -/
theorem sat_append (V : Vocab) (G : Term) (g : List Term) : (d : List Term) → sat V G (d ++ g) = sat V (sat V G g) d
  | [] => rfl
  | a :: d => by simp only [List.cons_append, sat, sat_append V G g d]

/-! ## Translation -/

/-- The natural number that a closed level denotes. -/
def levelNat : VLevel → Option Nat
  | .zero => some 0
  | .succ l => (levelNat l).map (· + 1)
  | .max l m => do return max (← levelNat l) (← levelNat m)
  | .imax l m => do
    let a ← levelNat l
    let b ← levelNat m
    return if b = 0 then 0 else max a b
  | .param _ => none

/-- The levels of a polymorphic declaration: the number of binders below its
root, and the term of each level parameter at the root. -/
structure LevelEnv where
  depth : Nat
  params : List Term

/-- One binder deeper. -/
def LevelEnv.under (ρ : Option LevelEnv) : Option LevelEnv := ρ.map fun e => ⟨e.depth + 1, e.params⟩

/-- `n` binders below the root's level environment. -/
def LevelEnv.at (ρ : Option LevelEnv) (n : Nat) : Option LevelEnv := ρ.map fun e => ⟨e.depth + n, e.params⟩

@[simp] theorem LevelEnv.under_none : LevelEnv.under none = none := rfl

@[simp] theorem LevelEnv.at_none (n : Nat) : LevelEnv.at none n = none := rfl

theorem LevelEnv.under_at (ρ : Option LevelEnv) (n : Nat) : LevelEnv.under (LevelEnv.at ρ n) = LevelEnv.at ρ (n + 1) := by
  cases ρ <;> rfl

theorem LevelEnv.at_zero (ρ : Option LevelEnv) : LevelEnv.at ρ 0 = ρ := by
  cases ρ <;> rfl

theorem LevelEnv.at_at (ρ : Option LevelEnv) (m n : Nat) : LevelEnv.at (LevelEnv.at ρ m) n = LevelEnv.at ρ (m + n) := by
  cases ρ <;> simp [LevelEnv.at, Nat.add_assoc]

theorem LevelEnv.at_of {ρ : Option LevelEnv} {r : LevelEnv} (h : LevelEnv.at ρ 0 = some r) (n : Nat) :
    LevelEnv.at ρ n = some ⟨r.depth + n, r.params⟩ := by
  rw [LevelEnv.at_zero] at h; subst h; rfl

theorem LevelEnv.at_under (ρ : Option LevelEnv) (j n : Nat) :
    LevelEnv.at ρ (j + 1 + n) = LevelEnv.under (LevelEnv.at ρ (j + n)) := by
  rw [LevelEnv.under_at, Nat.add_right_comm]

/-- The term of a level over the terms of the parameters: zero is the empty
set, `succ` the successor, `max` the union, and `imax` the level operation. -/
def trLevel (V : Vocab) (ps : List Term) : VLevel → Option Term
  | .zero => some (falsity V)
  | .succ l => (trLevel V ps l).map (succT V)
  | .max a b => do return joinT V (← trLevel V ps a) (← trLevel V ps b)
  | .imax a b => do return imaxT V (← trLevel V ps a) (← trLevel V ps b)
  | .param i => ps[i]?

/-- The term of a sort: `Prop` is `two`; a closed level above zero gives the
sort of its numeral, closed; a level with parameters gives the sort of its
term, read at the root and weakened to the depth. Sorts above Prop need the
dump's sorts. -/
def sortTerm (V : Vocab) (ρ : Option LevelEnv) (l : VLevel) : Option Term :=
  match levelNat l with
  | some 0 => some (two V)
  | some n => if V.sorts = true then some (sortOfT V (numeral V n)) else none
  | none =>
    match ρ with
    | some e => if V.sorts = true then (trLevel V e.params l).map fun t => liftN V e.depth (sortOfT V t) else none
    | none => none

theorem sortTerm_of_zero (V : Vocab) (ρ : Option LevelEnv) {l : VLevel} (h : levelNat l = some 0) :
    sortTerm V ρ l = some (two V) := by
  simp [sortTerm, h]

/-- A polymorphic constant: the number of its level parameters, the term of its
value over them (projections of `X`), and the term of each closed instance. -/
structure PolyTerm where
  uvars : Nat
  val : Term
  closed : List VLevel → Option Term

/-- Constants: the term of each monomorphic declaration's value, and each
polymorphic declaration. -/
structure Consts where
  mono : Lean.Name → Option Term
  poly : Lean.Name → Option PolyTerm

/-- The packed terms of a list of levels, as a law packs its arguments. -/
def packLevels (V : Vocab) (n : Nat) (ts : List Term) : Term := (Args.ofList n ts).packed V

/-- A polymorphic constant at levels `ls`: its closed instance when every level
is closed; otherwise its value applied to the packed terms of the levels at the
root, weakened to the depth. -/
def instTerm (V : Vocab) (ρ : Option LevelEnv) (p : PolyTerm) (ls : List VLevel) : Option Term :=
  if ls.length = p.uvars then
    if ls.all fun l => (levelNat l).isSome then p.closed ls
    else match ρ with
      | some e => (ls.mapM (trLevel V e.params)).map fun ts =>
          liftN V e.depth (.node p.val (packLevels V p.uvars ts) (packLevels V p.uvars ts))
      | none => none
  else none

/-- The term of an expression in a level environment. -/
def tr (V : Vocab) (cs : Consts) : Option LevelEnv → VExpr → Option Term
  | _, .bvar i => some (lifts V i)
  | ρ, .sort l => sortTerm V ρ l
  | _, .const c [] => cs.mono c
  | ρ, .const c (l :: ls) => (cs.poly c).bind fun p => instTerm V ρ p (l :: ls)
  | ρ, .app f a => do return app V (← tr V cs ρ f) (← tr V cs ρ a)
  | ρ, .lam A b => do return lam V (← tr V cs ρ A) (← tr V cs (LevelEnv.under ρ) b)
  | ρ, .forallE A b => do return pi V (← tr V cs ρ A) (← tr V cs (LevelEnv.under ρ) b)

/-- The terms of a context below the root environment `ρ`: each type at its
own depth. -/
def trCtx (V : Vocab) (cs : Consts) (ρ : Option LevelEnv) : List VExpr → Option (List Term)
  | [] => some []
  | A :: g => do return (← tr V cs (LevelEnv.at ρ g.length) A) :: (← trCtx V cs ρ g)

/-! ## The library -/

/-- The laws of the menagerie of inductive types, present when the dump
defines it. -/
structure MenLaws (base : Facts) (K : Kit base) where
  truncForm : TDeriv base (eqn K.V.T (Laws.truncForm.formal K.V))
  truncIntro : TDeriv base (eqn K.V.T (Laws.truncIntro.formal K.V))
  truncElim : TDeriv base (eqn K.V.T (Laws.truncElim.formal K.V))
  sumInl : TDeriv base (eqn K.V.T (Laws.sumInl.formal K.V))
  sumInr : TDeriv base (eqn K.V.T (Laws.sumInr.formal K.V))
  sigmaPair : TDeriv base (eqn K.V.T (Laws.sigmaPair.formal K.V))
  unitIntro : TDeriv base (eqn K.V.T (Laws.unitIntro.formal K.V))
  piSum : TDeriv base (eqn K.V.T (Laws.piSum.formal K.V))
  piSigma : TDeriv base (eqn K.V.T (Laws.piSigma.formal K.V))
  piConst : TDeriv base (eqn K.V.T (Laws.piConst.formal K.V))
  piEmpty : TDeriv base (eqn K.V.T (Laws.piEmpty.formal K.V))
  piFalse : TDeriv base (eqn K.V.T (Laws.piFalse.formal K.V))
  inhabited : TDeriv base (eqn K.V.T (Laws.inhabited.formal K.V))
  appFalse : TDeriv base (Laws.appFalse.formal K.V)
  compFalse : TDeriv base (Laws.compFalse.formal K.V)
  compTrue : TDeriv base (Laws.compTrue.formal K.V)
  compTrunc : TDeriv base (Laws.compTrunc.formal K.V)
  compSum : TDeriv base (Laws.compSum.formal K.V)
  compSigma : TDeriv base (Laws.compSigma.formal K.V)

/-- The laws of the level calculus, present when the dump defines the levels. -/
structure LevelLaws (base : Facts) (K : Kit base) where
  andHead : TDeriv base (eqn K.V.T (Laws.andHead.formal K.V))
  natZero : TDeriv base (eqn K.V.T (Laws.lvlNatZero.formal K.V))
  natSucc : TDeriv base (eqn K.V.T (Laws.lvlNatSucc.formal K.V))
  natJoin : TDeriv base (eqn K.V.T (Laws.lvlNatJoin.formal K.V))
  natImax : TDeriv base (eqn K.V.T (Laws.lvlNatImax.formal K.V))
  natPred : TDeriv base (eqn K.V.T (Laws.lvlNatPred.formal K.V))
  fork : TDeriv base (eqn K.V.T (Laws.lvlFork.formal K.V))
  succNe : TDeriv base (eqn K.V.T (Laws.lvlSuccNe.formal K.V))
  joinNeL : TDeriv base (eqn K.V.T (Laws.lvlJoinNeL.formal K.V))
  joinNeR : TDeriv base (eqn K.V.T (Laws.lvlJoinNeR.formal K.V))
  joinZero : TDeriv base (eqn K.V.T (Laws.lvlJoinZero.formal K.V))
  neRewrite : TDeriv base (eqn K.V.T (Laws.lvlNeRewrite.formal K.V))
  succJoin : TDeriv base (eqn K.V.T (Laws.lvlSuccJoin.formal K.V))
  imaxZero : TDeriv base (eqn K.V.T (Laws.lvlImaxZero.formal K.V))
  imaxPos : TDeriv base (eqn K.V.T (Laws.lvlImaxPos.formal K.V))
  leBase : TDeriv base (eqn K.V.T (Laws.lvlLeBase.formal K.V))
  leRefl : TDeriv base (eqn K.V.T (Laws.lvlLeRefl.formal K.V))
  leSucc : TDeriv base (eqn K.V.T (Laws.lvlLeSucc.formal K.V))
  leRaise : TDeriv base (eqn K.V.T (Laws.lvlLeRaise.formal K.V))
  leJoin : TDeriv base (eqn K.V.T (Laws.lvlLeJoin.formal K.V))
  leLeft : TDeriv base (eqn K.V.T (Laws.lvlLeLeft.formal K.V))
  leRight : TDeriv base (eqn K.V.T (Laws.lvlLeRight.formal K.V))
  antisym : TDeriv base (eqn K.V.T (Laws.lvlAntisym.formal K.V))
  leMem : TDeriv base (eqn K.V.T (Laws.lvlLeMem.formal K.V))
  congSucc : TDeriv base (eqn K.V.T (Laws.congSucc.formal K.V))
  congPred : TDeriv base (eqn K.V.T (Laws.congPred.formal K.V))
  congJoin : TDeriv base (eqn K.V.T (Laws.congJoin.formal K.V))
  congImax : TDeriv base (eqn K.V.T (Laws.congImax.formal K.V))
  rootGuard : TDeriv base (eqn K.V.T (Laws.rootGuard.formal K.V))
  leRewrite : TDeriv base (eqn K.V.T (Laws.lvlLeRewrite.formal K.V))
  impRefl : TDeriv base (eqn K.V.T (Laws.impRefl.formal K.V))
  andIntro : TDeriv base (eqn K.V.T (Laws.andIntro.formal K.V))
  impTrans : TDeriv base (eqn K.V.T (Laws.impTrans.formal K.V))
  roundNat : TDeriv base (Laws.roundNat.formal K.V)
  compSucc : TDeriv base (Laws.compSucc.formal K.V)
  compJoin : TDeriv base (Laws.compJoin.formal K.V)
  compImax : TDeriv base (Laws.compImax.formal K.V)
  compNat : TDeriv base (Laws.compNat.formal K.V)
  compFalse : TDeriv base (Laws.compFalse.formal K.V)

/-- The laws of the sorts at a level, present when the dump also defines the
sorts (which needs the universe axioms). -/
structure SortLaws (base : Facts) (K : Kit base) where
  congSort : TDeriv base (eqn K.V.T (Laws.congSort.formal K.V))
  sortZero : TDeriv base (eqn K.V.T (Laws.sortZero.formal K.V))
  sortSucc : TDeriv base (eqn K.V.T (Laws.sortSucc.formal K.V))
  chainMono : TDeriv base (eqn K.V.T (Laws.chainMono.formal K.V))
  sortMono : TDeriv base (eqn K.V.T (Laws.sortMono.formal K.V))
  sortInSort : TDeriv base (eqn K.V.T (Laws.sortInSort.formal K.V))
  piRSort : TDeriv base (eqn K.V.T (Laws.piRSort.formal K.V))
  chainOne : TDeriv base (eqn K.V.T (Laws.chainOne.formal K.V))
  roundChain : TDeriv base (Laws.roundChain.formal K.V)
  compSort : TDeriv base (Laws.compSort.formal K.V)
  compChain : TDeriv base (Laws.compChain.formal K.V)

/-- Every proved law, checked against its template, and three equations from
the dump's own definitions of `ctxLift`, `ctxId` and `let`. -/
structure Library (base : Facts) where
  K : Kit base
  eqRefl : TDeriv base (eqn K.V.T (Laws.eqRefl.formal K.V))
  varZero : TDeriv base (eqn K.V.T (Laws.varZero.formal K.V))
  weakenGuard : TDeriv base (eqn K.V.T (Laws.weakenGuard.formal K.V))
  weakR : TDeriv base (eqn K.V.T (Laws.weakR.formal K.V))
  weakE : TDeriv base (eqn K.V.T (Laws.weakE.formal K.V))
  lamRefl : TDeriv base (eqn K.V.T (Laws.lamRefl.formal K.V))
  piReflProp : TDeriv base (eqn K.V.T (Laws.piReflProp.formal K.V))
  convFull : TDeriv base (eqn K.V.T (Laws.convFull.formal K.V))
  appFull : TDeriv base (eqn K.V.T (Laws.appFull.formal K.V))
  cited : TDeriv base (eqn K.V.T (Laws.cited.formal K.V))
  root : TDeriv base (eqn K.V.T (Laws.root.formal K.V))
  betaE : TDeriv base (eqn K.V.T (Laws.betaE.formal K.V))
  betaStep : TDeriv base (eqn K.V.T (Laws.betaStep.formal K.V))
  betaR : TDeriv base (eqn K.V.T (Laws.betaR.formal K.V))
  etaE : TDeriv base (eqn K.V.T (Laws.etaE.formal K.V))
  etaR : TDeriv base (eqn K.V.T (Laws.etaR.formal K.V))
  irrelE : TDeriv base (eqn K.V.T (Laws.irrelE.formal K.V))
  irrelR : TDeriv base (eqn K.V.T (Laws.irrelR.formal K.V))
  symmE : TDeriv base (eqn K.V.T (Laws.symmE.formal K.V))
  symmR : TDeriv base (eqn K.V.T (Laws.symmR.formal K.V))
  transE : TDeriv base (eqn K.V.T (Laws.transE.formal K.V))
  transR : TDeriv base (eqn K.V.T (Laws.transR.formal K.V))
  appE : TDeriv base (eqn K.V.T (Laws.appE.formal K.V))
  lamE : TDeriv base (eqn K.V.T (Laws.lamE.formal K.V))
  lamR : TDeriv base (eqn K.V.T (Laws.lamR.formal K.V))
  piE : TDeriv base (eqn K.V.T (Laws.piE.formal K.V))
  piRProp : TDeriv base (eqn K.V.T (Laws.piRProp.formal K.V))
  impTrue : TDeriv base (Laws.impTrue.formal K.V)
  allTrue : TDeriv base (Laws.allTrue.formal K.V)
  liftTrue : TDeriv base (Laws.liftTrue.formal K.V)
  liftImp : TDeriv base (Laws.liftImp.formal K.V)
  roundTrue : TDeriv base (Laws.roundTrue.formal K.V)
  roundAnd : TDeriv base (Laws.roundAnd.formal K.V)
  roundIn : TDeriv base (Laws.roundIn.formal K.V)
  roundLift : TDeriv base (Laws.roundLift.formal K.V)
  compTwo : TDeriv base (Laws.compTwo.formal K.V)
  compApp : TDeriv base (Laws.compApp.formal K.V)
  compLam : TDeriv base (Laws.compLam.formal K.V)
  compPi : TDeriv base (Laws.compPi.formal K.V)
  compHead : TDeriv base (Laws.compHead.formal K.V)
  compLiftCons : TDeriv base (Laws.compLiftCons.formal K.V)
  compLift : TDeriv base (Laws.compLift.formal K.V)
  compForget : TDeriv base (Laws.compForget.formal K.V)
  compUp : TDeriv base (Laws.compUp.formal K.V)
  compTail : ∀ t, TDeriv base (eqn (lift K.V t) (comp K.V t (tail K.V)))
  compId : ∀ t, TDeriv base (eqn (comp K.V t (ctxId K.V)) t)
  letDef : ∀ a b, TDeriv base (eqn (lett K.V a b) (comp K.V b (pair K.V a (ctxId K.V))))
  /-- An equation from a truth of `eq`, by the dump's equality axioms. -/
  eqElim : {a b : Term} → TDeriv base (eqn K.V.T (K.V.bin .eq a b)) → Option (TDeriv base (eqn a b))
  lvl : Option (LevelLaws base K)
  srt : Option (SortLaws base K)
  men : Option (MenLaws base K)

namespace Library

variable {base : Facts} (L : Library base)

/-! ### Instances, with their statements written out -/

def unit (q : Term) : TDeriv base (eqn (imp L.K.V L.K.V.T q) q) :=
  L.K.eqnAt L.impTrue (Args.ofList 1 [q])

/-- Modus ponens. -/
def mp {p q : Term} (pi : TDeriv base (eqn L.K.V.T (imp L.K.V p q))) (pp : TDeriv base (eqn L.K.V.T p)) :
    TDeriv base (eqn L.K.V.T q) :=
  L.K.detach pi pp (L.K.trueImp L.impTrue q)

/-- A truth holds at every extension of the context: `T = F` gives `T = all(F)`. -/
def generalize {F : Term} (p : TDeriv base (eqn L.K.V.T F)) : TDeriv base (eqn L.K.V.T (every L.K.V F)) :=
  let allT : TDeriv base (eqn (every L.K.V L.K.V.T) L.K.V.T) := L.K.eqnAt L.allTrue (Args.ofList 1 [])
  allT.symm.trans (TDeriv.congr (.sym (L.K.V.op .all)) p p)

/-- A truth holds after weakening: `T = F` gives `T = lift(F)`. -/
def weaken {F : Term} (p : TDeriv base (eqn L.K.V.T F)) : TDeriv base (eqn L.K.V.T (lift L.K.V F)) :=
  let liftT : TDeriv base (eqn (lift L.K.V L.K.V.T) L.K.V.T) := L.K.eqnAt L.liftTrue (Args.ofList 1 [])
  liftT.symm.trans (TDeriv.congr (.sym (L.K.V.op .lift)) p p)

def liftImpAt (a b : Term) : TDeriv base (eqn (lift L.K.V (imp L.K.V a b)) (imp L.K.V (lift L.K.V a) (lift L.K.V b))) :=
  L.K.eqnAt L.liftImp (Args.ofList 2 [a, b])

def compTwoAt (S : Term) : TDeriv base (eqn (comp L.K.V (two L.K.V) S) (two L.K.V)) :=
  L.K.eqnAt L.compTwo (Args.ofList 1 [S])
def compAppAt (f a S : Term) :
    TDeriv base (eqn (comp L.K.V (app L.K.V f a) S) (app L.K.V (comp L.K.V f S) (comp L.K.V a S))) :=
  L.K.eqnAt L.compApp (Args.ofList 3 [f, a, S])
def compLamAt (A b S : Term) :
    TDeriv base (eqn (comp L.K.V (lam L.K.V A b) S)
      (lam L.K.V (comp L.K.V A S) (comp L.K.V b (pair L.K.V (bv L.K.V) (lift L.K.V S))))) :=
  L.K.eqnAt L.compLam (Args.ofList 3 [A, b, S])
def compPiAt (A b S : Term) :
    TDeriv base (eqn (comp L.K.V (pi L.K.V A b) S)
      (pi L.K.V (comp L.K.V A S) (comp L.K.V b (pair L.K.V (bv L.K.V) (lift L.K.V S))))) :=
  L.K.eqnAt L.compPi (Args.ofList 3 [A, b, S])
def compHeadAt (a S : Term) : TDeriv base (eqn (comp L.K.V (bv L.K.V) (pair L.K.V a S)) a) :=
  L.K.eqnAt L.compHead (Args.ofList 2 [a, S])
def compLiftConsAt (t a S : Term) :
    TDeriv base (eqn (comp L.K.V (lift L.K.V t) (pair L.K.V a S)) (comp L.K.V t S)) :=
  L.K.eqnAt L.compLiftCons (Args.ofList 3 [t, a, S])
def compLiftAt (t S : Term) :
    TDeriv base (eqn (comp L.K.V t (lift L.K.V S)) (lift L.K.V (comp L.K.V t S))) :=
  L.K.eqnAt L.compLift (Args.ofList 2 [t, S])
def compForgetAt (t S : Term) : TDeriv base (eqn (comp L.K.V (comp L.K.V t (falsity L.K.V)) S)
    (comp L.K.V t (falsity L.K.V))) :=
  L.K.eqnAt L.compForget (Args.ofList 2 [t, S])
def compUpAt (t S : Term) :
    TDeriv base (eqn (comp L.K.V (lift L.K.V t) (pair L.K.V (bv L.K.V) (lift L.K.V S))) (lift L.K.V (comp L.K.V t S))) :=
  L.K.eqnAt L.compUp (Args.ofList 2 [t, S])

/-- The congruence of a unary operation. -/
def congrUn (f : KOp) {a b : Term} (p : TDeriv base (eqn a b)) :
    TDeriv base (eqn (L.K.V.un f a) (L.K.V.un f b)) :=
  TDeriv.congr (.sym (L.K.V.op f)) p p

/-- The congruence of a binary operation. -/
def congrBin (f : KOp) {a a' b b' : Term} (p : TDeriv base (eqn a a')) (q : TDeriv base (eqn b b')) :
    TDeriv base (eqn (L.K.V.bin f a b) (L.K.V.bin f a' b')) :=
  TDeriv.congr (.sym (L.K.V.op f)) p q

/-! ### Every context predicate is rounded -/

/-- The predicate of the empty context, `true` or a polymorphic declaration's
guard, with the proof that it is rounded. -/
structure Root (base : Facts) (V : Vocab) where
  G : Term
  round : TDeriv base (eqn (round V G) G)

/-- The empty context of a declaration without a guard. -/
def trueRoot : Root base L.K.V := ⟨L.K.V.T, L.K.eqnAt L.roundTrue (Args.ofList 1 [])⟩

/-- `round(sat Γ) = sat Γ`. -/
def roundSat (R : Root base L.K.V) : (g : List Term) → TDeriv base (eqn (round L.K.V (sat L.K.V R.G g)) (sat L.K.V R.G g))
  | [] => R.round
  | a :: g =>
    let V := L.K.V
    let i := mem V (bv V) (lift V a)
    let split : TDeriv base (eqn (round V (conj V i (lift V (sat V R.G g)))) (conj V (round V i) (round V (lift V (sat V R.G g))))) :=
      L.K.eqnAt L.roundAnd (Args.ofList 2 [i, lift V (sat V R.G g)])
    let head : TDeriv base (eqn (round V i) i) := L.K.eqnAt L.roundIn (Args.ofList 2 [bv V, lift V a])
    let rest : TDeriv base (eqn (round V (lift V (sat V R.G g))) (lift V (round V (sat V R.G g)))) :=
      L.K.eqnAt L.roundLift (Args.ofList 1 [sat V R.G g])
    split.trans (L.congrBin .and head (rest.trans (L.congrUn .lift (roundSat R g))))

/-! ### Substitution -/

/-- A variable below the binders that a substitution has crossed is unchanged. -/
def pushBelow : (i k : Nat) → i < k → (S : Term) →
    TDeriv base (eqn (comp L.K.V (lifts L.K.V i) (ups L.K.V S k)) (lifts L.K.V i))
  | 0, k+1, _, S => L.compHeadAt (bv L.K.V) (lift L.K.V (ups L.K.V S k))
  | i+1, k+1, h, S =>
    (L.compUpAt (lifts L.K.V i) (ups L.K.V S k)).trans
      (L.congrUn .lift (pushBelow i k (Nat.lt_of_succ_lt_succ h) S))

/-- A term weakened past the binders that a substitution has crossed: the substitution acts on what is below. -/
def pushUnder (t S : Term) : (j : Nat) →
    TDeriv base (eqn (comp L.K.V (liftN L.K.V j t) (ups L.K.V S j)) (liftN L.K.V j (comp L.K.V t S)))
  | 0 => .refl _
  | j+1 => (L.compUpAt (liftN L.K.V j t) (ups L.K.V S j)).trans (L.congrUn .lift (pushUnder t S j))

/-- An equation, weakened. -/
def congrN {a b : Term} (p : TDeriv base (eqn a b)) : (j : Nat) → TDeriv base (eqn (liftN L.K.V j a) (liftN L.K.V j b))
  | 0 => p
  | j+1 => L.congrUn .lift (congrN p j)

/-- Level `n` does not depend on the context. -/
def numeralClosed (Lv : LevelLaws base L.K) : (n : Nat) → (S : Term) →
    TDeriv base (eqn (comp L.K.V (numeral L.K.V n) S) (numeral L.K.V n))
  | 0, S => L.K.eqnAt Lv.compFalse (Args.ofList 1 [S])
  | n+1, S => (L.K.eqnAt Lv.compSucc (Args.ofList 2 [numeral L.K.V n, S])).trans (L.congrUn .succ (numeralClosed Lv n S))

/-- The sort of a closed level does not depend on the context. -/
def sortClosed (Lv : LevelLaws base L.K) (Sr : SortLaws base L.K) (n : Nat) (S : Term) :
    TDeriv base (eqn (comp L.K.V (sortOfT L.K.V (numeral L.K.V n)) S) (sortOfT L.K.V (numeral L.K.V n))) :=
  (L.K.eqnAt Sr.compSort (Args.ofList 2 [numeral L.K.V n, S])).trans (L.congrUn .sortOf (L.numeralClosed Lv n S))

/-- The constants of a model: the term of each value, and its invariance under
any context substitution. -/
structure Const (base : Facts) (V : Vocab) where
  val : Term
  closed : (S : Term) → Option (TDeriv base (eqn (comp V val S) val))

/-- A polymorphic constant of a model: its terms, and the invariance of each
closed instance under any context substitution. -/
structure PolyConst (base : Facts) (V : Vocab) where
  term : PolyTerm
  closed : (ls : List VLevel) → (t : Term) → term.closed ls = some t → (S : Term) →
    Option (TDeriv base (eqn (comp V t S) t))

/-- No polymorphic constants. -/
abbrev noPoly : Lean.Name → Option (PolyConst base L.K.V) := fun _ => none

/-- The terms of the constants of two tables, monomorphic and polymorphic. -/
abbrev values {V : Vocab} (T : Lean.Name → Option (Const base V))
    (PT : Lean.Name → Option (PolyConst base V) := fun _ => none) : Consts :=
  ⟨fun c => (T c).map (·.val), fun c => (PT c).map (·.term)⟩

/-- An expression's term, the term of a target expression, and the equation
from the explicit substitution to the target. -/
structure Pushed (base : Facts) (V : Vocab) (cs : Consts) (ρ : Option LevelEnv) (e : VExpr) (S : Term)
    (target : Option Term) where
  eT : Term
  he : tr V cs ρ e = some eT
  t : Term
  ht : target = some t
  ev : TDeriv base (eqn (comp V eT S) t)

variable (T : Lean.Name → Option (Const base L.K.V)) (PT : Lean.Name → Option (PolyConst base L.K.V))

/-- A monomorphic constant is invariant under any substitution. -/
def pushConst (ρ : Option LevelEnv) (c : Lean.Name) (S : Term) :
    Option (Pushed base L.K.V (values T PT) ρ (.const c []) S ((values T PT).mono c)) :=
  match hc : T c with
  | none => none
  | some en => do
    let ev ← en.closed S
    have he : tr L.K.V (values T PT) ρ (.const c []) = some en.val := by simp [tr, hc]
    have ht : (values T PT).mono c = some en.val := by simp [hc]
    return ⟨en.val, he, en.val, ht, ev⟩

/-- A closed instance of a polymorphic constant is invariant under any substitution. -/
def pushInstClosed (ρ ρ' : Option LevelEnv) (c : Lean.Name) (ls : List VLevel) (S : Term)
    (hc : ls.all fun l => (levelNat l).isSome) :
    Option (Pushed base L.K.V (values T PT) ρ (.const c ls) S (tr L.K.V (values T PT) ρ' (.const c ls))) :=
  match ls, hc with
  | [], _ => none
  | l :: ls, hc =>
    match hp : PT c with
    | none => none
    | some p =>
      if hn : (l :: ls).length = p.term.uvars then
        match ht : p.term.closed (l :: ls) with
        | none => none
        | some t => do
          let ev ← p.closed (l :: ls) t ht S
          have h1 : ∀ ρ, tr L.K.V (values T PT) ρ (.const c (l :: ls)) = some t := by
            intro ρ; simp only [tr, hp, Option.map_some, Option.bind_some, instTerm, hn, ite_true, hc]; exact ht
          return ⟨t, h1 ρ, t, h1 ρ', ev⟩
      else none

/-- The sort of a closed level is invariant under any substitution. -/
def pushSortClosed (ρ ρ' : Option LevelEnv) (l : VLevel) (S : Term) (n : Nat) (hl : levelNat l = some n) :
    Option (Pushed base L.K.V (values T PT) ρ (.sort l) S (sortTerm L.K.V ρ' l)) :=
  match n, hl with
  | 0, hl =>
    have h1 : ∀ ρ, sortTerm L.K.V ρ l = some (two L.K.V) := fun ρ => sortTerm_of_zero L.K.V ρ hl
    some ⟨two L.K.V, by simpa [tr] using h1 ρ, two L.K.V, h1 ρ', L.compTwoAt S⟩
  | n+1, hl =>
    if hs : L.K.V.sorts = true then
      match L.lvl, L.srt with
      | some Lv, some Sr =>
        have h1 : ∀ ρ, sortTerm L.K.V ρ l = some (sortOfT L.K.V (numeral L.K.V (n+1))) := by
          intro ρ; simp [sortTerm, hl, hs]
        some ⟨_, by simpa [tr] using h1 ρ, _, h1 ρ', L.sortClosed Lv Sr (n+1) S⟩
      | _, _ => none
    else none

/-- Substitution through an application, from its two parts. -/
def pushApp {ρ : Option LevelEnv} {f x : VExpr} {S : Term} {tf tx : Option Term}
    (pf : Pushed base L.K.V (values T PT) ρ f S tf) (px : Pushed base L.K.V (values T PT) ρ x S tx) :
    Pushed base L.K.V (values T PT) ρ (.app f x) S (do return app L.K.V (← tf) (← tx)) :=
  ⟨app L.K.V pf.eT px.eT, by simp [tr, pf.he, px.he], app L.K.V pf.t px.t, by simp [pf.ht, px.ht],
    (L.compAppAt pf.eT px.eT S).trans (L.congrBin .app pf.ev px.ev)⟩

/-- Substitution through `lam` or `pi`, from the domain and the body one binder
deeper. -/
def pushBinder (op : KOp)
    (law : ∀ A b S : Term, TDeriv base (eqn (comp L.K.V (L.K.V.bin op A b) S)
      (L.K.V.bin op (comp L.K.V A S) (comp L.K.V b (pair L.K.V (bv L.K.V) (lift L.K.V S))))))
    {ρ ρb : Option LevelEnv} {A b : VExpr} {S : Term} {tA tb : Option Term}
    (pA : Pushed base L.K.V (values T PT) ρ A S tA)
    (pb : Pushed base L.K.V (values T PT) ρb b (pair L.K.V (bv L.K.V) (lift L.K.V S)) tb) :
    {eT : Term // eT = L.K.V.bin op pA.eT pb.eT} × {t : Term // t = L.K.V.bin op pA.t pb.t} ×
      TDeriv base (eqn (comp L.K.V (L.K.V.bin op pA.eT pb.eT) S) (L.K.V.bin op pA.t pb.t)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, (law pA.eT pb.eT S).trans (L.congrBin op pA.ev pb.ev)⟩

/-- Substitution through a closed expression, below `k` binders, for any `S`.
A closed expression has no level parameters, so its level environment is
empty. -/
def closedPush (S : Term) : (e : VExpr) → (k : Nat) →
    Option (Pushed base L.K.V (values T PT) none e (ups L.K.V S k) (tr L.K.V (values T PT) none e))
  | .bvar i, k =>
    if h : i < k then some ⟨lifts L.K.V i, rfl, lifts L.K.V i, rfl, L.pushBelow i k h S⟩ else none
  | .sort l, k =>
    match hl : levelNat l with
    | some n => pushSortClosed L T PT none none l _ n hl
    | none => none
  | .const c [], k => pushConst L T PT none c (ups L.K.V S k)
  | .const c (l :: ls), k =>
    if hc : (l :: ls).all fun l => (levelNat l).isSome then pushInstClosed L T PT none none c (l :: ls) _ hc
    else none
  | .app f x, k => do
    let pf ← closedPush S f k
    let px ← closedPush S x k
    return pushApp L T PT pf px
  | .lam A b, k => do
    let pA ← closedPush S A k
    let pb ← closedPush S b (k+1)
    let ⟨_, _, ev⟩ := pushBinder L T PT .lam L.compLamAt pA pb
    return ⟨_, by simp [tr, pA.he, pb.he], _, by simp [tr, pA.ht, pb.ht], ev⟩
  | .forallE A b, k => do
    let pA ← closedPush S A k
    let pb ← closedPush S b (k+1)
    let ⟨_, _, ev⟩ := pushBinder L T PT .pi L.compPiAt pA pb
    return ⟨_, by simp [tr, pA.he, pb.he], _, by simp [tr, pA.ht, pb.ht], ev⟩

/-! ### One substitution for weakening, instantiation and functions of several arguments

A substitution puts arguments in for the innermost variables of a term and weakens the other variables by a
number of binders. Weakening has no arguments. Instantiation has one, and weakens nothing. -/

/-- An argument in the level environment `ρ`: its expression, its term, and the term of the expression below any
number of binders. -/
structure Argument (ρ : Option LevelEnv) where
  e : VExpr
  term : Term
  weakened : (j : Nat) → Option ((t : Term) × (tr L.K.V (values T PT) (LevelEnv.at ρ j) (e.liftN j) = some t) ×'
    TDeriv base (eqn (liftN L.K.V j term) t))

/-- A substitution, with `ρ` for the variables outside: `rest` weakens these by `shift`, and `args` are the
arguments, the one for the innermost variable first. -/
structure Substitution (ρ : Option LevelEnv) where
  shift : Nat
  rest : Term
  outside : (t : Term) → TDeriv base (eqn (comp L.K.V t rest) (liftN L.K.V shift t))
  args : List (Argument L T PT (LevelEnv.at ρ shift))

namespace Substitution

variable {L T PT}

/-- The substitution as a term: the arguments in front of `rest`. -/
def put {ρ : Option LevelEnv} (rest : Term) (args : List (Argument L T PT ρ)) : Term :=
  args.foldr (fun a s => pair L.K.V a.term s) rest

variable {ρ : Option LevelEnv} (S : Substitution L T PT ρ)

def term : Term := put S.rest S.args

/-- What the substitution makes of an expression, below `j` binders. -/
def act (e : VExpr) (j : Nat) : VExpr :=
  VExpr.substArgsAt j (e.liftN S.shift (j + S.args.length)) (S.args.map (·.e)).reverse

theorem act_below {i j : Nat} (h : i < j) : S.act (.bvar i) j = .bvar i := by
  rw [act, VExpr.liftN, liftVar_lt (by omega), VExpr.substArgsAt_bvar_lt h]

theorem act_arg {i j : Nat} (hj : j ≤ i) (h : i - j < S.args.length) :
    S.act (.bvar i) j = (S.args[i - j].e).liftN j := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [Nat.add_sub_cancel_left] at h ⊢
  rw [act, VExpr.liftN, liftVar_lt (by omega), VExpr.substArgsAt_bvar_mid _ p (by simpa using h)]
  simp only [List.getElem_reverse, List.length_map, List.length_reverse, List.getElem_map]
  congr 3; omega

theorem act_outside {i j : Nat} (h : j + S.args.length ≤ i) :
    S.act (.bvar i) j = .bvar (i - S.args.length + S.shift) := by
  rw [act, VExpr.liftN, liftVar_le h, VExpr.substArgsAt_bvar_ge _ (by simp; omega)]
  congr 1; simp; omega

theorem act_sort (l : VLevel) (j : Nat) : S.act (.sort l) j = .sort l := VExpr.substArgsAt_sort _ _ _

theorem act_const (c : Lean.Name) (ls : List VLevel) (j : Nat) : S.act (.const c ls) j = .const c ls :=
  VExpr.substArgsAt_const _ _ _ _

theorem act_app (f x : VExpr) (j : Nat) : S.act (.app f x) j = .app (S.act f j) (S.act x j) :=
  VExpr.substArgsAt_app _ _ _ _

theorem act_lam (A b : VExpr) (j : Nat) : S.act (.lam A b) j = .lam (S.act A j) (S.act b (j + 1)) := by
  rw [act, VExpr.liftN, VExpr.substArgsAt_lam, Nat.add_right_comm]; rfl

theorem act_forallE (A b : VExpr) (j : Nat) : S.act (.forallE A b) j = .forallE (S.act A j) (S.act b (j + 1)) := by
  rw [act, VExpr.liftN, VExpr.substArgsAt_forallE, Nat.add_right_comm]; rfl

/-- A term weakened past the arguments does not see them. -/
def past {ρ : Option LevelEnv} (t rest : Term) : (args : List (Argument L T PT ρ)) →
    TDeriv base (eqn (comp L.K.V (liftN L.K.V args.length t) (put rest args)) (comp L.K.V t rest))
  | [] => .refl _
  | a :: args => (L.compLiftConsAt (liftN L.K.V args.length t) a.term (put rest args)).trans (past t rest args)

/-- A variable becomes its argument. -/
def head {ρ : Option LevelEnv} (rest : Term) : (args : List (Argument L T PT ρ)) → (p : Nat) →
    (h : p < args.length) → TDeriv base (eqn (comp L.K.V (lifts L.K.V p) (put rest args)) (args[p].term))
  | a :: args, 0, _ => L.compHeadAt a.term (put rest args)
  | a :: args, p+1, h =>
    (L.compLiftConsAt (lifts L.K.V p) a.term (put rest args)).trans (head rest args p (Nat.lt_of_succ_lt_succ h))

/-- What stands `d` binders below the root, outside the arguments, is weakened. -/
def outer (t : Term) (d j : Nat) : TDeriv base (eqn
    (comp L.K.V (liftN L.K.V (d + (j + S.args.length)) t) (ups L.K.V S.term j)) (liftN L.K.V (d + (j + S.shift)) t)) :=
  have split (n : Nat) : liftN L.K.V (d + (j + n)) t = liftN L.K.V j (liftN L.K.V n (liftN L.K.V d t)) := by
    rw [liftN_add, liftN_add]; congr 1; omega
  split S.args.length ▸ split S.shift ▸ (L.pushUnder _ S.term j).trans
    (L.congrN ((past (liftN L.K.V d t) S.rest S.args).trans (S.outside _)) j)

end Substitution

open Substitution in
/-- A substitution pushed through an expression below `j` binders: the composed term equals the term of what the
substitution makes of the expression. -/
def push {ρ : Option LevelEnv} (S : Substitution L T PT ρ) : (e : VExpr) → (j : Nat) →
    Option (Pushed base L.K.V (values T PT) (LevelEnv.at ρ (j + S.args.length)) e (ups L.K.V S.term j)
      (tr L.K.V (values T PT) (LevelEnv.at ρ (j + S.shift)) (S.act e j)))
  | .bvar i, j =>
    if below : i < j then
      some ⟨lifts L.K.V i, rfl, lifts L.K.V i, by rw [S.act_below below]; rfl, L.pushBelow i j below _⟩
    else
      have hj := Nat.le_of_not_lt below
      if inside : i - j < S.args.length then
        have split : lifts L.K.V i = liftN L.K.V j (lifts L.K.V (i - j)) := by
          rw [lifts_eq, lifts_eq, liftN_add, Nat.add_sub_cancel' hj]
        (S.args[i - j].weakened j).map fun w =>
          ⟨lifts L.K.V i, rfl, w.1, by rw [S.act_arg hj inside, Nat.add_comm, ← LevelEnv.at_at]; exact w.2.1,
            split ▸ ((L.pushUnder _ S.term j).trans (L.congrN (head S.rest S.args _ inside) j)).trans w.2.2⟩
      else
        have split (n : Nat) : lifts L.K.V (i - S.args.length + n) =
            liftN L.K.V (i - j - S.args.length + (j + n)) (bv L.K.V) := by rw [lifts_eq]; congr 1; omega
        have whole : lifts L.K.V i = lifts L.K.V (i - S.args.length + S.args.length) := by congr 1; omega
        some ⟨lifts L.K.V i, rfl, lifts L.K.V (i - S.args.length + S.shift),
          by rw [S.act_outside (by omega)]; rfl,
          by rw [whole, split S.args.length, split S.shift]; exact S.outer (bv L.K.V) _ j⟩
  | .sort l, j =>
    match hl : levelNat l with
    | some n =>
      match pushSortClosed L T PT (LevelEnv.at ρ (j + S.args.length)) (LevelEnv.at ρ (j + S.shift)) l
          (ups L.K.V S.term j) n hl with
      | some p => some ⟨p.eT, p.he, p.t, by rw [S.act_sort]; simpa [tr] using p.ht, p.ev⟩
      | none => none
    | none =>
      match hρ : LevelEnv.at ρ 0 with
      | none => none
      | some r =>
        if hs : L.K.V.sorts = true then
          match ht : trLevel L.K.V r.params l with
          | none => none
          | some t0 =>
            some ⟨_, by simp [tr, sortTerm, hl, hs, LevelEnv.at_of hρ, ht],
              _, by rw [S.act_sort]; simp [tr, sortTerm, hl, hs, LevelEnv.at_of hρ, ht],
              S.outer (sortOfT L.K.V t0) r.depth j⟩
        else none
  | .const c [], j =>
    match pushConst L T PT (LevelEnv.at ρ (j + S.args.length)) c (ups L.K.V S.term j) with
    | some p => some ⟨p.eT, p.he, p.t, by rw [S.act_const]; simpa [tr] using p.ht, p.ev⟩
    | none => none
  | .const c (l :: ls), j =>
    if hc : (l :: ls).all fun l => (levelNat l).isSome then
      match pushInstClosed L T PT (LevelEnv.at ρ (j + S.args.length)) (LevelEnv.at ρ (j + S.shift)) c (l :: ls)
          (ups L.K.V S.term j) hc with
      | some p => some ⟨p.eT, p.he, p.t, by rw [S.act_const]; exact p.ht, p.ev⟩
      | none => none
    else
      match hp : PT c, hρ : LevelEnv.at ρ 0 with
      | some p, some r =>
        if hn : (l :: ls).length = p.term.uvars then
          match hts : (l :: ls).mapM (trLevel L.K.V r.params) with
          | none => none
          | some ts =>
            let x := Term.node p.term.val (packLevels L.K.V p.term.uvars ts) (packLevels L.K.V p.term.uvars ts)
            some ⟨_, by simp [tr, hp, instTerm, hn, hc, LevelEnv.at_of hρ, hts]; rfl,
              _, by rw [S.act_const]; simp [tr, hp, instTerm, hn, hc, LevelEnv.at_of hρ, hts]; rfl,
              S.outer x r.depth j⟩
        else none
      | _, _ => none
  | .app f x, j => do
    let pf ← push S f j
    let px ← push S x j
    let p := pushApp L T PT pf px
    return ⟨p.eT, p.he, p.t, by rw [S.act_app]; exact p.ht, p.ev⟩
  | .lam A b, j => do
    let pA ← push S A j
    let pb ← push S b (j + 1)
    let ⟨_, _, ev⟩ := pushBinder L T PT .lam L.compLamAt pA pb
    return ⟨_, by simp [tr, pA.he, ← LevelEnv.at_under, pb.he], _,
      by rw [S.act_lam]; simp [tr, pA.ht, ← LevelEnv.at_under, pb.ht], ev⟩
  | .forallE A b, j => do
    let pA ← push S A j
    let pb ← push S b (j + 1)
    let ⟨_, _, ev⟩ := pushBinder L T PT .pi L.compPiAt pA pb
    return ⟨_, by simp [tr, pA.he, ← LevelEnv.at_under, pb.he], _,
      by rw [S.act_forallE]; simp [tr, pA.ht, ← LevelEnv.at_under, pb.ht], ev⟩

/-- The substitution that weakens by `k` binders, and what it makes of a term. -/
def weakening : (k : Nat) → (s : Term) × ((t : Term) → TDeriv base (eqn (comp L.K.V t s) (liftN L.K.V k t)))
  | 0 => ⟨ctxId L.K.V, L.compId⟩
  | 1 => ⟨tail L.K.V, fun t => (L.compTail t).symm⟩
  | k+2 =>
    let ⟨s, outside⟩ := weakening (k+1)
    ⟨lift L.K.V s, fun t => (L.compLiftAt t s).trans (L.congrUn .lift (outside t))⟩

/-- The substitution of the arguments `args`, the one for the innermost variable first. The variables outside are
weakened by `k`. -/
def several (ρ : Option LevelEnv) (k : Nat) (args : List (Argument L T PT (LevelEnv.at ρ k))) :
    Substitution L T PT ρ := ⟨k, (L.weakening k).1, (L.weakening k).2, args⟩

/-- Weakening below `k` binders of an expression in the level environment
`LevelEnv.at ρ k`: `comp(e, ⇑^k tail)` equals the term of `e.liftN 1 k` one
binder deeper. -/
def shiftPush (ρ : Option LevelEnv) (e : VExpr) (k : Nat) :
    Option (Pushed base L.K.V (values T PT) (LevelEnv.at ρ k) e (ups L.K.V (tail L.K.V) k)
      (tr L.K.V (values T PT) (LevelEnv.at ρ (k+1)) (e.liftN 1 k))) :=
  L.push T PT (L.several T PT ρ 1 []) e k

/-- The term of an expression weakened past `k` binders, with the equation from its weakened term. The binders
are passed one by one: a proof often needs the term at every depth between. -/
def weakenTerm (ρ : Option LevelEnv) (e : VExpr) (eT : Term) (he : tr L.K.V (values T PT) ρ e = some eT) :
    (k : Nat) → Option ((t : Term) × (tr L.K.V (values T PT) (LevelEnv.at ρ k) (e.liftN k) = some t) ×'
      TDeriv base (eqn (liftN L.K.V k eT) t))
  | 0 => some ⟨eT, by simpa [LevelEnv.at_zero] using he, .refl _⟩
  | k+1 => do
    let ⟨t, ht, ev⟩ ← weakenTerm ρ e eT he k
    let p ← L.shiftPush T PT (LevelEnv.at ρ k) (e.liftN k) 0
    have hp : p.eT = t := Option.some.inj ((by simpa [LevelEnv.at_zero] using p.he.symm :
      some p.eT = tr L.K.V (values T PT) (LevelEnv.at ρ k) (e.liftN k)).trans ht)
    have hs : tr L.K.V (values T PT) (LevelEnv.at ρ (k + 1)) (e.liftN (k + 1)) = some p.t := by
      rw [VExpr.liftN_succ]; simpa only [LevelEnv.at_at] using p.ht
    return ⟨p.t, hs, (L.congrUn .lift ev).trans ((L.compTail t).trans (hp ▸ p.ev))⟩

/-- An expression with its term, as an argument. -/
def argument (ρ : Option LevelEnv) (a : VExpr) (aT : Term) (ha : tr L.K.V (values T PT) ρ a = some aT) :
    Argument L T PT ρ := ⟨a, aT, L.weakenTerm T PT ρ a aT ha⟩

/-- Instantiation below `k` binders: `comp(e, ⇑^k (a, ctxId))` equals the term of
`e.inst a k`, one binder shallower. -/
def instPush (ρ : Option LevelEnv) (a : VExpr) (aT : Term) (ha : tr L.K.V (values T PT) ρ a = some aT)
    (e : VExpr) (k : Nat) :
    Option (Pushed base L.K.V (values T PT) (LevelEnv.at ρ (k+1)) e (ups L.K.V (pair L.K.V aT (ctxId L.K.V)) k)
      (tr L.K.V (values T PT) (LevelEnv.at ρ k) (e.inst a k))) :=
  (L.push T PT (L.several T PT ρ 0 [L.argument T PT (LevelEnv.at ρ 0) a aT (by rwa [LevelEnv.at_zero])]) e k).map
    fun p => ⟨p.eT, p.he, p.t, by simpa [several, Substitution.act, argument, VExpr.substArgsAt] using p.ht, p.ev⟩

/-- The term of a closed expression does not depend on the context. One push is enough: what the constant
`false` makes of the term depends on nothing, and it is the term. -/
def closedTerm (e : VExpr) (t : Term) : Option ((S : Term) → TDeriv base (eqn (comp L.K.V t S) t)) := do
  let p ← L.closedPush T PT (falsity L.K.V) e 0
  if h : p.eT = t ∧ p.t = t then
    let once : TDeriv base (eqn (comp L.K.V t (falsity L.K.V)) t) := by have ev := p.ev; rw [h.1, h.2] at ev; exact ev
    return fun S => (L.congrBin .comp once.symm (.refl S)).trans ((L.compForgetAt t S).trans once)
  else none

end Library

end Mettapedia.Languages.Micromath.LeanModel
