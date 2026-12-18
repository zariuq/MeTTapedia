module

public import Mettapedia.Languages.Micromath.LeanModel.Rules

/-!
# The menagerie of inductive types, one law instance per inference

A block without recursive arguments is translated into the menagerie of
Carneiro, *The Type Theory of Lean*, §5.1: its skeleton is the sum of its
constructors' telescopes, each a chain of dependent pairs ending in the unit
type `true`, and the sum of no constructors is the empty type `false`. A
proposition with small elimination is the truncation of its skeleton (§5.2).
Its constructors and recursor are proofs, and every proof denotes `false`: a
proposition holds when `false` is its member.

Each function here instantiates one menagerie law of
`MettaKernel/Curriculum/Micromath/LeanModel/lean-laws.c`, proved once in
Micromath and checked against its template in `Laws`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates

namespace Library

variable {base : Facts} (L : Library base) (M : MenLaws base L.K) (R : Root base L.K.V)

/-- `P` holds under the context predicate `g`: the full reading of `false : P`. -/
abbrev Holds (g p : Term) : Type := L.Truth (readR L.K.V g (falsity L.K.V) (falsity L.K.V) p)

/-- The motive `c` at the proof `false`, one binder deeper. -/
abbrev atFalse (c : Term) : Term := app L.K.V (lift L.K.V c) (falsity L.K.V)

/-! ### Formation and introduction -/

/-- A truncation is a proposition. -/
def truncFormAt (g a : Term) : L.Truth (readR L.K.V g (trunc L.K.V a) (trunc L.K.V a) (two L.K.V)) :=
  L.K.truthAt M.truncForm (Args.ofList 2 [g, a])

/-- A truncation of an inhabited type holds. -/
def truncIntro {g e a : Term} (he : L.Truth (readR L.K.V g e e a)) : L.Holds g (trunc L.K.V a) :=
  L.mp (L.K.truthAt M.truncIntro (Args.ofList 3 [g, e, a])) he

/-- The left injection `(false, e)` into a sum. -/
def sumInl {g e a : Term} (b : Term) (he : L.Truth (readR L.K.V g e e a)) :
    L.Truth (readR L.K.V g (pair L.K.V (falsity L.K.V) e) (pair L.K.V (falsity L.K.V) e) (sum L.K.V a b)) :=
  L.mp (L.K.truthAt M.sumInl (Args.ofList 4 [g, e, a, b])) he

/-- The right injection `(true, e)` into a sum. -/
def sumInr {g e b : Term} (a : Term) (he : L.Truth (readR L.K.V g e e b)) :
    L.Truth (readR L.K.V g (pair L.K.V L.K.V.T e) (pair L.K.V L.K.V.T e) (sum L.K.V a b)) :=
  L.mp (L.K.truthAt M.sumInr (Args.ofList 4 [g, e, a, b])) he

/-- A dependent pair, before the substitution in the second component's type
is carried out. -/
def sigmaPair {g x y a b : Term} (hx : L.Truth (readR L.K.V g x x a))
    (hy : L.Truth (readR L.K.V g y y (lett L.K.V x b))) :
    L.Truth (readR L.K.V g (pair L.K.V x y) (pair L.K.V x y) (sigma L.K.V a b)) :=
  L.mp (L.mp (L.K.truthAt M.sigmaPair (Args.ofList 5 [g, x, y, a, b])) hx) hy

/-- The unit type holds. -/
def unitIntro (g : Term) : L.Holds g L.K.V.T :=
  L.K.truthAt M.unitIntro (Args.ofList 1 [g])

/-! ### Elimination into a proposition -/

/-- A truncation eliminates into a proposition: the motive holds at `t` when it
holds at `false` over every member of the truncated type. -/
def truncElim {g a c t : Term} (ht : L.Truth (readR L.K.V g t t (trunc L.K.V a)))
    (hq : L.Holds g (pi L.K.V a (L.atFalse c))) : L.Holds g (app L.K.V c t) :=
  L.mp (L.mp (L.K.truthAt M.truncElim (Args.ofList 4 [g, a, c, t])) ht) hq

/-- A proposition over a sum, from both summands. -/
def piSum {g a b c : Term} (ha : L.Holds g (pi L.K.V a (L.atFalse c))) (hb : L.Holds g (pi L.K.V b (L.atFalse c))) :
    L.Holds g (pi L.K.V (sum L.K.V a b) (L.atFalse c)) :=
  L.mp (L.mp (L.K.truthAt M.piSum (Args.ofList 4 [g, a, b, c])) ha) hb

/-- A proposition over dependent pairs, from its curried form. -/
def piSigma {g a b c : Term} (h : L.Holds g (pi L.K.V a (pi L.K.V b (L.atFalse (lift L.K.V c))))) :
    L.Holds g (pi L.K.V (sigma L.K.V a b) (L.atFalse c)) :=
  L.mp (L.K.truthAt M.piSigma (Args.ofList 4 [g, a, b, c])) h

/-- A proposition that holds, holds over any type. -/
def piConst {g c : Term} (a : Term) (h : L.Holds g (app L.K.V c (falsity L.K.V))) :
    L.Holds g (pi L.K.V a (L.atFalse c)) :=
  L.mp (L.K.truthAt M.piConst (Args.ofList 3 [g, a, c])) h

/-- Every product over the empty type holds. -/
def piEmpty (g b : Term) : L.Holds g (pi L.K.V (falsity L.K.V) b) :=
  L.K.truthAt M.piEmpty (Args.ofList 2 [g, b])

/-! ### Proofs -/

/-- The abstraction of a proof: a product holds when its fibre holds under the
binder. -/
def piFalse (g : List Term) {a b : Term} (hb : L.Holds (sat L.K.V R.G (a :: g)) b) :
    L.Holds (sat L.K.V R.G g) (pi L.K.V a b) :=
  let law := L.K.truthAt M.piFalse (Args.ofList 3 [sat L.K.V R.G g, a, b])
  let r : L.Holds (round L.K.V (sat L.K.V R.G g)) (pi L.K.V a b) := L.mp law (L.generalize hb)
  r.trans (L.congrBin .imp (L.roundSat R g) (.refl _))

/-- A proposition with a proof holds. -/
def inhabited {g p h : Term} (hp : L.Truth (readR L.K.V g p p (two L.K.V)))
    (hh : L.Truth (readR L.K.V g h h p)) : L.Holds g p :=
  L.mp (L.mp (L.K.truthAt M.inhabited (Args.ofList 3 [g, p, h])) hp) hh

/-! ### Equations -/

/-- A proof applied to anything is the proof. -/
def appFalseAt (a : Term) : TDeriv base (eqn (app L.K.V (falsity L.K.V) a) (falsity L.K.V)) :=
  L.K.eqnAt M.appFalse (Args.ofList 1 [a])

def compFalseAt (S : Term) : TDeriv base (eqn (comp L.K.V (falsity L.K.V) S) (falsity L.K.V)) :=
  L.K.eqnAt M.compFalse (Args.ofList 1 [S])

def compTrueAt (S : Term) : TDeriv base (eqn (comp L.K.V L.K.V.T S) L.K.V.T) :=
  L.K.eqnAt M.compTrue (Args.ofList 1 [S])

def compTruncAt (a S : Term) :
    TDeriv base (eqn (comp L.K.V (trunc L.K.V a) S) (trunc L.K.V (comp L.K.V a S))) :=
  L.K.eqnAt M.compTrunc (Args.ofList 2 [a, S])

def compSumAt (a b S : Term) :
    TDeriv base (eqn (comp L.K.V (sum L.K.V a b) S) (sum L.K.V (comp L.K.V a S) (comp L.K.V b S))) :=
  L.K.eqnAt M.compSum (Args.ofList 3 [a, b, S])

def compSigmaAt (a b S : Term) :
    TDeriv base (eqn (comp L.K.V (sigma L.K.V a b) S)
      (sigma L.K.V (comp L.K.V a S) (comp L.K.V b (pair L.K.V (bv L.K.V) (lift L.K.V S))))) :=
  L.K.eqnAt M.compSigma (Args.ofList 3 [a, b, S])

end Library

end Mettapedia.Languages.Micromath.LeanModel
