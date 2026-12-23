module

public import Mettapedia.Languages.Micromath.LeanModel.Model

/-!
# One law instance per inference

Each function realizes one LeanLogic rule: from proofs of the readings of the
premises it builds a proof of the reading of the conclusion, by one instance
of the rule's law, detachment of its premises, and the substitution equations
that turn the law's explicit substitutions into the translated terms.

The full reading of `Γ ⊢ e ≡ e' : T` is `imp(sat Γ, and(eq(e,e'), in(e,T)))`; the
equation reading drops the membership. A premise needed only as an equation
uses the equation reading, so a type that lives in a higher universe never
has to be interpreted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

namespace Library

variable {base : Facts} (L : Library base) (R : Root base L.K.V)

/-- A truth `T = φ`. -/
abbrev Truth (φ : Term) : Type := TDeriv base (eqn L.K.V.T φ)

/-- Rewrite the conclusion's type inside a full reading. -/
def retype {g e e' t t' : Term} (p : L.Truth (readR L.K.V g e e' t)) (h : TDeriv base (eqn t t')) :
    L.Truth (readR L.K.V g e e' t') :=
  p.trans (L.congrBin .imp (.refl g) (L.congrBin .and (.refl _) (L.congrBin .mem (.refl e) h)))

/-- Any reflexive equation reading. -/
def reflE (g e : Term) : L.Truth (readE L.K.V g e e) :=
  L.K.truthAt L.eqRefl (Args.ofList 2 [g, e])

/-- The empty-context reading of a typing is the typing. -/
def atRoot {v t : Term} (p : L.Truth (readR L.K.V L.K.V.T v v t)) : L.Truth (mem L.K.V v t) :=
  L.mp (L.K.truthAt L.root (Args.ofList 2 [v, t])) p

/-- A closed typing proved earlier holds under any context. -/
def citedAt (g : Term) {c t : Term} (p : L.Truth (mem L.K.V c t)) : L.Truth (readR L.K.V g c c t) :=
  L.mp (L.K.truthAt L.cited (Args.ofList 3 [g, c, t])) p

/-- Conversion along an equal type. -/
def conv {g a a' e e' : Term} (ha : L.Truth (readE L.K.V g a a')) (he : L.Truth (readR L.K.V g e e' a)) :
    L.Truth (readR L.K.V g e e' a') :=
  L.mp (L.mp (L.K.truthAt L.convFull (Args.ofList 5 [g, a, a', e, e'])) ha) he

/-- Application, before the substitution in its type is carried out. -/
def appLet {g f f' a b x x' : Term} (hf : L.Truth (readR L.K.V g f f' (pi L.K.V a b)))
    (hx : L.Truth (readR L.K.V g x x' a)) :
    L.Truth (readR L.K.V g (app L.K.V f x) (app L.K.V f' x') (lett L.K.V x b)) :=
  L.mp (L.mp (L.K.truthAt L.appFull (Args.ofList 7 [g, f, f', a, b, x, x'])) hf) hx

/-- The context predicate one binder deeper is `sat (a :: Γ)`. -/
theorem sat_cons (a : Term) (g : List Term) :
    sat L.K.V R.G (a :: g) = conj L.K.V (mem L.K.V (bv L.K.V) (lift L.K.V a)) (lift L.K.V (sat L.K.V R.G g)) := rfl

/-- Abstraction whose two sides are the same term. -/
def lamSame (g : List Term) {a b t : Term}
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) b b t)) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (lam L.K.V a b) (lam L.K.V a b) (pi L.K.V a t)) :=
  let law := L.K.truthAt L.lamRefl (Args.ofList 4 [sat L.K.V R.G g, a, b, t])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (lam L.K.V a b) (lam L.K.V a b) (pi L.K.V a t)) :=
    L.mp law (L.generalize hb)
  r.trans (L.congrBin .imp (L.roundSat R g) (.refl _))

/-- A product into `Prop` whose two sides are the same term. -/
def piSameProp (g : List Term) {a b : Term}
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) b b (two L.K.V))) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (pi L.K.V a b) (pi L.K.V a b) (two L.K.V)) :=
  let law := L.K.truthAt L.piReflProp (Args.ofList 3 [sat L.K.V R.G g, a, b])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (pi L.K.V a b) (pi L.K.V a b) (two L.K.V)) :=
    L.mp law (L.generalize hb)
  r.trans (L.congrBin .imp (L.roundSat R g) (.refl _))

/-- The newest variable, before weakening its type. -/
def varHead (a : Term) (g : List Term) :
    L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) (bv L.K.V) (bv L.K.V) (lift L.K.V a)) :=
  L.K.truthAt L.varZero (Args.ofList 2 [a, lift L.K.V (sat L.K.V R.G g)])

/-! ### Weakening

What holds in a context holds below more binders, with its terms weakened. Three uses have one proof: a step
of a proof graph is used in a scope inside its own, a variable is used below later binders, and a constant,
whose typing was proved at the root, is cited at a depth. -/

/-- A consequence of a guard is a consequence of a stronger guard. -/
def weakenAt {g φ : Term} (h : Term) (p : L.Truth (imp L.K.V g φ)) : L.Truth (imp L.K.V (conj L.K.V h g) φ) :=
  L.mp (L.K.truthAt L.weakenGuard (Args.ofList 3 [h, g, φ])) p

/-- What follows from the predicate `G` holds below the binders `d`, weakened. -/
def liftFact {G φ : Term} (p : L.Truth (imp L.K.V G φ)) :
    (d : List Term) → L.Truth (imp L.K.V (sat L.K.V G d) (liftN L.K.V d.length φ))
  | [] => p
  | a :: d =>
    L.weakenAt (mem L.K.V (bv L.K.V) (lift L.K.V a)) ((L.weaken (liftFact p d)).trans (L.liftImpAt _ _))

/-- **Weakening** of a full reading past the binders `d`, one law instance for each. -/
def weakenR {G a b t : Term} (p : L.Truth (readR L.K.V G a b t)) : (d : List Term) →
    L.Truth (readR L.K.V (sat L.K.V G d) (liftN L.K.V d.length a) (liftN L.K.V d.length b) (liftN L.K.V d.length t))
  | [] => p
  | c :: d =>
    L.mp (L.K.truthAt L.weakR (Args.ofList 5 [sat L.K.V G d, liftN L.K.V d.length a, liftN L.K.V d.length b,
      liftN L.K.V d.length t, mem L.K.V (bv L.K.V) (lift L.K.V c)])) (L.weaken (weakenR p d))

/-- Weakening of an equation reading past the binders `d`. -/
def weakenE {G a b : Term} (p : L.Truth (readE L.K.V G a b)) : (d : List Term) →
    L.Truth (readE L.K.V (sat L.K.V G d) (liftN L.K.V d.length a) (liftN L.K.V d.length b))
  | [] => p
  | c :: d =>
    L.mp (L.K.truthAt L.weakE (Args.ofList 4 [sat L.K.V G d, liftN L.K.V d.length a, liftN L.K.V d.length b,
      mem L.K.V (bv L.K.V) (lift L.K.V c)])) (L.weaken (weakenE p d))

/-! ### Rewriting the terms of a reading -/

/-- Rewrite both sides of an equation reading. -/
def reE {g a a' b b' : Term} (p : L.Truth (readE L.K.V g a b))
    (ha : TDeriv base (eqn a a')) (hb : TDeriv base (eqn b b')) : L.Truth (readE L.K.V g a' b') :=
  p.trans (L.congrBin .imp (.refl g) (L.congrBin .eq ha hb))

/-- Rewrite both sides and the type of a full reading. -/
def reR {g a a' b b' t t' : Term} (p : L.Truth (readR L.K.V g a b t))
    (ha : TDeriv base (eqn a a')) (hb : TDeriv base (eqn b b')) (ht : TDeriv base (eqn t t')) :
    L.Truth (readR L.K.V g a' b' t') :=
  p.trans (L.congrBin .imp (.refl g) (L.congrBin .and (L.congrBin .eq ha hb) (L.congrBin .mem ha ht)))

/-- A guard `sat Γ` read as `round(sat Γ)`, for a premise of a binder law. -/
def toRound (g : List Term) {φ : Term} (p : L.Truth (imp L.K.V (sat L.K.V R.G g) φ)) :
    L.Truth (imp L.K.V (round L.K.V (sat L.K.V R.G g)) φ) :=
  p.trans (L.congrBin .imp (L.roundSat R g).symm (.refl φ))

/-- A conclusion under `round(sat Γ)` read under `sat Γ`. -/
def ofRound (g : List Term) {φ : Term} (p : L.Truth (imp L.K.V (round L.K.V (sat L.K.V R.G g)) φ)) :
    L.Truth (imp L.K.V (sat L.K.V R.G g) φ) :=
  p.trans (L.congrBin .imp (L.roundSat R g) (.refl φ))

/-! ### Equality -/

def symmEq {g a b : Term} (p : L.Truth (readE L.K.V g a b)) : L.Truth (readE L.K.V g b a) :=
  L.mp (L.K.truthAt L.symmE (Args.ofList 3 [g, a, b])) p

def symmFull {g a b t : Term} (p : L.Truth (readR L.K.V g a b t)) : L.Truth (readR L.K.V g b a t) :=
  L.mp (L.K.truthAt L.symmR (Args.ofList 4 [g, a, b, t])) p

def transEq {g a b c : Term} (p : L.Truth (readE L.K.V g a b)) (q : L.Truth (readE L.K.V g b c)) :
    L.Truth (readE L.K.V g a c) :=
  L.mp (L.mp (L.K.truthAt L.transE (Args.ofList 4 [g, a, b, c])) p) q

/-- Transitivity; the second premise is needed only as an equation. -/
def transFull {g a b c t : Term} (p : L.Truth (readR L.K.V g a b t)) (q : L.Truth (readE L.K.V g b c)) :
    L.Truth (readR L.K.V g a c t) :=
  L.mp (L.mp (L.K.truthAt L.transR (Args.ofList 5 [g, a, b, c, t])) p) q

/-! ### Congruence -/

def appEq {g f f' x x' : Term} (hf : L.Truth (readE L.K.V g f f')) (hx : L.Truth (readE L.K.V g x x')) :
    L.Truth (readE L.K.V g (app L.K.V f x) (app L.K.V f' x')) :=
  L.mp (L.mp (L.K.truthAt L.appE (Args.ofList 5 [g, f, f', x, x'])) hf) hx

/-- Abstraction, as an equation: the domains are equal, and the bodies are
equal over the left domain. -/
def lamEq (g : List Term) {a a' b b' : Term} (ha : L.Truth (readE L.K.V (sat L.K.V R.G g) a a'))
    (hb : L.Truth (readE L.K.V (sat L.K.V R.G (a :: g)) b b')) :
    L.Truth (readE L.K.V (sat L.K.V R.G g) (lam L.K.V a b) (lam L.K.V a' b')) :=
  let law := L.K.truthAt L.lamE (Args.ofList 5 [sat L.K.V R.G g, a, a', b, b'])
  let r : L.Truth (readE L.K.V (round L.K.V (sat L.K.V R.G g)) (lam L.K.V a b) (lam L.K.V a' b')) :=
    L.mp (L.mp law (L.toRound R g ha)) (L.generalize hb)
  L.ofRound R g r

/-- Abstraction with its type, from the domain equation and the body's full reading. -/
def lamFull (g : List Term) {a a' b b' t : Term} (ha : L.Truth (readE L.K.V (sat L.K.V R.G g) a a'))
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) b b' t)) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (lam L.K.V a b) (lam L.K.V a' b') (pi L.K.V a t)) :=
  let law := L.K.truthAt L.lamR (Args.ofList 6 [sat L.K.V R.G g, a, a', b, b', t])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (lam L.K.V a b) (lam L.K.V a' b') (pi L.K.V a t)) :=
    L.mp (L.mp law (L.toRound R g ha)) (L.generalize hb)
  L.ofRound R g r

/-- A product, as an equation. -/
def piEq (g : List Term) {a a' b b' : Term} (ha : L.Truth (readE L.K.V (sat L.K.V R.G g) a a'))
    (hb : L.Truth (readE L.K.V (sat L.K.V R.G (a :: g)) b b')) :
    L.Truth (readE L.K.V (sat L.K.V R.G g) (pi L.K.V a b) (pi L.K.V a' b')) :=
  let law := L.K.truthAt L.piE (Args.ofList 5 [sat L.K.V R.G g, a, a', b, b'])
  let r : L.Truth (readE L.K.V (round L.K.V (sat L.K.V R.G g)) (pi L.K.V a b) (pi L.K.V a' b')) :=
    L.mp (L.mp law (L.toRound R g ha)) (L.generalize hb)
  L.ofRound R g r

/-- A product into `Prop` with its type, from the domain equation and the body's full reading. -/
def piPropFull (g : List Term) {a a' b b' : Term} (ha : L.Truth (readE L.K.V (sat L.K.V R.G g) a a'))
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) b b' (two L.K.V))) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (pi L.K.V a b) (pi L.K.V a' b') (two L.K.V)) :=
  let law := L.K.truthAt L.piRProp (Args.ofList 5 [sat L.K.V R.G g, a, a', b, b'])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (pi L.K.V a b) (pi L.K.V a' b') (two L.K.V)) :=
    L.mp (L.mp law (L.toRound R g ha)) (L.generalize hb)
  L.ofRound R g r

/-! ### Reduction and irrelevance -/

/-- Beta, as an equation, before the substitution is carried out. -/
def betaEq {g A e x : Term} (hx : L.Truth (readR L.K.V g x x A)) :
    L.Truth (readE L.K.V g (app L.K.V (lam L.K.V A e) x) (lett L.K.V x e)) :=
  L.mp (L.K.truthAt L.betaE (Args.ofList 4 [g, A, e, x])) hx

/-- One argument more: `f` equals the abstraction `fun A => e` under the substitution `s`, and `x` has the type
`A` under it. -/
def betaStepEq {g f A e s x : Term} (hf : L.Truth (readE L.K.V g f (comp L.K.V (lam L.K.V A e) s)))
    (hx : L.Truth (readR L.K.V g x x (comp L.K.V A s))) :
    L.Truth (readE L.K.V g (app L.K.V f x) (comp L.K.V e (pair L.K.V x s))) :=
  L.mp (L.mp (L.K.truthAt L.betaStep (Args.ofList 6 [g, f, A, e, s, x])) hf) hx

/-- Beta with the type of the reduct, before the substitutions are carried out. -/
def betaFull (g : List Term) {A e B x : Term}
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (A :: g)) e e B)) (hx : L.Truth (readR L.K.V (sat L.K.V R.G g) x x A)) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (app L.K.V (lam L.K.V A e) x) (lett L.K.V x e) (lett L.K.V x B)) :=
  let law := L.K.truthAt L.betaR (Args.ofList 5 [sat L.K.V R.G g, A, e, B, x])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (app L.K.V (lam L.K.V A e) x) (lett L.K.V x e)
      (lett L.K.V x B)) :=
    L.mp (L.mp law (L.generalize hb)) (L.toRound R g hx)
  L.ofRound R g r

/-- Eta, as an equation, before the weakening of the function is carried out. -/
def etaEq {g f A B : Term} (hf : L.Truth (readR L.K.V g f f (pi L.K.V A B))) :
    L.Truth (readE L.K.V g (lam L.K.V A (app L.K.V (lift L.K.V f) (bv L.K.V))) f) :=
  L.mp (L.K.truthAt L.etaE (Args.ofList 4 [g, f, A, B])) hf

/-- Eta with the type. -/
def etaFull {g f A B : Term} (hf : L.Truth (readR L.K.V g f f (pi L.K.V A B))) :
    L.Truth (readR L.K.V g (lam L.K.V A (app L.K.V (lift L.K.V f) (bv L.K.V))) f (pi L.K.V A B)) :=
  L.mp (L.K.truthAt L.etaR (Args.ofList 4 [g, f, A, B])) hf

/-- Two proofs of a proposition are equal. -/
def irrelEq {g p h k : Term} (hp : L.Truth (readR L.K.V g p p (two L.K.V)))
    (hh : L.Truth (readR L.K.V g h h p)) (hk : L.Truth (readR L.K.V g k k p)) :
    L.Truth (readE L.K.V g h k) :=
  L.mp (L.mp (L.mp (L.K.truthAt L.irrelE (Args.ofList 4 [g, p, h, k])) hp) hh) hk

/-- Two proofs of a proposition are equal, with the type. -/
def irrelFull {g p h k : Term} (hp : L.Truth (readR L.K.V g p p (two L.K.V)))
    (hh : L.Truth (readR L.K.V g h h p)) (hk : L.Truth (readR L.K.V g k k p)) :
    L.Truth (readR L.K.V g h k p) :=
  L.mp (L.mp (L.mp (L.K.truthAt L.irrelR (Args.ofList 4 [g, p, h, k])) hp) hh) hk

/-! ### Levels and sorts -/

/-- A guarded reading at the root gives the guarded typing. -/
def atRootGuard (Lv : LevelLaws base L.K) {v t : Term} (p : L.Truth (readR L.K.V R.G v v t)) :
    L.Truth (imp L.K.V R.G (mem L.K.V v t)) :=
  L.mp (L.K.truthAt Lv.rootGuard (Args.ofList 3 [R.G, v, t])) p

/-- A product at levels `u` and `v`, from the domain's and the body's full
readings in their sorts: it lies in the sort of `imax u v`. The levels are
naturals and the chain covers their max, under the context predicate. -/
def piSortFull (Sr : SortLaws base L.K) (g : List Term) {a a' b b' u v : Term}
    (hu : L.Truth (imp L.K.V (sat L.K.V R.G g) (natT L.K.V u)))
    (hv : L.Truth (imp L.K.V (sat L.K.V R.G g) (natT L.K.V v)))
    (hc : L.Truth (imp L.K.V (sat L.K.V R.G g) (chainT L.K.V (joinT L.K.V u v))))
    (ha : L.Truth (readR L.K.V (sat L.K.V R.G g) a a' (sortOfT L.K.V u)))
    (hb : L.Truth (readR L.K.V (sat L.K.V R.G (a :: g)) b b' (lift L.K.V (sortOfT L.K.V v)))) :
    L.Truth (readR L.K.V (sat L.K.V R.G g) (pi L.K.V a b) (pi L.K.V a' b') (sortOfT L.K.V (imaxT L.K.V u v))) :=
  let law := L.K.truthAt Sr.piRSort (Args.ofList 7 [sat L.K.V R.G g, u, v, a, a', b, b'])
  let r : L.Truth (readR L.K.V (round L.K.V (sat L.K.V R.G g)) (pi L.K.V a b) (pi L.K.V a' b')
      (sortOfT L.K.V (imaxT L.K.V u v))) :=
    L.mp (L.mp (L.mp (L.mp (L.mp law (L.toRound R g hu)) (L.toRound R g hv)) (L.toRound R g hc))
      (L.toRound R g ha)) (L.generalize hb)
  L.ofRound R g r

end Library

end Mettapedia.Languages.Micromath.LeanModel
