module

public import Mettapedia.Languages.Micromath.Templates

/-!
# The laws of the Aczel model of Lean, as templates

These are the statements that `MettaKernel/Curriculum/Micromath/LeanModel/lean-laws.c`
defines and `prove-lean-laws.c` proves once in Micromath, parameter for
parameter. The library reads each proved law back from the proof and checks
it against the template here before any instance is used.

A judgment `Γ ⊢ e ≡ e' : T` is read as `imp(G, and(eq(e,e'), in(e,T)))`, or as
`imp(G, eq(e,e'))` when only the equation is needed. `G` is the context
predicate: `true` for the empty context and `and(in(bvar0, lift A), lift G)` for
`A :: Γ`. A binder law concludes under `round(G)`: Micromath's truth values form
a Boolean algebra larger than `{false, true}`, and a premise under a binder
constrains only the rounded predicate. Every context predicate is a
proposition, and the rounding laws prove `round(G) = G` for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Templates

namespace Laws

section Builders
variable {s : Shape}
abbrev imp (a b : Tmpl s) : Tmpl s := .op .imp a b
abbrev and' (a b : Tmpl s) : Tmpl s := .op .and a b
abbrev eq' (a b : Tmpl s) : Tmpl s := .op .eq a b
abbrev mem (a b : Tmpl s) : Tmpl s := .op .mem a b
abbrev comp (a b : Tmpl s) : Tmpl s := .op .comp a b
abbrev pair (a b : Tmpl s) : Tmpl s := .op .pair a b
abbrev app (a b : Tmpl s) : Tmpl s := .op .app a b
abbrev lam (a b : Tmpl s) : Tmpl s := .op .lam a b
abbrev pi (a b : Tmpl s) : Tmpl s := .op .pi a b
abbrev lett (a b : Tmpl s) : Tmpl s := .op .lett a b
abbrev lift (a : Tmpl s) : Tmpl s := .un .lift a
abbrev all (a : Tmpl s) : Tmpl s := .un .all a
abbrev round (a : Tmpl s) : Tmpl s := .un .round a
abbrev next (a : Tmpl s) : Tmpl s := .un .next a
abbrev trunc (a : Tmpl s) : Tmpl s := .un .trunc a
abbrev sum (a b : Tmpl s) : Tmpl s := .op .sum a b
abbrev sigma (a b : Tmpl s) : Tmpl s := .op .sigma a b
abbrev bv : Tmpl s := .const .bvar0
abbrev tru : Tmpl s := .const .truth
abbrev two : Tmpl s := .const .two
/-- The empty set: the proof of every proposition, and the empty type. -/
abbrev fls : Tmpl s := .const .falsity
/-- The full reading of a judgment. -/
abbrev full (g a b t : Tmpl s) : Tmpl s := imp g (and' (eq' a b) (mem a t))
/-- The equation reading of a judgment. -/
abbrev eqn' (g a b : Tmpl s) : Tmpl s := imp g (eq' a b)
/-- The context predicate one binder deeper. -/
abbrev under (g a : Tmpl s) : Tmpl s := and' (mem bv (lift a)) (lift g)
/-- A proposition holds: its proof `false` is a member. -/
abbrev holds (g p : Tmpl s) : Tmpl s := full g fls fls p
/-- The motive `c` at the proof `false`, under one binder. -/
abbrev atFalse (c : Tmpl s) : Tmpl s := app (lift c) fls
abbrev not' (a : Tmpl s) : Tmpl s := .un .not a
abbrev nat' (a : Tmpl s) : Tmpl s := .un .nat a
abbrev succ' (a : Tmpl s) : Tmpl s := .un .succ a
abbrev join' (a b : Tmpl s) : Tmpl s := .op .join a b
abbrev pred' (a : Tmpl s) : Tmpl s := .un .pred a
abbrev subset' (a b : Tmpl s) : Tmpl s := .op .subset a b
abbrev imax' (a b : Tmpl s) : Tmpl s := .op .imax a b
abbrev sortOf' (a : Tmpl s) : Tmpl s := .un .sortOf a
abbrev chain' (a : Tmpl s) : Tmpl s := .un .chain a
/-- A nonzero level. -/
abbrev nonzero (a : Tmpl s) : Tmpl s := not' (eq' a fls)
end Builders

/-! ### Rule laws -/

def eqRefl : Law := ⟨"eq-refl", 2, eqn' (P 2 0) (P 2 1) (P 2 1)⟩

def varZero : Law :=
  ⟨"var-zero", 2, imp (and' (mem bv (lift (P 2 0))) (P 2 1)) (and' (eq' bv bv) (mem bv (lift (P 2 0))))⟩

def weakenGuard : Law :=
  ⟨"weaken-guard", 3, imp (imp (P 3 1) (P 3 2)) (imp (and' (P 3 0) (P 3 1)) (P 3 2))⟩

/-- Weakening of a full reading by one binder. `h` states the domain of the new variable, so that the
predicate is that of the context below the binder. Every term is weakened. -/
def weakR : Law :=
  let g := P 5 0; let a := P 5 1; let b := P 5 2; let t := P 5 3; let h := P 5 4
  ⟨"weak-r", 5, imp (lift (full g a b t)) (full (and' h (lift g)) (lift a) (lift b) (lift t))⟩

/-- Weakening of an equation reading by one binder. -/
def weakE : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let h := P 4 3
  ⟨"weak-e", 4, imp (lift (eqn' g a b)) (eqn' (and' h (lift g)) (lift a) (lift b))⟩

def lamRefl : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let bt := P 4 3
  ⟨"lam-refl", 4, imp (all (imp (under g a) (and' (eq' b b) (mem b bt))))
    (full (round g) (lam a b) (lam a b) (pi a bt))⟩

def piReflProp : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"pi-refl-prop", 3, imp (all (imp (under g a) (and' (eq' b b) (mem b two))))
    (full (round g) (pi a b) (pi a b) two)⟩

def convFull : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let e := P 5 3; let e2 := P 5 4
  ⟨"conv-full", 5, imp (eqn' g a a2) (imp (full g e e2 a) (full g e e2 a2))⟩

def appFull : Law :=
  let g := P 7 0; let f := P 7 1; let f2 := P 7 2; let a := P 7 3; let b := P 7 4
  let x := P 7 5; let x2 := P 7 6
  ⟨"app-full", 7, imp (full g f f2 (pi a b))
    (imp (full g x x2 a) (full g (app f x) (app f2 x2) (lett x b)))⟩

def cited : Law :=
  let g := P 3 0; let c := P 3 1; let t := P 3 2
  ⟨"cited", 3, imp (mem c t) (full g c c t)⟩

def root : Law :=
  let a := P 2 0; let t := P 2 1
  ⟨"root", 2, imp (full tru a a t) (mem a t)⟩

/-! ### Rule laws for reduction, irrelevance and congruence -/

def betaE : Law :=
  let g := P 4 0; let a := P 4 1; let e := P 4 2; let x := P 4 3
  ⟨"beta-e", 4, imp (full g x x a) (eqn' g (app (lam a e) x) (lett x e))⟩

/-- Beta under a substitution. A function that equals an abstraction under `s`, applied to `x`: the argument
joins the substitution of the body. -/
def betaStep : Law :=
  let g := P 6 0; let f := P 6 1; let a := P 6 2; let e := P 6 3; let s := P 6 4; let x := P 6 5
  ⟨"beta-step", 6, imp (eqn' g f (comp (lam a e) s)) (imp (full g x x (comp a s))
    (eqn' g (app f x) (comp e (pair x s))))⟩

def betaR : Law :=
  let g := P 5 0; let a := P 5 1; let e := P 5 2; let bt := P 5 3; let x := P 5 4
  ⟨"beta-r", 5, imp (all (imp (under g a) (and' (eq' e e) (mem e bt))))
    (imp (full (round g) x x a) (full (round g) (app (lam a e) x) (lett x e) (lett x bt)))⟩

def etaE : Law :=
  let g := P 4 0; let f := P 4 1; let a := P 4 2; let bt := P 4 3
  ⟨"eta-e", 4, imp (full g f f (pi a bt)) (eqn' g (lam a (app (lift f) bv)) f)⟩

def etaR : Law :=
  let g := P 4 0; let f := P 4 1; let a := P 4 2; let bt := P 4 3
  ⟨"eta-r", 4, imp (full g f f (pi a bt)) (full g (lam a (app (lift f) bv)) f (pi a bt))⟩

def irrelE : Law :=
  let g := P 4 0; let p := P 4 1; let h := P 4 2; let k := P 4 3
  ⟨"irrel-e", 4, imp (full g p p two) (imp (full g h h p) (imp (full g k k p) (eqn' g h k)))⟩

def irrelR : Law :=
  let g := P 4 0; let p := P 4 1; let h := P 4 2; let k := P 4 3
  ⟨"irrel-r", 4, imp (full g p p two) (imp (full g h h p) (imp (full g k k p) (full g h k p)))⟩

def symmE : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"symm-e", 3, imp (eqn' g a b) (eqn' g b a)⟩

def symmR : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let t := P 4 3
  ⟨"symm-r", 4, imp (full g a b t) (full g b a t)⟩

def transE : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"trans-e", 4, imp (eqn' g a b) (imp (eqn' g b c) (eqn' g a c))⟩

def transR : Law :=
  let g := P 5 0; let a := P 5 1; let b := P 5 2; let c := P 5 3; let t := P 5 4
  ⟨"trans-r", 5, imp (full g a b t) (imp (eqn' g b c) (full g a c t))⟩

def appE : Law :=
  let g := P 5 0; let f := P 5 1; let f2 := P 5 2; let x := P 5 3; let x2 := P 5 4
  ⟨"app-e", 5, imp (eqn' g f f2) (imp (eqn' g x x2) (eqn' g (app f x) (app f2 x2)))⟩

def lamE : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"lam-e", 5, imp (eqn' (round g) a a2) (imp (all (imp (under g a) (eq' b b2)))
    (eqn' (round g) (lam a b) (lam a2 b2)))⟩

def lamR : Law :=
  let g := P 6 0; let a := P 6 1; let a2 := P 6 2; let b := P 6 3; let b2 := P 6 4; let bt := P 6 5
  ⟨"lam-r", 6, imp (eqn' (round g) a a2) (imp (all (imp (under g a) (and' (eq' b b2) (mem b bt))))
    (full (round g) (lam a b) (lam a2 b2) (pi a bt)))⟩

def piE : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"pi-e", 5, imp (eqn' (round g) a a2) (imp (all (imp (under g a) (eq' b b2)))
    (eqn' (round g) (pi a b) (pi a2 b2)))⟩

def piRProp : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"pi-r-prop", 5, imp (eqn' (round g) a a2) (imp (all (imp (under g a) (and' (eq' b b2) (mem b two))))
    (full (round g) (pi a b) (pi a2 b2) two))⟩

/-! ### The menagerie of inductive types

A block without recursive arguments is the sum of its constructors'
telescopes, each a chain of dependent pairs ending in the unit type `true`; a
proposition with small elimination is the truncation of that sum
(Carneiro, *The Type Theory of Lean*, §5). Its constructors and recursor are
proofs, which denote `false`. Eliminating into a proposition only needs the
motive `c` at the proof `false`. -/

def truncForm : Law := ⟨"trunc-form", 2, full (P 2 0) (trunc (P 2 1)) (trunc (P 2 1)) two⟩

def truncIntro : Law :=
  let g := P 3 0; let e := P 3 1; let a := P 3 2
  ⟨"trunc-intro", 3, imp (full g e e a) (holds g (trunc a))⟩

def truncElim : Law :=
  let g := P 4 0; let a := P 4 1; let c := P 4 2; let t := P 4 3
  ⟨"trunc-elim", 4, imp (full g t t (trunc a)) (imp (holds g (pi a (atFalse c))) (holds g (app c t)))⟩

def sumInl : Law :=
  let g := P 4 0; let e := P 4 1; let a := P 4 2; let b := P 4 3
  ⟨"sum-inl", 4, imp (full g e e a) (full g (pair fls e) (pair fls e) (sum a b))⟩

def sumInr : Law :=
  let g := P 4 0; let e := P 4 1; let a := P 4 2; let b := P 4 3
  ⟨"sum-inr", 4, imp (full g e e b) (full g (pair tru e) (pair tru e) (sum a b))⟩

def sigmaPair : Law :=
  let g := P 5 0; let x := P 5 1; let y := P 5 2; let a := P 5 3; let b := P 5 4
  ⟨"sigma-pair", 5, imp (full g x x a) (imp (full g y y (lett x b)) (full g (pair x y) (pair x y) (sigma a b)))⟩

def unitIntro : Law := ⟨"unit-intro", 1, holds (P 1 0) tru⟩

def piSum : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"pi-sum", 4, imp (holds g (pi a (atFalse c))) (imp (holds g (pi b (atFalse c)))
    (holds g (pi (sum a b) (atFalse c))))⟩

def piSigma : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"pi-sigma", 4, imp (holds g (pi a (pi b (atFalse (lift c))))) (holds g (pi (sigma a b) (atFalse c)))⟩

def piConst : Law :=
  let g := P 3 0; let a := P 3 1; let c := P 3 2
  ⟨"pi-const", 3, imp (holds g (app c fls)) (holds g (pi a (atFalse c)))⟩

def piEmpty : Law := ⟨"pi-empty", 2, holds (P 2 0) (pi fls (P 2 1))⟩

def piFalse : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"pi-false", 3, imp (all (imp (under g a) (and' (eq' fls fls) (mem fls b)))) (holds (round g) (pi a b))⟩

def inhabited : Law :=
  let g := P 3 0; let p := P 3 1; let h := P 3 2
  ⟨"inhabited", 3, imp (full g p p two) (imp (full g h h p) (holds g p))⟩

/-! ### Levels

A level is a natural number of the set library: zero is the empty set, the
successor is `a ∪ {a}`, the max is the union, the predecessor is the union of
the members, and `imax a b` is empty when `b` is and `a ∪ b` otherwise. Each
law of the level calculus of `LeanLogic.Universe` is one of these, read under a
guard `G`. -/

def andHead : Law := ⟨"and-head", 2, imp (and' (P 2 0) (P 2 1)) (P 2 0)⟩
def lvlNatZero : Law := ⟨"lvl-nat-zero", 1, imp (P 1 0) (nat' fls)⟩
def lvlNatSucc : Law :=
  let g := P 2 0; let a := P 2 1
  ⟨"lvl-nat-succ", 2, imp (imp g (nat' a)) (imp g (nat' (succ' a)))⟩
def lvlNatJoin : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-nat-join", 3, imp (imp g (nat' a)) (imp (imp g (nat' b)) (imp g (nat' (join' a b))))⟩
def lvlNatImax : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-nat-imax", 3, imp (imp g (nat' a)) (imp (imp g (nat' b)) (imp g (nat' (imax' a b))))⟩
def lvlNatPred : Law :=
  let g := P 2 0; let a := P 2 1
  ⟨"lvl-nat-pred", 2, imp (imp g (nat' a)) (imp g (nat' (pred' a)))⟩
def lvlFork : Law :=
  let g := P 3 0; let a := P 3 1; let p := P 3 2
  ⟨"lvl-fork", 3, imp (imp g (nat' a)) (imp (imp (and' (eq' a fls) g) p)
    (imp (imp (and' (eq' a (succ' (pred' a))) g) p) (imp g p)))⟩
def lvlSuccNe : Law := ⟨"lvl-succ-ne", 2, imp (P 2 0) (nonzero (succ' (P 2 1)))⟩
def lvlJoinNeL : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-join-ne-l", 3, imp (imp g (nonzero a)) (imp g (nonzero (join' a b)))⟩
def lvlJoinNeR : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-join-ne-r", 3, imp (imp g (nonzero b)) (imp g (nonzero (join' a b)))⟩
def lvlJoinZero : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-join-zero", 3, imp (eqn' g a fls) (imp (eqn' g b fls) (eqn' g (join' a b) fls))⟩
def lvlNeRewrite : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-ne-rewrite", 3, imp (eqn' g a b) (imp (imp g (nonzero b)) (imp g (nonzero a)))⟩
def lvlSuccJoin : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-succ-join", 3, imp (imp g (nat' a)) (imp (imp g (nat' b))
    (eqn' g (succ' (join' a b)) (join' (succ' a) (succ' b))))⟩
def lvlImaxZero : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-imax-zero", 3, imp (eqn' g b fls) (eqn' g (imax' a b) fls)⟩
def lvlImaxPos : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-imax-pos", 3, imp (imp g (nonzero b)) (eqn' g (imax' a b) (join' a b))⟩
def lvlLeBase : Law := ⟨"lvl-le-base", 2, imp (P 2 0) (subset' fls (P 2 1))⟩
def lvlLeRefl : Law := ⟨"lvl-le-refl", 2, imp (P 2 0) (subset' (P 2 1) (P 2 1))⟩
def lvlLeSucc : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-le-succ", 3, imp (imp g (nat' a)) (imp (imp g (nat' b))
    (imp (imp g (subset' a b)) (imp g (subset' (succ' a) (succ' b)))))⟩
def lvlLeRaise : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-le-raise", 3, imp (imp g (subset' a b)) (imp g (subset' a (succ' b)))⟩
def lvlLeJoin : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"lvl-le-join", 4, imp (imp g (subset' a c)) (imp (imp g (subset' b c)) (imp g (subset' (join' a b) c)))⟩
def lvlLeLeft : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"lvl-le-left", 4, imp (imp g (subset' a b)) (imp g (subset' a (join' b c)))⟩
def lvlLeRight : Law :=
  let g := P 4 0; let a := P 4 1; let b := P 4 2; let c := P 4 3
  ⟨"lvl-le-right", 4, imp (imp g (subset' a c)) (imp g (subset' a (join' b c)))⟩
def lvlAntisym : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-antisym", 3, imp (imp g (subset' a b)) (imp (imp g (subset' b a)) (eqn' g a b))⟩
def lvlLeMem : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"lvl-le-mem", 3, imp (imp g (nat' a)) (imp (imp g (nat' b))
    (imp (imp g (subset' (succ' a) b)) (imp g (mem a b))))⟩
def congSucc : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"cong-succ", 3, imp (eqn' g a b) (eqn' g (succ' a) (succ' b))⟩
def congPred : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"cong-pred", 3, imp (eqn' g a b) (eqn' g (pred' a) (pred' b))⟩
def congJoin : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"cong-join", 5, imp (eqn' g a a2) (imp (eqn' g b b2) (eqn' g (join' a b) (join' a2 b2)))⟩
def congImax : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"cong-imax", 5, imp (eqn' g a a2) (imp (eqn' g b b2) (eqn' g (imax' a b) (imax' a2 b2)))⟩
def lvlLeRewrite : Law :=
  let g := P 5 0; let a := P 5 1; let a2 := P 5 2; let b := P 5 3; let b2 := P 5 4
  ⟨"lvl-le-rewrite", 5, imp (eqn' g a a2) (imp (eqn' g b b2) (imp (imp g (subset' a b)) (imp g (subset' a2 b2))))⟩
def impRefl : Law := ⟨"imp-refl", 1, imp (P 1 0) (P 1 0)⟩
def andIntro : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"and-intro", 3, imp (imp g a) (imp (imp g b) (imp g (and' a b)))⟩
def impTrans : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"imp-trans", 3, imp (imp g a) (imp (imp a b) (imp g b))⟩
def rootGuard : Law :=
  let g := P 3 0; let a := P 3 1; let t := P 3 2
  ⟨"root-guard", 3, imp (full g a a t) (imp g (mem a t))⟩

/-! ### Sorts at a level

`sortOf n` is the sort of level `n`, by recursion: Prop, then the next sort.
`chain N` says that every sort below level `N` lies in the next sort. These
laws need the universe axioms. -/

def congSort : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"cong-sort", 3, imp (eqn' g a b) (eqn' g (sortOf' a) (sortOf' b))⟩
def sortZero : Law := ⟨"sort-zero", 1, eqn' (P 1 0) (sortOf' fls) two⟩
def sortSucc : Law :=
  let g := P 2 0; let n := P 2 1
  ⟨"sort-succ", 2, imp (imp g (nat' n)) (eqn' g (sortOf' (succ' n)) (next (sortOf' n)))⟩
def chainMono : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"chain-mono", 3, imp (imp g (chain' b)) (imp (imp g (subset' a b)) (imp g (chain' a)))⟩
def sortMono : Law :=
  let g := P 3 0; let a := P 3 1; let b := P 3 2
  ⟨"sort-mono", 3, imp (imp g (nat' a)) (imp (imp g (nat' b)) (imp (imp g (subset' a b))
    (imp (imp g (chain' b)) (imp g (subset' (sortOf' a) (sortOf' b))))))⟩
def sortInSort : Law :=
  let g := P 3 0; let a := P 3 1; let n := P 3 2
  ⟨"sort-in-sort", 3, imp (imp g (chain' n)) (imp (imp g (nat' a))
    (imp (imp g (mem a n)) (full g (sortOf' a) (sortOf' a) (sortOf' (succ' a)))))⟩
def piRSort : Law :=
  let g := P 7 0; let u := P 7 1; let v := P 7 2; let a := P 7 3; let a2 := P 7 4
  let b := P 7 5; let b2 := P 7 6; let r := round g
  ⟨"pi-r-sort", 7, imp (imp r (nat' u)) (imp (imp r (nat' v)) (imp (imp r (chain' (join' u v)))
    (imp (full r a a2 (sortOf' u)) (imp (all (imp (under g a) (and' (eq' b b2) (mem b (lift (sortOf' v))))))
      (full r (pi a b) (pi a2 b2) (sortOf' (imax' u v)))))))⟩
def chainOne : Law := ⟨"chain-one", 1, imp (P 1 0) (chain' (succ' fls))⟩

/-! ### Equational laws, proved as truths of `eq` -/

end Laws

/-- A proved equation between two templates; the C library proves it as
`true = eq(lhs, rhs)`. -/
structure EqLaw where
  name : String
  arity : Nat
  lhs : Tmpl (Shape.ofSize arity)
  rhs : Tmpl (Shape.ofSize arity)

/-- The truth that the C library proves. -/
abbrev EqLaw.law (E : EqLaw) : Law := ⟨E.name, E.arity, .op .eq E.lhs E.rhs⟩

/-- The equation over the formal parameters. -/
abbrev EqLaw.formal (V : Vocab) (E : EqLaw) : TClaim :=
  eqn (E.lhs.toTerm V (chain V Term.X)) (E.rhs.toTerm V (chain V Term.X))

namespace Laws

def impTrue : EqLaw := ⟨"imp-true", 1, imp tru (P 1 0), P 1 0⟩
def allTrue : EqLaw := ⟨"all-true", 1, all tru, tru⟩
def liftTrue : EqLaw := ⟨"lift-true", 1, lift tru, tru⟩

/-- Weakening distributes over an implication. -/
def liftImp : EqLaw := ⟨"lift-imp", 2, lift (imp (P 2 0) (P 2 1)), imp (lift (P 2 0)) (lift (P 2 1))⟩

def roundTrue : EqLaw := ⟨"round-true", 1, round tru, tru⟩
def roundAnd : EqLaw :=
  ⟨"round-and", 2, round (and' (P 2 0) (P 2 1)), and' (round (P 2 0)) (round (P 2 1))⟩
def roundIn : EqLaw := ⟨"round-in", 2, round (mem (P 2 0) (P 2 1)), mem (P 2 0) (P 2 1)⟩
def roundLift : EqLaw := ⟨"round-lift", 1, round (lift (P 1 0)), lift (round (P 1 0))⟩

def compTwo : EqLaw := ⟨"comp-two", 1, comp two (P 1 0), two⟩
def compApp : EqLaw :=
  ⟨"comp-app", 3, comp (app (P 3 0) (P 3 1)) (P 3 2), app (comp (P 3 0) (P 3 2)) (comp (P 3 1) (P 3 2))⟩

/-- Substitution through a binder: the binding argument moves under
`pair(bvar0, lift S)`. -/
abbrev binderLaw (name : String) (op : KOp) : EqLaw :=
  ⟨name, 3, comp (.op op (P 3 0) (P 3 1)) (P 3 2),
    .op op (comp (P 3 0) (P 3 2)) (comp (P 3 1) (pair bv (lift (P 3 2))))⟩

def compLam : EqLaw := binderLaw "comp-lam" .lam
def compPi : EqLaw := binderLaw "comp-pi" .pi
def compHead : EqLaw := ⟨"comp-head", 2, comp bv (pair (P 2 0) (P 2 1)), P 2 0⟩
def compLiftCons : EqLaw :=
  ⟨"comp-lift-cons", 3, comp (lift (P 3 0)) (pair (P 3 1) (P 3 2)), comp (P 3 0) (P 3 2)⟩
def compLift : EqLaw := ⟨"comp-lift", 2, comp (P 2 0) (lift (P 2 1)), lift (comp (P 2 0) (P 2 1))⟩
/-- What the constant `false` in the place of the context makes of a term does not depend on the context. -/
def compForget : EqLaw := ⟨"comp-forget", 2, comp (comp (P 2 0) fls) (P 2 1), comp (P 2 0) fls⟩
/-- Substitution in a weakened term below one more binder. -/
def compUp : EqLaw := ⟨"comp-up", 2, comp (lift (P 2 0)) (pair bv (lift (P 2 1))), lift (comp (P 2 0) (P 2 1))⟩

/-- A proof applied to anything is the proof. -/
def appFalse : EqLaw := ⟨"app-false", 1, app fls (P 1 0), fls⟩
def compFalse : EqLaw := ⟨"comp-false", 1, comp fls (P 1 0), fls⟩
def compTrue : EqLaw := ⟨"comp-true", 1, comp tru (P 1 0), tru⟩
def compTrunc : EqLaw := ⟨"comp-trunc", 2, comp (trunc (P 2 0)) (P 2 1), trunc (comp (P 2 0) (P 2 1))⟩
def compSum : EqLaw :=
  ⟨"comp-sum", 3, comp (sum (P 3 0) (P 3 1)) (P 3 2), sum (comp (P 3 0) (P 3 2)) (comp (P 3 1) (P 3 2))⟩
def compSigma : EqLaw := binderLaw "comp-sigma" .sigma

/-- Substitution through a pointwise operation of the levels. -/
abbrev compLaw1 (name : String) (op : KOp) : EqLaw :=
  ⟨name, 2, comp (.un op (P 2 0)) (P 2 1), .un op (comp (P 2 0) (P 2 1))⟩
abbrev compLaw2 (name : String) (op : KOp) : EqLaw :=
  ⟨name, 3, comp (.op op (P 3 0) (P 3 1)) (P 3 2), .op op (comp (P 3 0) (P 3 2)) (comp (P 3 1) (P 3 2))⟩

def roundNat : EqLaw := ⟨"round-nat", 1, round (nat' (P 1 0)), nat' (P 1 0)⟩
def compSucc : EqLaw := compLaw1 "comp-succ" .succ
def compJoin : EqLaw := compLaw2 "comp-join" .join
def compImax : EqLaw := compLaw2 "comp-imax" .imax
def compNat : EqLaw := compLaw1 "comp-nat" .nat
def roundChain : EqLaw := ⟨"round-chain", 1, round (chain' (P 1 0)), chain' (P 1 0)⟩
def compSort : EqLaw := compLaw1 "comp-sort" .sortOf
def compChain : EqLaw := compLaw1 "comp-chain" .chain

/-- The rule laws, in the order of the C catalog. -/
def rules : List Law :=
  [eqRefl, varZero, weakenGuard, weakR, weakE, lamRefl, piReflProp, convFull, appFull, cited, root,
   betaE, betaStep, betaR, etaE, etaR, irrelE, irrelR, symmE, symmR, transE, transR, appE, lamE, lamR, piE, piRProp]

/-- The rule laws of the menagerie, in the order of the C catalog. -/
def menagerieRules : List Law :=
  [truncForm, truncIntro, truncElim, sumInl, sumInr, sigmaPair, unitIntro, piSum, piSigma, piConst,
   piEmpty, piFalse, inhabited]

/-- The equational laws of the menagerie. -/
def menagerieEquations : List EqLaw := [appFalse, compFalse, compTrue, compTrunc, compSum, compSigma]

/-- The rule laws of the levels, in the order of the C catalog. -/
def levelRules : List Law :=
  [andHead, lvlNatZero, lvlNatSucc, lvlNatJoin, lvlNatImax, lvlNatPred, lvlFork, lvlSuccNe, lvlJoinNeL,
   lvlJoinNeR, lvlJoinZero, lvlNeRewrite, lvlSuccJoin, lvlImaxZero, lvlImaxPos, lvlLeBase, lvlLeRefl,
   lvlLeSucc, lvlLeRaise, lvlLeJoin, lvlLeLeft, lvlLeRight, lvlAntisym, lvlLeMem, congSucc, congPred,
   congJoin, congImax, rootGuard, lvlLeRewrite, impRefl, andIntro, impTrans]

/-- The equational laws of the levels. -/
def levelEquations : List EqLaw := [roundNat, compSucc, compJoin, compImax, compNat, compFalse]

/-- The rule laws of the sorts at a level. -/
def sortRules : List Law := [congSort, sortZero, sortSucc, chainMono, sortMono, sortInSort, piRSort, chainOne]

/-- The equational laws of the sorts at a level. -/
def sortEquations : List EqLaw := [roundChain, compSort, compChain]

/-- The equational laws, in the order of the C catalog. -/
def equations : List EqLaw :=
  [impTrue, allTrue, liftTrue, liftImp, roundTrue, roundAnd, roundIn, roundLift,
   compTwo, compApp, compLam, compPi, compHead, compLiftCons, compLift, compForget, compUp]

end Laws

end Mettapedia.Languages.Micromath.LeanModel
