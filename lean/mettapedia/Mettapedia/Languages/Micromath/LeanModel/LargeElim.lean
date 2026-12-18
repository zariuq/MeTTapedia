module

public import Mettapedia.Languages.Micromath.LeanModel.Menagerie

/-!
# Large elimination, one law instance per inference

A proposition with no constructor, or with one constructor whose fields are
propositions, eliminates into every sort (Carneiro, *The Type Theory of Lean*,
§5.2). Its recursor is then a function and not a proof: given the motive and
the minor premise, it sends every proof of the proposition to the minor premise
applied to the proof `false` for each field. That value is in the motive at
the proof because the proposition has one proof, `false`, and because its
skeleton, when inhabited, says that each field holds:

* a member of a truncation is `false`, and the truncation then holds;
* a truncated sum whose right summand is empty holds when its left summand does;
* a truncated dependent pair over a proposition holds when the proposition
  does, and its family then holds at `false`;
* the truncation of the empty type does not hold.

These are the laws `trunc-only-false`, `trunc-holds`, `trunc-sum-false`,
`trunc-sigma-prop`, `trunc-sigma-next` and `trunc-false-absurd` of
`MettaKernel/Curriculum/Micromath/LeanModel/lean-laws.c`, proved once in
Micromath and checked against their templates here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates

namespace Laws

/-- A member of a truncation is `false`. -/
def truncOnlyFalse : Law :=
  let g := P 3 0; let a := P 3 1; let t := P 3 2
  ⟨"trunc-only-false", 3, imp (full g t t (trunc a)) (eqn' g t fls)⟩

/-- A truncation with a member holds. -/
def truncHolds : Law :=
  let g := P 3 0; let a := P 3 1; let t := P 3 2
  ⟨"trunc-holds", 3, imp (full g t t (trunc a)) (holds g (trunc a))⟩

/-- A truncated sum whose right summand is empty holds when its left summand does. -/
def truncSumFalse : Law :=
  let g := P 2 0; let a := P 2 1
  ⟨"trunc-sum-false", 2, imp (holds g (trunc (sum a fls))) (holds g (trunc a))⟩

/-- A truncated dependent pair over a proposition: the proposition holds. -/
def truncSigmaProp : Law :=
  let g := P 3 0; let f := P 3 1; let b := P 3 2
  ⟨"trunc-sigma-prop", 3, imp (full g f f two) (imp (holds g (trunc (sigma f b))) (holds g f))⟩

/-- A truncated dependent pair over a proposition: its family holds at `false`. -/
def truncSigmaNext : Law :=
  let g := P 3 0; let f := P 3 1; let b := P 3 2
  ⟨"trunc-sigma-next", 3, imp (full g f f two) (imp (holds g (trunc (sigma f b))) (holds g (trunc (lett fls b))))⟩

/-- The truncation of the empty type does not hold: anything follows from it. -/
def truncFalseAbsurd : Law :=
  let g := P 3 0; let x := P 3 1; let t := P 3 2
  ⟨"trunc-false-absurd", 3, imp (holds g (trunc fls)) (full g x x t)⟩

/-- The laws of large elimination, in the order of the C catalog. -/
def largeRules : List Law := [truncOnlyFalse, truncHolds, truncSumFalse, truncSigmaProp, truncSigmaNext, truncFalseAbsurd]

end Laws

/-- The laws of large elimination, present when the dump defines the menagerie. -/
structure LargeLaws (base : Facts) (K : Kit base) where
  onlyFalse : TDeriv base (eqn K.V.T (Laws.truncOnlyFalse.formal K.V))
  holds : TDeriv base (eqn K.V.T (Laws.truncHolds.formal K.V))
  sumFalse : TDeriv base (eqn K.V.T (Laws.truncSumFalse.formal K.V))
  sigmaProp : TDeriv base (eqn K.V.T (Laws.truncSigmaProp.formal K.V))
  sigmaNext : TDeriv base (eqn K.V.T (Laws.truncSigmaNext.formal K.V))
  absurd : TDeriv base (eqn K.V.T (Laws.truncFalseAbsurd.formal K.V))

namespace Library

variable {base : Facts} (L : Library base) (Lg : LargeLaws base L.K)

/-- A member of a truncation is `false`. -/
def truncOnlyFalse {g a t : Term} (ht : L.Truth (readR L.K.V g t t (trunc L.K.V a))) :
    L.Truth (readE L.K.V g t (falsity L.K.V)) :=
  L.mp (L.K.truthAt Lg.onlyFalse (Args.ofList 3 [g, a, t])) ht

/-- A truncation with a member holds. -/
def truncHolds {g a t : Term} (ht : L.Truth (readR L.K.V g t t (trunc L.K.V a))) : L.Holds g (trunc L.K.V a) :=
  L.mp (L.K.truthAt Lg.holds (Args.ofList 3 [g, a, t])) ht

/-- A truncated sum whose right summand is empty holds when its left summand does. -/
def truncSumFalse {g a : Term} (h : L.Holds g (trunc L.K.V (sum L.K.V a (falsity L.K.V)))) :
    L.Holds g (trunc L.K.V a) :=
  L.mp (L.K.truthAt Lg.sumFalse (Args.ofList 2 [g, a])) h

/-- A truncated dependent pair over a proposition: the proposition holds. -/
def truncSigmaProp {g f b : Term} (hf : L.Truth (readR L.K.V g f f (two L.K.V)))
    (h : L.Holds g (trunc L.K.V (sigma L.K.V f b))) : L.Holds g f :=
  L.mp (L.mp (L.K.truthAt Lg.sigmaProp (Args.ofList 3 [g, f, b])) hf) h

/-- A truncated dependent pair over a proposition: its family holds at `false`. -/
def truncSigmaNext {g f b : Term} (hf : L.Truth (readR L.K.V g f f (two L.K.V)))
    (h : L.Holds g (trunc L.K.V (sigma L.K.V f b))) : L.Holds g (trunc L.K.V (lett L.K.V (falsity L.K.V) b)) :=
  L.mp (L.mp (L.K.truthAt Lg.sigmaNext (Args.ofList 3 [g, f, b])) hf) h

/-- The truncation of the empty type does not hold: anything follows from it. -/
def truncFalseAbsurd {g : Term} (x t : Term) (h : L.Holds g (trunc L.K.V (falsity L.K.V))) :
    L.Truth (readR L.K.V g x x t) :=
  L.mp (L.K.truthAt Lg.absurd (Args.ofList 3 [g, x, t])) h

end Library

end Mettapedia.Languages.Micromath.LeanModel
