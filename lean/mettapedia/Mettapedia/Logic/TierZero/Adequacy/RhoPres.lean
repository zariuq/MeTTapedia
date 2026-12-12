module

public import Mettapedia.Logic.TierZero.LogicalFramework.Spaces
public import Mettapedia.GSLT.Contracts.PaperRhoStructuralCongruence

/-!
# The rho calculus as a tier-0 presentation

`rhoRules` is the reflective higher-order calculus of Meredith and Radestock (2005) as rules of the
logical framework: structural congruence, name equivalence, the COMM substitution, COMM in a
parallel context, and runs. The syntax is the paper's, `GSLT.Contracts.PaperRho` (names are bound
variables or quotations; processes are `0`, `P | Q`, `x!(P)`, `for (y <- x) P` and `*x`), with the
framework's binder for the one binder of the calculus.

## Encoding

* processes: `rho:nil`, `(rho:par P Q)`, `(rho:send X P)`, `(rho:drop X)`, and
  `(rho:recv X (bind rho:name B))`: the receiver's body `B` calls the received name `(bv 0)`, so
  `for (y <- x) P` binds `y` natively and alpha-equivalent processes are one term;
* names: a bound name is the framework's bound variable `(bv i)`; a quotation is `(rho:quote P)`.

## Judgments

* `(rho.sc P Q)`: structural congruence, the least congruence with the parallel monoid laws, names
  compared by name equivalence;
* `(rho.ne X Y)`: name equivalence: quote/dequote `@*@P ≡N @P`, and congruent code under a quote;
* `(rho.subst Q A R)`: COMM substitution: `A = (bind rho:name B)` receives `@Q`; `R` is `B` with
  every drop of the received name replaced by `Q` (dequotation) and every other occurrence by
  `(rho:quote Q)`;
* `(rho.step P P')`: one COMM in a parallel context, up to structural congruence on both sides;
* `(rho.run P P')`: zero or more steps, up to structural congruence.

## The rules

Ten rules of structural congruence and five of name equivalence, one per law of the paper's
congruence (`PaperRho.Congruence`, `PaperRho.NameEquivalence`); the axioms cite the terms they
speak of (`given`). The substitution is one rule over the framework's own side conditions: open the
body at the marker `rho:hole` (`is … (open …)`), which the body does not contain
(`absent-from`), then replace `(rho:drop rho:hole)` by `Q` and `rho:hole` by `(rho:quote Q)`
(`is … (subst …)`, outermost first). COMM in a context (`rho:comm`) reads the redex
`(x!(Q) | for (y <- x') B) | R` up to structural congruence, asks `x ≡N x'`, substitutes, and
reaches the target up to structural congruence. Runs are `rho:run.refl` and `rho:run.step`.

Quotation seals: the quote/dequote law is stated for a quotation, `@*@P ≡N @P`. A quotation's code
is closed on the processes the calculus speaks of (no bound name reaches into a quotation, as in the
reference), so no instance of the general law is lost there; and no derivation can spell a bound
name `y` as `@*y`, a spelling on which the substitution's syntactic matching would differ from the
paper's whole-name test.

Example (`Controls`): the rules are determined. Negative example: a substitution rule that opens
the body before the premise that binds it is not determined, so admission refuses it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho

/-! ## Terms -/

/-- `rho:nil`. -/
def nilT : Tm := sym "rho:nil"
/-- `(rho:par P Q)`. -/
def parT (p q : Tm) : Tm := ex [sym "rho:par", p, q]
/-- `(rho:send X P)`. -/
def sendT (x p : Tm) : Tm := ex [sym "rho:send", x, p]
/-- `(bind rho:name B)`: the abstraction of a receiver. -/
def absT (b : Tm) : Tm := bnd (sym "rho:name") b
/-- `(rho:recv X (bind rho:name B))`. -/
def recvT (x b : Tm) : Tm := ex [sym "rho:recv", x, absT b]
/-- `(rho:drop X)`. -/
def dropT (x : Tm) : Tm := ex [sym "rho:drop", x]
/-- `(rho:quote P)`. -/
def quoteT (p : Tm) : Tm := ex [sym "rho:quote", p]
/-- The marker at which the substitution opens a body. -/
def holeT : Tm := sym "rho:hole"

mutual

/-- **A name as a kernel term**: a bound name is the framework's bound variable. -/
def nameT : Name → Tm
  | .bound i => .idx i
  | .quote p => quoteT (procT p)

/-- **A process as a kernel term.** -/
def procT : Process → Tm
  | .zero => nilT
  | .par p q => parT (procT p) (procT q)
  | .send x p => sendT (nameT x) (procT p)
  | .receive x p => recvT (nameT x) (procT p)
  | .drop x => dropT (nameT x)

end

/-- `(rho.sc P Q)`. -/
def scT (p q : Tm) : Tm := jd "rho.sc" [p, q]
/-- `(rho.ne X Y)`. -/
def neT (x y : Tm) : Tm := jd "rho.ne" [x, y]
/-- `(rho.subst Q A R)`. -/
def subT (q a r : Tm) : Tm := jd "rho.subst" [q, a, r]
/-- `(rho.step P P')`. -/
def stepT (p p' : Tm) : Tm := jd "rho.step" [p, p']
/-- `(rho.run P P')`. -/
def runT (p p' : Tm) : Tm := jd "rho.run" [p, p']

/-! ## Patterns -/

/-- `rho:nil`. -/
def nilP : Pat := psym "rho:nil"
/-- `(rho:par P Q)`. -/
def parP (p q : Pat) : Pat := pex [psym "rho:par", p, q]
/-- `(rho:send X P)`. -/
def sendP (x p : Pat) : Pat := pex [psym "rho:send", x, p]
/-- `(bind rho:name B)`. -/
def absP (b : Pat) : Pat := pbnd (psym "rho:name") b
/-- `(rho:recv X (bind rho:name B))`. -/
def recvP (x b : Pat) : Pat := pex [psym "rho:recv", x, absP b]
/-- `(rho:drop X)`. -/
def dropP (x : Pat) : Pat := pex [psym "rho:drop", x]
/-- `(rho:quote P)`. -/
def quoteP (p : Pat) : Pat := pex [psym "rho:quote", p]
/-- `rho:hole`. -/
def holeP : Pat := psym "rho:hole"

/-- `(rho.sc P Q)`. -/
def scJ (p q : Pat) : Pat := pjd "rho.sc" [p, q]
/-- `(rho.ne X Y)`. -/
def neJ (x y : Pat) : Pat := pjd "rho.ne" [x, y]
/-- `(rho.subst Q A R)`. -/
def subJ (q a r : Pat) : Pat := pjd "rho.subst" [q, a, r]
/-- `(rho.step P P')`. -/
def stepJ (p p' : Pat) : Pat := pjd "rho.step" [p, p']
/-- `(rho.run P P')`. -/
def runJ (p p' : Pat) : Pat := pjd "rho.run" [p, p']

/-- The substitution of a received process `Q`: `(((rho:drop rho:hole) Q) (rho:hole (rho:quote Q)))`.
The first key is the drop of the received name, which runs `Q`; the second is every other
occurrence of it, which holds `@Q`. -/
def commPairsP (q : Pat) : Pat := pex [pex [dropP holeP, q], pex [holeP, quoteP q]]

/-! ## Structural congruence -/

/-- `rho:sc.refl` (p): `(given p) ⊢ (rho.sc p p)`. -/
def scReflRule : Rule := ⟨1, [.given (pv 0)], scJ (pv 0) (pv 0)⟩

/-- `rho:sc.symm` (p q): `(rho.sc p q) ⊢ (rho.sc q p)`. -/
def scSymmRule : Rule := ⟨2, [.judg (scJ (pv 0) (pv 1))], scJ (pv 1) (pv 0)⟩

/-- `rho:sc.trans` (p q r): `(rho.sc p q) (rho.sc q r) ⊢ (rho.sc p r)`. -/
def scTransRule : Rule :=
  ⟨3, [.judg (scJ (pv 0) (pv 1)), .judg (scJ (pv 1) (pv 2))], scJ (pv 0) (pv 2)⟩

/-- `rho:sc.unit` (p): `(given p) ⊢ (rho.sc (rho:par p rho:nil) p)`. -/
def scUnitRule : Rule := ⟨1, [.given (pv 0)], scJ (parP (pv 0) nilP) (pv 0)⟩

/-- `rho:sc.swap` (p q): `(given p) (given q) ⊢ (rho.sc (rho:par p q) (rho:par q p))`. -/
def scSwapRule : Rule :=
  ⟨2, [.given (pv 0), .given (pv 1)], scJ (parP (pv 0) (pv 1)) (parP (pv 1) (pv 0))⟩

/-- `rho:sc.assoc` (p q r): `(given p) (given q) (given r)
⊢ (rho.sc (rho:par (rho:par p q) r) (rho:par p (rho:par q r)))`. -/
def scAssocRule : Rule :=
  ⟨3, [.given (pv 0), .given (pv 1), .given (pv 2)],
    scJ (parP (parP (pv 0) (pv 1)) (pv 2)) (parP (pv 0) (parP (pv 1) (pv 2)))⟩

/-- `rho:sc.par` (p p' q q'): `(rho.sc p p') (rho.sc q q') ⊢ (rho.sc (rho:par p q) (rho:par p' q'))`. -/
def scParRule : Rule :=
  ⟨4, [.judg (scJ (pv 0) (pv 1)), .judg (scJ (pv 2) (pv 3))], scJ (parP (pv 0) (pv 2)) (parP (pv 1) (pv 3))⟩

/-- `rho:sc.send` (x y p q): `(rho.ne x y) (rho.sc p q) ⊢ (rho.sc (rho:send x p) (rho:send y q))`. -/
def scSendRule : Rule :=
  ⟨4, [.judg (neJ (pv 0) (pv 1)), .judg (scJ (pv 2) (pv 3))], scJ (sendP (pv 0) (pv 2)) (sendP (pv 1) (pv 3))⟩

/-- `rho:sc.recv` (x y p q): `(rho.ne x y) (rho.sc p q)
⊢ (rho.sc (rho:recv x (bind rho:name p)) (rho:recv y (bind rho:name q)))`: the bodies are compared
under the binder. -/
def scRecvRule : Rule :=
  ⟨4, [.judg (neJ (pv 0) (pv 1)), .judg (scJ (pv 2) (pv 3))], scJ (recvP (pv 0) (pv 2)) (recvP (pv 1) (pv 3))⟩

/-- `rho:sc.drop` (x y): `(rho.ne x y) ⊢ (rho.sc (rho:drop x) (rho:drop y))`. -/
def scDropRule : Rule := ⟨2, [.judg (neJ (pv 0) (pv 1))], scJ (dropP (pv 0)) (dropP (pv 1))⟩

/-! ## Name equivalence -/

/-- `rho:ne.refl` (x): `(given x) ⊢ (rho.ne x x)`. -/
def neReflRule : Rule := ⟨1, [.given (pv 0)], neJ (pv 0) (pv 0)⟩

/-- `rho:ne.symm` (x y): `(rho.ne x y) ⊢ (rho.ne y x)`. -/
def neSymmRule : Rule := ⟨2, [.judg (neJ (pv 0) (pv 1))], neJ (pv 1) (pv 0)⟩

/-- `rho:ne.trans` (x y z): `(rho.ne x y) (rho.ne y z) ⊢ (rho.ne x z)`. -/
def neTransRule : Rule :=
  ⟨3, [.judg (neJ (pv 0) (pv 1)), .judg (neJ (pv 1) (pv 2))], neJ (pv 0) (pv 2)⟩

/-- `rho:ne.quote-drop` (p): `(given p) ⊢ (rho.ne (rho:quote (rho:drop (rho:quote p))) (rho:quote p))`:
quote and dequote cancel on a quotation. -/
def neQuoteDropRule : Rule :=
  ⟨1, [.given (pv 0)], neJ (quoteP (dropP (quoteP (pv 0)))) (quoteP (pv 0))⟩

/-- `rho:ne.quote` (p q): `(rho.sc p q) ⊢ (rho.ne (rho:quote p) (rho:quote q))`. -/
def neQuoteRule : Rule := ⟨2, [.judg (scJ (pv 0) (pv 1))], neJ (quoteP (pv 0)) (quoteP (pv 1))⟩

/-! ## Substitution, COMM, runs -/

/-- `rho:subst` (q b b₁ r): `(given q) (given (bind rho:name b)) (absent-from rho:hole b)
(is b₁ (open b rho:hole)) (is r (subst (((rho:drop rho:hole) q) (rho:hole (rho:quote q))) b₁))
⊢ (rho.subst q (bind rho:name b) r)`. The kernel computes `open` and `subst` on locally closed
values only, so the body has no free name but the received one and `q` is closed. -/
def substRule : Rule :=
  ⟨4, [.given (pv 0), .given (absP (pv 1)), .absent holeP (pv 1), .isOpen (pv 2) (pv 1) holeP,
      .isSubst (pv 3) (commPairsP (pv 0)) (pv 2)],
    subJ (pv 0) (absP (pv 1)) (pv 3)⟩

/-- `rho:comm` (p x q y b rest r p'), COMM in a parallel context:
`(rho.sc p (rho:par (rho:par (rho:send x q) (rho:recv y (bind rho:name b))) rest)) (rho.ne x y)
(rho.subst q (bind rho:name b) r) (rho.sc (rho:par r rest) p') ⊢ (rho.step p p')`. -/
def commRule : Rule :=
  ⟨8, [.judg (scJ (pv 0) (parP (parP (sendP (pv 1) (pv 2)) (recvP (pv 3) (pv 4))) (pv 5))),
      .judg (neJ (pv 1) (pv 3)), .judg (subJ (pv 2) (absP (pv 4)) (pv 6)),
      .judg (scJ (parP (pv 6) (pv 5)) (pv 7))],
    stepJ (pv 0) (pv 7)⟩

/-- `rho:run.refl` (p q): `(rho.sc p q) ⊢ (rho.run p q)`. -/
def runReflRule : Rule := ⟨2, [.judg (scJ (pv 0) (pv 1))], runJ (pv 0) (pv 1)⟩

/-- `rho:run.step` (p q r): `(rho.step p q) (rho.run q r) ⊢ (rho.run p r)`. -/
def runStepRule : Rule :=
  ⟨3, [.judg (stepJ (pv 0) (pv 1)), .judg (runJ (pv 1) (pv 2))], runJ (pv 0) (pv 2)⟩

/-- **The rho calculus as rules.** -/
def rhoRules : List (String × Rule) :=
  [("rho:sc.refl", scReflRule), ("rho:sc.symm", scSymmRule), ("rho:sc.trans", scTransRule),
   ("rho:sc.unit", scUnitRule), ("rho:sc.swap", scSwapRule), ("rho:sc.assoc", scAssocRule),
   ("rho:sc.par", scParRule), ("rho:sc.send", scSendRule), ("rho:sc.recv", scRecvRule),
   ("rho:sc.drop", scDropRule),
   ("rho:ne.refl", neReflRule), ("rho:ne.symm", neSymmRule), ("rho:ne.trans", neTransRule),
   ("rho:ne.quote-drop", neQuoteDropRule), ("rho:ne.quote", neQuoteRule),
   ("rho:subst", substRule), ("rho:comm", commRule),
   ("rho:run.refl", runReflRule), ("rho:run.step", runStepRule)]

/-- The judgments of the presentation, with their arities. -/
def rhoJudgments : List (String × ℕ) :=
  [("rho.sc", 2), ("rho.ne", 2), ("rho.subst", 3), ("rho.step", 2), ("rho.run", 2)]

/-- The rule table. -/
def rhoTable : Env String := envOf rhoRules

/-- **The presentation**, in a claim's frame. -/
abbrev rhoPres (fr : Frame) : Presentation.{0} := presOf rhoTable fr

/-- The presentation as admissions: the judgments, then the rules. -/
def admissions : List (Admission String) :=
  rhoJudgments.map (fun x => .judgment x.1 x.2) ++ rhoRules.map fun x => .rule x.1 x.2

/-! ## Quotation seals

A **sealed** process at depth `d` has its free bound names below `d`, and the code of each of its
quotations closed: no binder reaches into a quotation. These are the processes of the reference
(its quote-sealing scope discipline); `ScopedProcess` of `PaperRho` also admits a quotation of a
drop of a bound name, which is not sealed. -/

mutual

/-- A sealed name at depth `d`. -/
def sealedN : ℕ → Name → Bool
  | d, .bound i => decide (i < d)
  | _, .quote p => sealedP 0 p

/-- A sealed process at depth `d`. -/
def sealedP : ℕ → Process → Bool
  | _, .zero => true
  | d, .par p q => sealedP d p && sealedP d q
  | d, .send x p => sealedN d x && sealedP d p
  | d, .receive x p => sealedN d x && sealedP (d + 1) p
  | d, .drop x => sealedN d x

end

/-! ## Controls -/

namespace Controls

/-- Every rule is determined: the kernel's matching finds its formals. -/
theorem rhoRules_determined : rhoRules.all (fun x => x.2.determinedB) = true := by decide

/-- A substitution rule that opens the body before the premise binding it is not determined. -/
theorem early_open_refused :
    (⟨4, [.given (pv 0), .isOpen (pv 2) (pv 1) holeP, .given (absP (pv 1)), .absent holeP (pv 1),
      .isSubst (pv 3) (commPairsP (pv 0)) (pv 2)], subJ (pv 0) (absP (pv 1)) (pv 3)⟩ : Rule).determinedB =
      false := by
  decide

/-- The process `@0!(0) | for (y <- @0) *y` and its sealedness; a quotation of a drop of the bound
name is not sealed. -/
theorem sealed_examples :
    sealedP 0 (.par (.send (.quote .zero) .zero) (.receive (.quote .zero) (.drop (.bound 0)))) = true ∧
      sealedP 0 (.receive (.quote .zero) (.send (.quote (.drop (.bound 0))) .zero)) = false := by
  decide

end Controls

end Mettapedia.Logic.TierZero.Adequacy.Rho
