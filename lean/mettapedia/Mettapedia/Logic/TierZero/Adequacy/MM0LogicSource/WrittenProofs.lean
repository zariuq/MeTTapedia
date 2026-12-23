module

public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms

/-!
# A proof in Peano arithmetic that leaves out its equation

The page of `peano.mm0` defines `a != b` by `~ a = b`, and its axiom `peano1` says `suc a != 0`. The theorem
`A. x ~ suc x = 0` needs both. Here a proof of it is written for the checker that is computed from the page: `peano1`
for a new number `x`, converted to `~ suc x = 0`, and then generalized (`neverZero`).

The conversion needs the equation `suc x != 0 == ~ suc x = 0`. The proof does not show it. The program finds it
(`neverZero_left`), unfolds the definitions on both sides, and approves the proof (`neverZero_approved`). So MM0 proves
the theorem (`neverZero_provable`).

`everyZero` converts the same axiom to `suc x = 0`. The program finds the statement of this proof as well,
`A. x suc x = 0`, and the equation `suc x != 0 == suc x = 0` (`everyZero_left`). The two sides have different
unfoldings. So the program refuses the proof (`everyZero_refused`), and the equation is not derivable
(`everyZero_fails`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.WrittenProofs

open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms objects)
open FamilyFormation (Site Position)
open JudgmentsWithProofs

/-! ## The language of the proofs -/

/-- The sorts of the checker: those of the page, and `Proof`. -/
abbrev S := Ty (withSort H "Proof") Empty

/-- The sort of the proofs. -/
abbrev proof : S := (Page.proofSort H "Proof").at _

/-- A sort of the page. -/
abbrev old (a : Ty H Empty) : S := a.weaken (extends_withSort no_proofs)

/-- The sort of a formula, and of a number. -/
abbrev formula : S := old (sortOf wff)
abbrev number : S := old (sortOf nat)

/-- The vocabulary of the page and its proofs. -/
abbrev Vocabulary :=
  CollectionSplices.extend ((pageOf signature).vocabulary no_proofs (shownOf signature) (spelling signature))

/-- The arguments of an operation of the checker, over the names of `B`. -/
abbrev Parts (B : Frame (objects signature Empty)) (shown : List (List S × S)) (Γ : List S) :=
  Args (ParameterTerms Vocabulary (checkerFrame signature no_proofs B)) shown Γ

/-- The terms of the checker. -/
abbrev E (B : Frame (objects signature Empty)) (Γ : List S) (s : S) :=
  Term (ParameterTerms Vocabulary (checkerFrame signature no_proofs B)) Γ s

/-- The number of an inference on the page: conversion, the six definitions and the axioms, in the order of the file. -/
abbrev place (i : Nat) (inside : i < signature.rules.length := by decide +kernel) : Position signature := ⟨i, inside⟩

/-- The inference at a position. -/
def site (i : Position signature) : Site signature :=
  (siteAt signature i).toOption.get (by revert i; decide +kernel)

variable {B : Frame (objects signature Empty)} {Γ : List S}

/-- The proof that ends with the inference at a position. Only conversion has a sort parameter, and it is used here for
formulas. -/
def step (i : Position signature) (proved : ((pageOf signature).conclusion (site i)).head.index.isLeft = true)
    (shown : List (List S × S))
    (contents : (((pageOf signature).useAt no_proofs (shownOf signature) (spelling signature) (site i)
      proved).subst fun _ => formula).arity Constructor.fields = shown) (parts : Parts B shown Γ) : E B Γ proof :=
  (pageOf signature).proofBy no_proofs (shownOf signature) (spelling signature) (site i) proved (fun _ => formula)
    contents parts

/-- From a proof of `p`, one of `q`, if `p == q`. -/
def convert (q : E B Γ formula) (h : E B Γ proof) : E B Γ proof :=
  step (place 0) (by kernel_rfl) [([], formula), ([], proof)] (by kernel_rfl)
    (show Parts B [([], formula), ([], proof)] Γ from .cons q (.cons h .nil))

/-- From a proof of `p[x]` for a new number `x`, one of `A. x p[x]`. -/
def generalize (h : E B (number :: Γ) proof) : E B Γ proof :=
  step (place 12) (by kernel_rfl) [([number], proof)] (by kernel_rfl)
    (show Parts B [([number], proof)] Γ from .cons h .nil)

/-- `suc a != 0`. -/
def successorNotZero (a : E B Γ number) : E B Γ proof :=
  step (place 22) (by kernel_rfl) [([], number)] (by kernel_rfl) (show Parts B [([], number)] Γ from .cons a .nil)

/-- The vocabulary of the page is a part of that of the checker. -/
abbrev included := (((pageOf signature).included no_proofs (shownOf signature) (spelling signature)).morphism
  Empty).withFamily B.arity

/-- The one variable of a formula about a number becomes the last variable of the context. -/
def lastVariable : VarMap (included (B := B)).sortMap [sortOf nat] (number :: Γ)
  | _, .zero => .zero

/-- A formula of the page about one number, in the vocabulary of the checker. The number is the last variable of the
context. -/
def about (p : Peano.E B [sortOf nat] wff) : E B (number :: Γ) formula := mapTerm included lastVariable p

/-- `p == q`, as a judgment of the checker. -/
def equation (p q : E B Γ formula) : HypotheticalJudgments.JudgmentAt (SortInstantiation.arities Vocabulary
    (JudgmentsWithProofs.weakened (extends_withSort no_proofs) (claims H)) Empty) (checkerFrame signature no_proofs B)
      Γ :=
  ⟨⟨Judgments.Claim.holds .equation, fun _ => formula⟩, .cons (bs := []) p (.cons (bs := []) q .nil)⟩

/-! ## A proof that uses a definition -/

/-- `A. x ~ suc x = 0`. -/
def neverZeroFormula : Preterm := al 0 (no (eq (suc (v 0)) zero))

/-- The same as a statement of the table. -/
def neverZeroStatement : Statement peano.termSignature [.bound nat] :=
  (literalStatement peano.termSignature [.bound nat] [] neverZeroFormula).get (by kernel_rfl)

/-- `peano1` for a new number `x`, converted to `~ suc x = 0`. -/
def neverZero : E B Γ proof :=
  generalize (convert (about (No (Eq (Suc new) Zero))) (successorNotZero (.var .zero)))

/-- **The program finds that `neverZero` proves `A. x ~ suc x = 0`** and leaves one equation, below the new number `x`:
`suc x != 0 == ~ suc x = 0`. The other number of the context is the bound variable that MM0 declares for the theorem. -/
theorem neverZero_left : equationsOf (d := signature) (V := Empty) no_proofs (neverZeroStatement.sequent Λ) neverZero =
    some [⟨[number, number], [], equation (about (Ne (Suc new) Zero)) (about (No (Eq (Suc new) Zero)))⟩] := by
  decide +kernel

/-- **After unfolding the definitions nothing is left.** -/
theorem neverZero_approved : approvesByUnfolding (d := signature) (V := Empty) no_proofs 3
    (neverZeroStatement.sequent Λ) neverZero = true := by kernel_rfl

/-- **So MM0 proves `A. x ~ suc x = 0` from the axioms of `peano.mm0`.** -/
theorem neverZero_provable : Provable peano [.bound nat] [] neverZeroFormula :=
  (provable_iff_approvedByUnfolding (V := Empty) (hyps := []) (t := neverZeroStatement)
    ((Context.check_iff _ _).mp (by decide +kernel)) (by simp [GroundRegular])
    (literalStatement_states peano_uses (Option.some_get _).symm) fun _ h => nomatch h).mpr
      ⟨neverZero, neverZero_approved⟩

/-! ## A proof with an equation that does not hold -/

/-- `A. x suc x = 0`, as a statement of the table. -/
def everyZeroStatement : Statement peano.termSignature [.bound nat] :=
  (literalStatement peano.termSignature [.bound nat] [] (al 0 (eq (suc (v 0)) zero))).get (by kernel_rfl)

/-- `peano1` for a new number `x`, converted to `suc x = 0`. -/
def everyZero : E B Γ proof := generalize (convert (about (Eq (Suc new) Zero)) (successorNotZero (.var .zero)))

/-- **The program finds that `everyZero` would prove `A. x suc x = 0`**, and leaves the equation
`suc x != 0 == suc x = 0`. -/
theorem everyZero_left : equationsOf (d := signature) (V := Empty) no_proofs (everyZeroStatement.sequent Λ) everyZero =
    some [⟨[number, number], [], equation (about (Ne (Suc new) Zero)) (about (Eq (Suc new) Zero))⟩] := by
  decide +kernel

/-- **The program refuses the proof**, because the two sides have different unfoldings. -/
theorem everyZero_refused : approvesByUnfolding (d := signature) (V := Empty) no_proofs 3
    (everyZeroStatement.sequent Λ) everyZero = false := by kernel_rfl

/-- The two sides have different unfoldings. -/
theorem everyZero_unfolds [DecidableEq B.Names] :
    sameUnfolding (B := checkerFrame signature no_proofs B) (definitionsOf signature no_proofs Empty) 3
      (equation (Γ := [number]) (about (Ne (Suc new) Zero)) (about (Eq (Suc new) Zero))) = false := by
  kernel_rfl

/-- **The equation is not derivable** by the checker, for every reading of the side conditions. This is decided by
unfolding, too. -/
theorem everyZero_fails [DecidableEq B.Names]
    (C : GuardedPremises.Interpretation (checkerFrame signature no_proofs B)) :
    ¬ Accepts signature no_proofs C ⟨[number], [], tested (equation (about (Ne (Suc new) Zero))
      (about (Eq (Suc new) Zero)))⟩ := fun derived =>
  Bool.false_ne_true (everyZero_unfolds.symm.trans ((accepts_equation_iff no_proofs equations_unfold C
    (test := ⟨[number], [], equation (about (Ne (Suc new) Zero)) (about (Eq (Suc new) Zero))⟩)
      (fun _ h => nomatch h)).mp derived))

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano.WrittenProofs
