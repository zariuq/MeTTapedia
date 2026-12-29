module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TestsInPortions
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.WholePage

/-!
# The checker computed from all of Lean 4.38

The general theorems about definitions ask for two tests of every inference of `Lean438()`: that a checker can be
computed from it (`fits`), and that it asks for no equation by itself (`untested`). The kernel makes both tests here,
for ten inferences at a time.

So a judgment of Lean 4.38, as the page says it, is derivable exactly when the checker computed from the page accepts a
proof of it (`derives_iff_checked`). Declarations, recursors, levels and literals are inferences of the page like the
rest, so the statement covers them all.

What the page says is compared with Lean's own kernel by tests, and is not proved to be Lean's. For the core `Lean()`
there is such a proof (`LeanPages.Agreement`).
-/

@[expose] public section

set_option autoImplicit false
-- one test after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Lean438

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (objects)
open Mettapedia.GSLT.Compilation.Correctness.FamilyFormation (DerivesOf reconstructed)
open JudgmentsWithProofs (fitting fits_eq everyReading everyReading_iff_portions everyReading_mono testedFrom checkerFrame
  CheckedByInferences checkedByInferences_iff)

/-- Both tests of an inference. -/
def plain (r : FamilyFormation.Reading signature) : Bool :=
  fitting r && r.body.1.all fun
    | .claim q => q.judgment.head.index.isLeft
    | _ => true

private theorem part0 : testedFrom signature plain 0 10 = true := by kernel_reflexivity
private theorem part1 : testedFrom signature plain 10 10 = true := by kernel_reflexivity
private theorem part2 : testedFrom signature plain 20 10 = true := by kernel_reflexivity
private theorem part3 : testedFrom signature plain 30 10 = true := by kernel_reflexivity
private theorem part4 : testedFrom signature plain 40 10 = true := by kernel_reflexivity
private theorem part5 : testedFrom signature plain 50 10 = true := by kernel_reflexivity
private theorem part6 : testedFrom signature plain 60 10 = true := by kernel_reflexivity
private theorem part7 : testedFrom signature plain 70 10 = true := by kernel_reflexivity
private theorem part8 : testedFrom signature plain 80 10 = true := by kernel_reflexivity
private theorem part9 : testedFrom signature plain 90 10 = true := by kernel_reflexivity
private theorem part10 : testedFrom signature plain 100 10 = true := by kernel_reflexivity
private theorem part11 : testedFrom signature plain 110 10 = true := by kernel_reflexivity
private theorem part12 : testedFrom signature plain 120 10 = true := by kernel_reflexivity
private theorem part13 : testedFrom signature plain 130 10 = true := by kernel_reflexivity
private theorem part14 : testedFrom signature plain 140 10 = true := by kernel_reflexivity
private theorem part15 : testedFrom signature plain 150 10 = true := by kernel_reflexivity
private theorem part16 : testedFrom signature plain 160 10 = true := by kernel_reflexivity
private theorem part17 : testedFrom signature plain 170 10 = true := by kernel_reflexivity
private theorem part18 : testedFrom signature plain 180 10 = true := by kernel_reflexivity
private theorem part19 : testedFrom signature plain 190 10 = true := by kernel_reflexivity
private theorem part20 : testedFrom signature plain 200 10 = true := by kernel_reflexivity
private theorem part21 : testedFrom signature plain 210 10 = true := by kernel_reflexivity
private theorem part22 : testedFrom signature plain 220 10 = true := by kernel_reflexivity
private theorem part23 : testedFrom signature plain 230 10 = true := by kernel_reflexivity
private theorem part24 : testedFrom signature plain 240 10 = true := by kernel_reflexivity
private theorem part25 : testedFrom signature plain 250 10 = true := by kernel_reflexivity

private theorem part26 : testedFrom signature plain 260 10 = true := by kernel_reflexivity
private theorem part27 : testedFrom signature plain 270 10 = true := by kernel_reflexivity
private theorem part28 : testedFrom signature plain 280 10 = true := by kernel_reflexivity

private theorem part29 : testedFrom signature plain 290 10 = true := by kernel_reflexivity

private theorem part30 : testedFrom signature plain 300 10 = true := by kernel_reflexivity

private theorem parts : ∀ k < 31, testedFrom signature plain (k * 10) 10 = true
  | 0, _ => part0
  | 1, _ => part1
  | 2, _ => part2
  | 3, _ => part3
  | 4, _ => part4
  | 5, _ => part5
  | 6, _ => part6
  | 7, _ => part7
  | 8, _ => part8
  | 9, _ => part9
  | 10, _ => part10
  | 11, _ => part11
  | 12, _ => part12
  | 13, _ => part13
  | 14, _ => part14
  | 15, _ => part15
  | 16, _ => part16
  | 17, _ => part17
  | 18, _ => part18
  | 19, _ => part19
  | 20, _ => part20
  | 21, _ => part21
  | 22, _ => part22
  | 23, _ => part23
  | 24, _ => part24
  | 25, _ => part25
  | 26, _ => part26
  | 27, _ => part27
  | 28, _ => part28
  | 29, _ => part29
  | 30, _ => part30
  | k + 31, impossible => absurd impossible (by omega)

private theorem enough : signature.rules.length ≤ 31 * 10 :=
  number_of_inferences.trans_le (by decide)

/-- **Every inference of the page passes both.** -/
theorem plain_everywhere : everyReading signature plain = true :=
  (everyReading_iff_portions (d := signature) (test := plain) 10 31 enough).mpr parts

/-- **A checker can be computed from `Lean438()`.** -/
theorem fits : JudgmentsWithProofs.fits signature = true :=
  (fits_eq signature).trans
    (everyReading_mono (weaker := fitting) plain_everywhere fun _ both => ((Bool.and_eq_true _ _).mp both).1)

/-- **No inference of `Lean438()` asks for an equation.** -/
theorem untested : JudgmentsWithProofs.untested signature = true :=
  everyReading_mono plain_everywhere fun _ both => List.all_eq_true.mpr fun p member => by
    have here := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp both).2 p member
    cases p <;> exact here

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : H "Proof" = none := by decide +kernel

/-- Terms, types and proofs are of one sort. -/
theorem expr_arity : H "Expr" = some 0 := by decide +kernel

variable {V : Type} [DecidableEq V] {B : Frame (objects signature V)}

/-- **A judgment of `Lean438()` is derivable exactly when the checker computed from the page accepts a proof of it.** -/
theorem derives_iff_checked (C : GuardedPremises.Interpretation B)
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs B))
    (q : GuardedPremises.Query (ParametricSource.relations signature) B) :
    DerivesOf (reconstructed signature) B C q ↔ CheckedByInferences signature no_proofs C' q :=
  (checkedByInferences_iff fits no_proofs (.con "Expr" [] expr_arity) C C' q).symm

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Lean438
