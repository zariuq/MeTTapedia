module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.WholePageTests
import all Init.Data.Repr

/-!
# A program that checks proofs of Lean 4.38

A proof of a judgment names the inferences and gives their terms. The program `approves` goes through such a proof,
finds what each step proves, and compares this with the judgment. It answers yes or no for every proof, and it is
computed from `Lean438()`, for all of its inferences.

* `derivesOf_iff_approves`: a judgment of Lean 4.38 is derivable exactly when the program approves some proof of it.
* `derivesOf_library_iff_approves`: the same after some declarations. Here a library is a set of closed judgments. For
  Lean these are the lines `issued(c, S)`, one for each declaration that was admitted before. A proof uses finitely many
  of them.

The proofs below are written with the names of the page. Each is approved for one judgment, and refused for another one
that is wrong.

* `theorem : ∀ p : Prop, p → p := fun p h => h` may be declared, and `theorem : ∀ p : Prop, p := fun p h => h` may not.
* A proof by cases of the empty proposition may lead to a type of any universe. Its recursor does not compute from the
  type of its argument alone, as the one of an equation does.
* `2 + 2 = 4`, by the digits of the numbers, and not `5`.

The page says what Lean's kernel does. That it says the same for all declarations is tested, and not proved.
-/

@[expose] public section

set_option autoImplicit false
-- one proof after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Lean438

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (objects)
open FamilyFormation (DerivesOf DerivesWith reconstructed)
open GuardedPremises (Query Facts)
open JudgmentsWithProofs (ClosedJudgment Lines approves everywhere WrittenTerm WrittenSequent)
open scoped JudgmentsWithProofs.WrittenNotation

/-! ## What the program answers -/

section Program
variable {V : Type} [DecidableEq V] {B : Frame (objects signature V)} [DecidableEq B.Names]
  (C : GuardedPremises.Interpretation B)

/-- The sort of the terms, the types and the proofs of Lean. -/
abbrev expr : Ty H V := .con "Expr" [] expr_arity

/-- **A judgment of Lean 4.38 is derivable exactly when the program approves some proof of it.** The judgment is one of
the page, and no equation `l == r`. -/
theorem derivesOf_iff_approves (q : Query (ParametricSource.relations signature) B)
    (declared : q.conclusion.head.index.isLeft = true) :
    DerivesOf (reconstructed signature) B C q ↔ ∃ p, approves no_proofs q p = true :=
  JudgmentsWithProofs.derivesOf_iff_approves no_proofs fits untested expr C q declared

/-- **The same after a library**: the closed judgments `A` are given, for example the lines `issued(c, S)` of the
declarations before. A proof uses finitely many of them, as hypotheses. -/
theorem derivesOf_library_iff_approves (A : ClosedJudgment (ParametricSource.relations signature) B → Prop)
    {Γ : List (Ty H V)} {hs : Facts (ParametricSource.relations signature) B Γ} {j}
    (declared : j.head.index.isLeft = true) :
    DerivesWith (reconstructed signature) B C (Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (ParametricSource.relations signature) B), (∀ k ∈ used, A k) ∧
        ∃ p, approves no_proofs ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ p = true :=
  JudgmentsWithProofs.derivesOf_library_iff_approves no_proofs fits untested expr C A declared
end Program

/-! ## A theorem -/

variable (B : Frame (objects signature Empty)) [DecidableEq B.Names]

/-- `theorem : statement := fun p h => h` may be declared. -/
def identityFor (statement : WrittenTerm (Ty H Empty)) : WrittenSequent (Ty H Empty) where
  judgment := written% (admitted Open (Says !statement
    (Proved ("lean:lam" ("lean:sort" "lean:zero") [p] ("lean:lam" p [h] h)))))

/-- The statement is a proposition, and `fun p h => h` has this type. -/
def identityProof : WrittenTerm (Ty (withSort H "Proof") Empty) := written%
  (Theorem Open
    (Conv
      (SortEq (LevelTrans (IMax (Succ Zero) (IMaxZero Zero)) (IMaxZero (Succ Zero))))
      (Pi (SortEq Zero) [x p] (Pi (Var x) [y h] (Var x))))
    (Lam (SortEq Zero) [x p] (Lam (Var x) [y h] (Var y))))

/-- **`theorem : ∀ p : Prop, p → p := fun p h => h`** is approved. -/
theorem identity_approved : (identityFor (written%
    ("lean:pi" ("lean:sort" "lean:zero") [p] ("lean:pi" p [h] p)))).answer no_proofs B identityProof = some true := by
  kernel_rfl

/-- **`theorem : ∀ p : Prop, p := fun p h => h`** is refused. -/
theorem everything_refused : (identityFor (written%
    ("lean:pi" ("lean:sort" "lean:zero") [p] p))).answer no_proofs B identityProof = some false := by
  kernel_rfl

/-! ## The empty proposition -/

/-- What the recursor of `inductive False : Prop` can do is `e`. -/
def emptyInto (e : WrittenTerm (Ty H Empty)) : WrittenSequent (Ty H Empty) where
  judgment := written% (eliminates "lean:zero" (Former ("lean:sort" "lean:zero") [False] (Where (Complete Done))) !e)

/-- A proposition without constructors. -/
def emptyProof : WrittenTerm (Ty (withSort H "Proof") Empty) :=
  written% (EliminatesEmpty "lean:zero" ("lean:sort" "lean:zero"))

/-- **From a proof of `False` follows an element of every type.** -/
theorem empty_approved : (emptyInto (written% Large)).answer no_proofs B emptyProof = some true := by kernel_rfl

/-- This is no reason to compute as an equation does (`WithK`). -/
theorem empty_refused : (emptyInto (written% (WithK Large))).answer no_proofs B emptyProof = some false := by kernel_rfl

/-! ## A sum -/

/-- `f 2 2 = n`, where the numerals have the type `N` and `f` computes sums. -/
def twoAndTwo (n : WrittenTerm (Ty H Empty)) : WrittenSequent (Ty H Empty) where
  context := [("h", .con "Head" [] (by decide +kernel)), ("N", expr), ("Z", expr), ("S", expr), ("f", expr)]
  hypotheses := [("numbers", written% (numerals h N Z S)), ("adds", written% (computes h Add f))]
  judgment := written% (eq
    ("lean:app" ("lean:app" f ("lean:lit" (Number h (Even (Odd Zero))))) ("lean:lit" (Number h (Even (Odd Zero)))))
    ("lean:lit" (Number h !n)) N)

/-- By the last digits: `2 + 2` is twice `1 + 1`, and `1 + 1` is twice the number after `0 + 0`. -/
def sumProof : WrittenTerm (Ty (withSort H "Proof") Empty) := written%
  (Computes numbers adds (GivesSum (SumEvenEven (SumOddOdd (ZeroSum Zero) NextZero))))

/-- **`2 + 2 = 4`** is approved. -/
theorem four_approved : (twoAndTwo (written% (Even (Even (Odd Zero))))).answer no_proofs B sumProof = some true := by
  kernel_rfl

/-- **`2 + 2 = 5`** is refused. -/
theorem five_refused : (twoAndTwo (written% (Odd (Even (Odd Zero))))).answer no_proofs B sumProof = some false := by
  kernel_rfl

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Lean438
