module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EquationsByUnfolding
public import Mettapedia.Logic.TierZero.Adequacy.SystemCheckers
public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Developments

/-!
# The programs that check proofs of the systems

`SystemCheckers` says that a system proves a statement exactly when the checker computed from its page accepts some
proof of it. Here a program takes the place of the checker: a function of the statement and the proof, computed from the
page as well.

**Where nothing is left, the system proves a statement exactly when the program returns `true` for some proof of it.**

* HOL Light and Lean: `HOLLogicSource.proves_iff_approved` and `LeanPages.Core.isDefEq_iff_approved`. Equality is a
  judgment on these pages, so their inferences ask for no equation `l == r` (`standard_untested`, `Core.untested`).
* Megalodon, MM0 and Dedukti: `Logic.accepts_iff_approved`, `SetTheory.accepts_iff_approved`,
  `Peano.provable_iff_approved` and `SimpleTypes.typed_iff_approved`. Some inferences of these pages ask for an
  equation. The proofs meant here show their equations too, as the proofs of `CheckedInSteps` do.

**For proofs that leave out their equations, the program returns a list of them**, and the system proves the statement
exactly when for some proof all of them are derivable: `Logic.accepts_iff_equations`, `SetTheory.accepts_iff_equations`,
`Peano.provable_iff_equations` and `SimpleTypes.typed_iff_equations`. An equation `l == r` holds up to the definitions
and the computation of its page. Whether this can be decided depends on the page.

* On the page of MM0 the equations define operations by terms, and the program decides what is left by unfolding the
  definitions (`Peano.equations_unfold`, `Peano.provable_iff_approvedByUnfolding`).
* On the page of Megalodon an equation can also evaluate a function at an argument, and the page does not pass the check
  that MM0's page passes (`Logic.equationsUnfold_eq_false`). Here the program compares the normal forms of the two
  sides, as Megalodon's kernel does. This is proved in `MegalodonLogicSource.CheckerByNormalForms`.
* On the page of Dedukti the equations are between terms that need not have a type, and a normal form need not exist.
  For this page the program does not decide what is left.
* The equations of combinatory logic can be written on a page, so they cannot be decided for all pages. This is a known
  fact and is not proved here.
-/

@[expose] public section

set_option autoImplicit false
-- one of the theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Parametric (Ty Constructor Sorts Scheme)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open JudgmentsWithProofs (untested assumesNoEquation equationsUnfold approves approvesInSteps approvesByUnfolding
  equationsOf checkerFrame stepFrame checked_iff_equations checkedByInferences_iff_approves checkedInSteps_iff_approves
  checked_iff_approvesByUnfolding exists_interpretation ClosedJudgment everywhere)

/-! ## HOL Light -/

namespace HOLLogicSource
open Mettapedia.Languages.OpenTheory

/-- No inference of HOL Light's page asks for an equation `l == r`. -/
theorem standard_untested : untested (signature standard) = true := by kernel_rfl

/-- HOL Light's constants are compared by name, origin and sort. -/
instance [DecidableEq AtomicTy] (S : Constants standard) : DecidableEq S.frame.Names :=
  have : DecidableEq Const := fun c c' => decidable_of_iff _ (Const.same_eq_true_iff c c')
  inferInstanceAs (DecidableEq {x // x ∈ S.members})

/-- **HOL Light proves a sequent exactly when the program approves some proof of it.** -/
theorem proves_iff_approved [DecidableEq AtomicTy] (S : Constants standard) {Γ : List (Srt standard)} (names : Naming Γ)
    (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool) (plain : ∀ q ∈ p :: hs, Plain S q) :
    Proves Standard (hs.map (names.term S)).toFinset (names.term S p) ↔
      ∃ proof, approves (d := signature standard) no_proofs ⟨Γ, hs.map «theorem», «theorem» p⟩ proof = true := by
  obtain ⟨C⟩ := exists_interpretation S.frame
  obtain ⟨C'⟩ := exists_interpretation (checkerFrame (signature standard) no_proofs S.frame)
  exact (proves_iff_checked S C C' names hs p plain).trans
    (checkedByInferences_iff_approves no_proofs standard_untested C' _ rfl)

end HOLLogicSource

/-! ## Megalodon -/

namespace MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel

variable {d : Nat}

/-- **The model of Megalodon's kernel accepts a sequent over the connectives of the preamble exactly when the program
approves some proof of it.** -/
theorem Logic.accepts_iff_approved {Γ : List (Simple d)} (hs : List (Logic.T (Γ.map sort) prop))
    (p : Logic.T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts connectives ⟨d, Γ.map reify, hs.map Logic.code⟩ (Logic.code p) ↔
      ∃ proof, approvesInSteps (d := Logic.signature) no_proofs ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ proof =
        true := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (Logic.frame d)
  obtain ⟨C'⟩ := JudgmentsWithProofs.exists_interpretation (stepFrame Logic.signature no_proofs (Logic.frame d))
  exact (Logic.accepts_iff_checkedInSteps C C' hs p plain).trans (checkedInSteps_iff_approves no_proofs C' _)

/-- **The same for proofs that leave out their equations**: the kernel accepts a sequent exactly when all equations that
are left for some proof of it are derivable. -/
theorem Logic.accepts_iff_equations
    (C' : GuardedPremises.Interpretation (checkerFrame Logic.signature no_proofs (Logic.frame d)))
    {Γ : List (Simple d)} (hs : List (Logic.T (Γ.map sort) prop)) (p : Logic.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts connectives ⟨d, Γ.map reify, hs.map Logic.code⟩ (Logic.code p) ↔
      ∃ proof ts, equationsOf (d := Logic.signature) no_proofs ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ proof =
        some ts ∧ ∀ test ∈ ts, JudgmentsWithProofs.Accepts Logic.signature no_proofs C' test.query := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (Logic.frame d)
  exact (Logic.accepts_iff_checked C C' hs p plain).trans (checked_iff_equations no_proofs C' _ rfl)

/-- This page does not pass the check for equations that unfold definitions, however often they are unfolded. Its first
equation evaluates a function at an argument, for functions of all sorts. -/
theorem Logic.equationsUnfold_eq_false {V : Type} [DecidableEq V] (n : Nat) :
    equationsUnfold Logic.signature no_proofs V n = false := by kernel_rfl

/-- **With the set theory of the preamble**, for proofs that show their equations. -/
theorem SetTheory.accepts_iff_approved {Γ : List (Simple d)} (hs : List (SetTheory.T (Γ.map sort) prop))
    (p : SetTheory.T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts egal ⟨d, Γ.map reify, hs.map SetTheory.code⟩ (SetTheory.code p) ↔
      ∃ proof, approvesInSteps (d := SetTheory.signature) no_proofs ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ proof =
        true := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (SetTheory.frame d)
  obtain ⟨C'⟩ := JudgmentsWithProofs.exists_interpretation (stepFrame SetTheory.signature no_proofs (SetTheory.frame d))
  exact (SetTheory.accepts_iff_checkedInSteps C C' hs p plain).trans (checkedInSteps_iff_approves no_proofs C' _)

/-- And for proofs that leave them out. -/
theorem SetTheory.accepts_iff_equations
    (C' : GuardedPremises.Interpretation (checkerFrame SetTheory.signature no_proofs (SetTheory.frame d)))
    {Γ : List (Simple d)} (hs : List (SetTheory.T (Γ.map sort) prop)) (p : SetTheory.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts egal ⟨d, Γ.map reify, hs.map SetTheory.code⟩ (SetTheory.code p) ↔
      ∃ proof ts, equationsOf (d := SetTheory.signature) no_proofs ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ proof =
        some ts ∧ ∀ test ∈ ts, JudgmentsWithProofs.Accepts SetTheory.signature no_proofs C' test.query := by
  obtain ⟨C⟩ := JudgmentsWithProofs.exists_interpretation (SetTheory.frame d)
  exact (SetTheory.accepts_iff_checked C C' hs p plain).trans (checked_iff_equations no_proofs C' _ rfl)

end MegalodonLogicSource

/-! ## MM0 -/

namespace MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)

/-- The names of a sequent are the regular variables of its context, by position. -/
instance {V : Type} (ctx : Context) : DecidableEq (contextNames (V := V) Λ ctx).Names :=
  inferInstanceAs (DecidableEq (Fin _))

/-- **The six equations of the page unfold definitions.** After three steps both sides of each of them are the same:
`==` is defined by `<->`, this by `/\`, and this by `->` and `~`. -/
theorem equations_unfold {V : Type} [DecidableEq V] : equationsUnfold signature no_proofs V 3 = true := by kernel_rfl

/-- No premise of the page has an equation as a hypothesis. -/
theorem assumes_no_equation : assumesNoEquation signature = true := by kernel_rfl

section
variable {V : Type} [DecidableEq V] {ctx : Context} {hyps : List Preterm}
  (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
  {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
  (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅)
include wellFormed ground said closed

/-- **MM0 proves a theorem from the axioms of `peano.mm0`, up to the names of bound variables, exactly when the program
approves some proof of it.** -/
theorem provable_iff_approved : Provable peano ctx hyps e ↔
    ∃ proof, approvesInSteps (d := signature) (V := V) no_proofs (t.sequent Λ) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (contextNames (V := V) Λ ctx)
  obtain ⟨C'⟩ := exists_interpretation (stepFrame signature no_proofs (contextNames (V := V) Λ ctx))
  let _ : DecidableEq (contextNames Λ ctx : Frame (ParametricSource.objects signature V)).Names :=
    inferInstanceAs (DecidableEq (Fin _))
  exact (provable_iff_checkedInSteps C C' wellFormed ground said closed).trans
    (checkedInSteps_iff_approves no_proofs C' _)

/-- **The same for proofs that leave out their equations.** On this page an equation holds up to the six definitions. -/
theorem provable_iff_equations
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (contextNames (V := V) Λ ctx))) :
    Provable peano ctx hyps e ↔
      ∃ proof ts, equationsOf (d := signature) (V := V) no_proofs (t.sequent Λ) proof = some ts ∧
        ∀ test ∈ ts, JudgmentsWithProofs.Accepts signature no_proofs C' test.query := by
  obtain ⟨C⟩ := exists_interpretation (contextNames (V := V) Λ ctx)
  let _ : DecidableEq (contextNames Λ ctx : Frame (ParametricSource.objects signature V)).Names :=
    inferInstanceAs (DecidableEq (Fin _))
  exact (provable_iff_checked C C' wellFormed ground said closed).trans (checked_iff_equations no_proofs C' _ rfl)

/-- **On this page the program decides the equations**: MM0 proves a theorem exactly when the program approves some
proof that leaves out its equations. It unfolds the definitions three times on both sides of every equation that is
left. -/
theorem provable_iff_approvedByUnfolding : Provable peano ctx hyps e ↔
    ∃ proof, approvesByUnfolding (d := signature) (V := V) no_proofs 3 (t.sequent Λ) proof = true := by
  obtain ⟨C⟩ := exists_interpretation (contextNames (V := V) Λ ctx)
  obtain ⟨C'⟩ := exists_interpretation (checkerFrame signature no_proofs (contextNames (V := V) Λ ctx))
  let _ : DecidableEq (contextNames Λ ctx : Frame (ParametricSource.objects signature V)).Names :=
    inferInstanceAs (DecidableEq (Fin _))
  refine (provable_iff_checked C C' wellFormed ground said closed).trans
    (checked_iff_approvesByUnfolding no_proofs equations_unfold assumes_no_equation C' _ rfl fun h mem => ?_)
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl
end

end MM0LogicSource.Peano

/-! ## Dedukti -/

namespace DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Dedukti (LambdaPiModulo)

section
variable {V : Type} [DecidableEq V] {Δ : Ctx} (context : InScope Δ) {t A : LF.Term} (term : LF.WellScoped Δ.length t)
  (type : LF.WellScoped Δ.length A)
include context term type

/-- **A term has a type in simple type theory, modulo its four rewrite rules, exactly when the program approves some
proof of `t ∈ A`.** -/
theorem typed_iff_approved : LambdaPiModulo simpleTypes Δ t A ↔
    ∃ proof, approvesInSteps (d := signature) (V := V) (B := names String) no_proofs
      ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ proof =
        true := by
  obtain ⟨C⟩ := exists_interpretation (names (V := V) String)
  obtain ⟨C'⟩ := exists_interpretation (stepFrame signature no_proofs (names (V := V) String))
  exact (typed_iff_checkedInSteps C C' context term type).trans (checkedInSteps_iff_approves no_proofs C' _)

/-- **The same for proofs that leave out their equations.** -/
theorem typed_iff_equations
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String))) :
    LambdaPiModulo simpleTypes Δ t A ↔
      ∃ proof ts, equationsOf (d := signature) (V := V) (B := names String) no_proofs
        ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ proof =
          some ts ∧ ∀ test ∈ ts, JudgmentsWithProofs.Accepts signature no_proofs C' test.query := by
  obtain ⟨C⟩ := exists_interpretation (names (V := V) String)
  exact (typed_iff_checked C C' context term type).trans (checked_iff_equations no_proofs C' _ rfl)
end

end DeduktiLogicSource.SimpleTypes

/-! ## Lean -/

namespace LeanPages

/-- No inference of `Extended()` asks for an equation `l == r`. -/
theorem Extended.untested : untested Extended.signature = true := by kernel_rfl

/-- Nor does one of `LeanWithStructures()`. -/
theorem LeanWithStructures.untested : untested LeanWithStructures.signature = true := by kernel_rfl

namespace Core
open Lean4Lean (VExpr VEnv CtxClosed)
open LeanCore (EnvClosed)

/-- Nor does one of `Lean()`. -/
theorem untested : JudgmentsWithProofs.untested signature = true := by kernel_rfl

/-- **Lean, for every environment of closed terms**: the typed equality `e ≡ f : A` holds in a context exactly when the
program approves some proof of it from finitely many facts of the environment. -/
theorem isDefEq_iff_approved {V : Type} [DecidableEq V] {env : VEnv} {U : Nat} (closed : EnvClosed env) {Δ : List VExpr}
    (context : CtxClosed Δ) {e f A : VExpr} (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length)
    (type : A.ClosedN Δ.length) :
    env.IsDefEq U Δ e f A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line env U a) ∧
        ∃ proof, approves (d := signature) no_proofs ⟨scopeOf Δ, hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
          equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ proof = true := by
  obtain ⟨C⟩ := exists_interpretation (names (V := V))
  obtain ⟨C'⟩ := exists_interpretation (checkerFrame signature no_proofs (names (V := V)))
  exact (isDefEq_iff_checked C C' closed context left right type).trans (exists_congr fun used =>
    and_congr_right fun _ => checkedByInferences_iff_approves no_proofs untested C' _ rfl)

end Core
end LeanPages

end Mettapedia.Logic.TierZero.Adequacy
