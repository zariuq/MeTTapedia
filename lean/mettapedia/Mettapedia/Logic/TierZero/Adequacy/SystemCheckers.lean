module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedEquality
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Consistency
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Conservativity
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoControls
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesMeaning

/-!
# The checkers that are computed from the pages

A logic page says what holds in a system. `checkerOf` computes a checker from it, with a language for proofs that nobody
writes by hand. All that this asks of a page is that its inferences ask for declared judgments and equations, and Lean
computes that every page here passes this check (`primitive_fits`, `standard_fits`, `core_fits`, `page_fits`, `fits`). So
the theorem about `checkerOf` can be put together with the theorems that the pages agree with their systems. The result
has the same form for all of them: **the system proves a statement exactly when the checker computed from its page
accepts some proof of it.** The systems are meant here as the library defines them: for Megalodon the model of its
kernel, for MM0 provability up to the names of bound variables.

* HOL Light with its connectives, definitions and three axioms: `HOLLogicSource.proves_iff_checked`.
* Megalodon with the connectives of its preamble, and with its set theory:
  `MegalodonLogicSource.Logic.accepts_iff_checked` and `SetTheory.accepts_iff_checked`.
* Peano arithmetic in MM0: `MM0LogicSource.Peano.provable_iff_checked`.
* Simple type theory in Dedukti: `DeduktiLogicSource.SimpleTypes.typed_iff_checked`.
* Lean's typed equality, for every environment of closed terms: `LeanPages.Core.isDefEq_iff_checked`, in
  `LeanPages.Developments`.

For the theories of a page that have no such line, for example the ten inferences of `HOL` by themselves, the check
gives the general theorem: a judgment is derivable exactly when the computed checker accepts a proof of it
(`JudgmentsWithProofs.checked_iff`).

Whatever a system does not prove has no accepted proof. So where the library knows that a system is consistent, the
checker refuses every proof of falsity: `HOLLogicSource.falsity_not_checked`, `Logic.falsity_not_checked` for
Megalodon's connectives, `Peano.zero_not_one_checked` and `SimpleTypes.falsity_not_checked`.

On the pages of Megalodon, MM0 and Dedukti some inferences ask for an equation `l == r`. That it holds, up to definitions
and computation, is not written in a proof for the first checker, and whoever checks the proof has to find out. The
theorems about `CheckedInSteps` are about another checker, whose proofs show the equations too, so that only inferences
have to be matched. It accepts the same statements. The pages of HOL Light and Lean ask for no such equation, because
equality is a judgment there, and their proofs show it from the beginning.

The conditions are those of the agreement theorems. Closed constants, definitions, axioms and theorems that a user adds
need no new checker, they are hypotheses for this one. The files called `Developments` prove this for each system:
`HOLLogicSource.Developments` for every set of theorems, `MegalodonLogicSource.Developments` for every library that the
kernel admits, `DeduktiLogicSource.Developments` for every signature of closed terms, and `LeanPages.Developments`. An
axiom of MM0 holds for all formulas, and its page has no quantifier over formulas, so such an axiom is not a hypothesis.
A specification of MM0 is covered when it is written on a page, as Peano arithmetic is.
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
open ParametricSource (objects)
open JudgmentsWithProofs (checkerFrame CheckedByInferences checked_iff checkedByInferences_iff
  stepFrame CheckedInSteps checkedInSteps_iff exists_interpretation)

/-! ## HOL Light -/

namespace HOLLogicSource
open Mettapedia.Languages.OpenTheory

/-- **The theory `HOL` passes the check.** The premises of `DEDUCT_ANTISYM_RULE` have hypotheses, all others have none. -/
theorem primitive_fits : JudgmentsWithProofs.fits (signature primitive) = true := by kernel_rfl

/-- **HOL Light's page passes the check**, with the connectives and the three axioms. -/
theorem standard_fits : JudgmentsWithProofs.fits (signature standard) = true := by kernel_rfl

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : standard.H "Proof" = none := by decide

/-- **HOL Light proves a sequent exactly when the checker computed from its page accepts a proof of it.** -/
theorem proves_iff_checked [DecidableEq AtomicTy] (S : Constants standard) (C : GuardedPremises.Interpretation S.frame)
    (C' : GuardedPremises.Interpretation (checkerFrame (signature standard) no_proofs S.frame))
    {Γ : List (Srt standard)} (names : Naming Γ) (hs : List (T S.frame Γ bool)) (p : T S.frame Γ bool)
    (plain : ∀ q ∈ p :: hs, Plain S q) :
    Proves Standard (hs.map (names.term S)).toFinset (names.term S p) ↔
      CheckedByInferences (signature standard) no_proofs C' ⟨Γ, hs.map «theorem», «theorem» p⟩ :=
  (agreement S C names hs p plain).symm.trans (checkedByInferences_iff standard_fits no_proofs bool C C' _).symm

/-- **The checker accepts no proof of `F`**, over any constants and in any context. -/
theorem falsity_not_checked [DecidableEq AtomicTy] {B : Frame (Constructor.signature (Terms standard) AtomicTy)}
    (C' : GuardedPremises.Interpretation (checkerFrame (signature standard) no_proofs B)) (Γ : List (Srt standard)) :
    ¬ CheckedByInferences (signature standard) no_proofs C' ⟨Γ, [], «theorem» Page.F⟩ := fun accepted => by
  obtain ⟨C⟩ := exists_interpretation B
  exact falsity_not_derived C Γ ((checkedByInferences_iff standard_fits no_proofs bool C C' _).mp accepted)

end HOLLogicSource

/-! ## Megalodon -/

namespace MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel

/-- **Megalodon's core passes the check.** -/
theorem core_fits : JudgmentsWithProofs.fits signature = true := by kernel_rfl

/-- **`Logic()` passes the check**, with the connectives of the preamble. -/
theorem Logic.fits : JudgmentsWithProofs.fits Logic.signature = true := by kernel_rfl

/-- **`SetTheory()` passes the check**, with the set theory of the preamble. -/
theorem SetTheory.fits : JudgmentsWithProofs.fits SetTheory.signature = true := by kernel_rfl

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : H "Proof" = none := by decide +kernel

variable {d : Nat}

/-- **The model of Megalodon's kernel accepts a sequent over the connectives of the preamble exactly when the checker
computed from the page accepts a proof of it.** -/
theorem Logic.accepts_iff_checked (C : GuardedPremises.Interpretation (Logic.frame d))
    (C' : GuardedPremises.Interpretation (checkerFrame Logic.signature no_proofs (Logic.frame d)))
    {Γ : List (Simple d)} (hs : List (Logic.T (Γ.map sort) prop)) (p : Logic.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts connectives ⟨d, Γ.map reify, hs.map Logic.code⟩ (Logic.code p) ↔
      JudgmentsWithProofs.Checked Logic.signature no_proofs C' ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ :=
  (Logic.agreement C hs p plain).symm.trans (checked_iff Logic.fits no_proofs prop C C' _).symm

/-- **The same with the set theory of the preamble.** -/
theorem SetTheory.accepts_iff_checked (C : GuardedPremises.Interpretation (SetTheory.frame d))
    (C' : GuardedPremises.Interpretation (checkerFrame SetTheory.signature no_proofs (SetTheory.frame d)))
    {Γ : List (Simple d)} (hs : List (SetTheory.T (Γ.map sort) prop)) (p : SetTheory.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts egal ⟨d, Γ.map reify, hs.map SetTheory.code⟩ (SetTheory.code p) ↔
      JudgmentsWithProofs.Checked SetTheory.signature no_proofs C' ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ :=
  (SetTheory.agreement C hs p plain).symm.trans (checked_iff SetTheory.fits no_proofs prop C C' _).symm

/-- **The same for the checker whose proofs show their conversions.** -/
theorem Logic.accepts_iff_checkedInSteps (C : GuardedPremises.Interpretation (Logic.frame d))
    (C' : GuardedPremises.Interpretation (stepFrame Logic.signature no_proofs (Logic.frame d)))
    {Γ : List (Simple d)} (hs : List (Logic.T (Γ.map sort) prop)) (p : Logic.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts connectives ⟨d, Γ.map reify, hs.map Logic.code⟩ (Logic.code p) ↔
      CheckedInSteps Logic.signature no_proofs C' ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ :=
  (Logic.agreement C hs p plain).symm.trans
    (checkedInSteps_iff Logic.fits no_proofs prop (fun n : Empty => n.elim) C C' _).symm

/-- **With the connectives the checker accepts no proof of `False`.** -/
theorem Logic.falsity_not_checked
    (C' : GuardedPremises.Interpretation (checkerFrame Logic.signature no_proofs (Logic.frame d))) :
    ¬ JudgmentsWithProofs.Checked Logic.signature no_proofs C' ⟨[], [], «theorem» falsity⟩ := fun accepted => by
  obtain ⟨C⟩ := exists_interpretation (Logic.frame d)
  exact Logic.falsity_not_derived C ((checked_iff Logic.fits no_proofs prop C C' _).mp accepted)

/-- And with the set theory. -/
theorem SetTheory.accepts_iff_checkedInSteps (C : GuardedPremises.Interpretation (SetTheory.frame d))
    (C' : GuardedPremises.Interpretation (stepFrame SetTheory.signature no_proofs (SetTheory.frame d)))
    {Γ : List (Simple d)} (hs : List (SetTheory.T (Γ.map sort) prop)) (p : SetTheory.T (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) :
    Accepts egal ⟨d, Γ.map reify, hs.map SetTheory.code⟩ (SetTheory.code p) ↔
      CheckedInSteps SetTheory.signature no_proofs C' ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ :=
  (SetTheory.agreement C hs p plain).symm.trans
    (checkedInSteps_iff SetTheory.fits no_proofs prop (fun n : Empty => n.elim) C C' _).symm

end MegalodonLogicSource

/-! ## MM0 -/

namespace MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)

/-- **MM0's core passes the check with any operations over any sorts**, so with the terms of every specification. -/
theorem page_fits {H : Sorts} (cs : List (Scheme H Constructor)) : JudgmentsWithProofs.fits (page cs) = true := by
  kernel_rfl

/-- A regular variable without dependencies is a name without arguments. -/
theorem unknowns_flat {ctx : Context} (ground : GroundRegular ctx) (i) : (unknowns ctx i).1 = [] := by
  obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp (List.getElem_mem i.isLt)
  obtain rfl := ground _ (List.mem_of_getElem? known) s deps rfl
  have none : scopeOf ctx (regularPositions ctx)[i.val] = [] := (scopeOf_regular known).trans (by simp [boundDeps])
  exact congrArg (List.map (sortAt ctx)) none

namespace Peano

/-- **`PeanoArithmetic` passes the check**: six definitions, and 27 inferences with the one of the core. -/
theorem fits : JudgmentsWithProofs.fits signature = true := by kernel_rfl

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : H "Proof" = none := by decide +kernel

/-- **MM0 proves a theorem from the axioms of `peano.mm0`, up to the names of bound variables, exactly when the checker
computed from the page accepts a proof of it.** The regular variables of the theorem have no dependencies, and its
hypotheses mention no bound variable outside a binder. -/
theorem provable_iff_checked {V : Type} [DecidableEq V] {ctx : Context} {hyps : List Preterm}
    (C : GuardedPremises.Interpretation (contextNames (V := V) Λ ctx))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (contextNames (V := V) Λ ctx)))
    (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) :
    Provable peano ctx hyps e ↔ JudgmentsWithProofs.Checked signature no_proofs C' (t.sequent Λ) :=
  (peano_agreement wellFormed ground said closed).symm.trans
    (checked_iff fits no_proofs (Ty.con "Wff" [] wff_arity) C C' _).symm

/-- **The same for the checker whose proofs show their conversions**, with the definitions that they unfold. -/
theorem provable_iff_checkedInSteps {V : Type} [DecidableEq V] {ctx : Context} {hyps : List Preterm}
    (C : GuardedPremises.Interpretation (contextNames (V := V) Λ ctx))
    (C' : GuardedPremises.Interpretation (stepFrame signature no_proofs (contextNames (V := V) Λ ctx)))
    (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) :
    Provable peano ctx hyps e ↔ CheckedInSteps signature no_proofs C' (t.sequent Λ) :=
  (peano_agreement wellFormed ground said closed).symm.trans (checkedInSteps_iff fits no_proofs
    (Ty.con "Wff" [] wff_arity) (fun i => congrArg (List.map _) (unknowns_flat ground i)) C C' _).symm

/-- `0 = suc 0`, as a statement about the terms of `peano.mm0`. -/
def zeroIsOne : Statement peano.termSignature [] :=
  (literalStatement peano.termSignature [] [] (eq zero (suc zero))).get (by kernel_rfl)

/-- **The checker accepts no proof of `0 = suc 0`.** -/
theorem zero_not_one_checked {V : Type} [DecidableEq V]
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (contextNames (V := V) Λ []))) :
    ¬ JudgmentsWithProofs.Checked signature no_proofs C' (zeroIsOne.sequent Λ) := fun accepted => by
  obtain ⟨C⟩ := exists_interpretation (contextNames (V := V) Λ [])
  exact zero_not_one ((provable_iff_checked (ctx := []) (hyps := []) (t := zeroIsOne) (e := eq zero (suc zero)) C C'
    ((Context.check_iff _ _).mp (by decide +kernel)) (by simp [GroundRegular])
    (literalStatement_states peano_uses (Option.some_get _).symm) (fun _ h => nomatch h)).mpr accepted)

end Peano
end MM0LogicSource

/-! ## Dedukti -/

/-- **Dedukti's page passes the check.** -/
theorem DeduktiLogicSource.core_fits : JudgmentsWithProofs.fits DeduktiLogicSource.signature = true := by kernel_rfl

namespace DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Dedukti (LambdaPiModulo)

/-- **`SimpleTypeTheory` passes the check**: nine constants and four rewrite rules more. -/
theorem fits : JudgmentsWithProofs.fits signature = true := by kernel_rfl

/-- No sort of the page is called `Proof`. -/
theorem no_proofs : H "Proof" = none := by decide +kernel

/-- **A term has a type in simple type theory, modulo its four rewrite rules, exactly when the checker computed from the
page accepts a proof of `t ∈ A`.** -/
theorem typed_iff_checked {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String))
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String))) {Δ : Ctx}
    (context : InScope Δ) {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo simpleTypes Δ t A ↔
      JudgmentsWithProofs.Checked signature no_proofs C'
        ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ :=
  (agreement C context term type).symm.trans (checked_iff fits no_proofs expr C C' _).symm

/-- **The same for the checker whose proofs show their conversions**: each use of `β` or of a rewrite rule. -/
theorem typed_iff_checkedInSteps {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String))
    (C' : GuardedPremises.Interpretation (stepFrame signature no_proofs (names (V := V) String))) {Δ : Ctx}
    (context : InScope Δ) {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    LambdaPiModulo simpleTypes Δ t A ↔
      CheckedInSteps signature no_proofs C'
        ⟨scopeOf Δ, hypotheses some Δ, typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩ :=
  (agreement C context term type).symm.trans (checkedInSteps_iff fits no_proofs expr (fun _ => rfl) C C' _).symm

/-- **The checker accepts no proof that an expression has the type `Prf (∀p. p)`.** -/
theorem falsity_not_checked {V : Type} [DecidableEq V]
    (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) Empty)))
    (t : T (names (V := V) Empty) [] expr) :
    ¬ JudgmentsWithProofs.Checked signature no_proofs C'
      ⟨[], [], typed t (App prf (App (App all o) (Lam (App el o) (.var .zero))))⟩ := fun accepted => by
  obtain ⟨C⟩ := exists_interpretation (names (V := V) Empty)
  exact falsity_not_derived (C := C) t ((checked_iff fits no_proofs expr C C' _).mp accepted)

end DeduktiLogicSource.SimpleTypes

end Mettapedia.Logic.TierZero.Adequacy
