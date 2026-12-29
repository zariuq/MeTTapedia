module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.AcceptedRules
public import Mettapedia.GSLT.Dedukti.BracketInstantiation

/-!
# Using an accepted rule at the actual arguments of a bracketed pattern

For a successful match the arguments in brackets need only be
convertible to the prescribed terms. Their written syntax and their
normal forms can differ. This is stronger than instantiating the
equation obtained by replacing every bracket with its prescribed term.
The conversion and typing claims have different hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.BracketAnswers

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti
open BracketConditions BracketInstantiation
open LFTyping (Ctx)

variable {V : Type} [DecidableEq V]
  {C : GuardedPremises.Interpretation (names (V := V))}
  {Θ used : Theory} {fixed : String → Prop} {w : WrittenRule} {R : RuleForm}
  {Γ : Ctx} {σ : Nat → LF.Term} {xs : List LF.Term} {s t T : LF.Term}

theorem matched (accepted : AcceptedRule C Θ fixed w R)
    (L : RuleTypingLaws Θ used fixed) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
    (done : Finished used R σ xs s t) (entries : L.Entries Γ) (left : L.Ty Γ s T) :
    ∃ B, L.Ty Γ s B ∧ L.Ty Γ t B := by
  obtain ⟨r,hit,checks,rfl,rfl⟩ := done
  obtain ⟨τ,keeps⟩ := RuleValues.keeps_of_answer L bodies types accepted.kept
  have full : R.Keeps L Γ σ := RuleForm.keeps_congr accepted.closed
    (fun _ h => absurd h (Nat.not_lt_zero _)) (keeps Γ)
  exact common L full hit checks T entries left

theorem compared (accepted : AcceptedRule C Θ fixed w R)
    (contained : Θ.Extends used) (bodies : used.ClosedBodies)
    (types : used.ClosedTypes) (products : used.InjectiveProducts)
    (applications : used.InjectiveApplications fixed)
    (done : Finished used R σ xs s t) (left : HasTypeUpTo used Γ s T) :
    HasTypeUpTo used Γ t T := by
  obtain ⟨B,h,k⟩ := matched (Γ := []) (T := T) accepted
    (upToLaws contained bodies types products applications Γ)
    (fun c v hv => bodies c v (contained.body c v hv))
    (fun c A hA => types c A (contained.constType c A hA)) done .nil left
  have same : HasTypeUpTo used Γ s B := h
  exact .conv k (same.unique bodies products left)

theorem typed (accepted : AcceptedRule C Θ fixed w R)
    (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
    (later : LaterTheory Θ used) (applications : used.InjectiveApplications fixed)
    (done : Finished used R σ xs s t) {c : String} (head : headConst s = some c)
    (formed : WellFormedCtx LFProfile.standardLF used Γ)
    (left : LambdaPiModulo used Γ s T) : LambdaPiModulo used Γ t T := by
  obtain ⟨B,⟨B₁,h,he⟩,⟨B₂,k,ke⟩⟩ := matched (Γ := []) (T := T) accepted
    (later.laws formed applications) bodies types done .nil ⟨T,left,.refl _⟩
  have same : Conv Θ B₂ B₁ := .trans _ _ _ ke (.symm _ _ he)
  obtain ⟨_,sorted⟩ := left.formed_of_headConst later.bodies later.types
    later.signature formed head
  exact .conv k (.trans _ _ _ (same.mono later.contained) (later.unique h left)) sorted

theorem resumed (accepted : AcceptedRule C Θ fixed w R)
    (later : LaterTheory Θ used) (applications : used.InjectiveApplications fixed)
    (given : used.rule R.toRule) {Q : RuleForm} {τ : Nat → LF.Term} {ys : List LF.Term}
    (earlier : Supplied used R σ xs Q τ) (done : Finished used Q τ ys s t)
    {c : String} (head : headConst s = some c)
    (formed : WellFormedCtx LFProfile.standardLF used Γ)
    (left : LambdaPiModulo used Γ s T) :
    w.Completes R ∧ Conv used s t ∧ LambdaPiModulo used Γ t T := by
  have total := earlier.resume.mpr done
  refine ⟨accepted.completes,?_,typed accepted
    (fun c v hv => later.bodies c v (later.contained.body c v hv))
    (fun c A hA => later.types c A (later.contained.constType c A hA))
    later applications total head formed left⟩
  obtain ⟨r,hit,checks,rfl,rfl⟩ := total
  exact BracketInstantiation.fires later.bodies given hit checks

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.BracketAnswers
