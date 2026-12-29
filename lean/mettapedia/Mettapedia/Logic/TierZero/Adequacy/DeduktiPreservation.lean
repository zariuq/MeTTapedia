module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiOrthogonality
public import Mettapedia.GSLT.Dedukti.PatternInference

/-!
# A finite sufficient condition for subject reduction after document admission

The inference for a rule is checked with the final signature. If a
later entry changes which symbols can compute, it affects the review
of the initial entries too. Ordinary document admission still checks
each declaration against its own prefix.

This result applies to the algebraic patterns and comparisons recognized
by the two finite tests. An unsuccessful review leaves subject reduction
open. In particular it need not reject a valid file with overlapping rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (LambdaPiModulo Reduces WellFormedCtx)
open Mettapedia.OSLF.Binding hiding instantiate Ctx

namespace Review

def preservation (fixed : String → Bool) (height : Nat) (es : List Entry) : Bool :=
  check fixed es && (rules es).all (Dedukti.PatternInference.check (signatureOf es) fixed height)

theorem higher {fixed : String → Bool} {es : List Entry} {n m : Nat} (le : n ≤ m)
    (passed : preservation fixed n es = true) : preservation fixed m es = true := by
  simp only [preservation,Bool.and_eq_true,List.all_eq_true] at passed ⊢
  exact ⟨passed.1,fun r h => Dedukti.PatternInference.check_mono le (passed.2 r h)⟩

end Review

variable {V : Type} [DecidableEq V]
    {C : GuardedPremises.Interpretation (names (V := V))}
    {fixed : String → Bool} {ws : List WrittenEntry} {es : List Entry} {n : Nat}
    (doc : Document C (fun c => fixed c = true) ws es)
    (passed : Review.preservation fixed n es = true)

include doc passed

/-- Derive the typing obligation for every rewrite from the finite
review, including scope-sensitive conversion on its right side. -/
theorem Document.inferred : Review.check fixed es = true ∧ Review.Typed es := by
  simp only [Review.preservation,Bool.and_eq_true,List.all_eq_true] at passed
  have certified := doc.computes passed.1
  obtain ⟨_,_,accepted⟩ := doc.realizes.1
  have safe : Dedukti.PatternInference.Rigid (signatureOf es) fixed :=
    ⟨certified.confluent _ (List.suffix_refl _),certified.headed,certified.undefined⟩
  exact ⟨passed.1,fun r mem =>
    Dedukti.PatternInference.check_sound safe accepted.rests.bodies (passed.2 r mem)⟩

theorem Document.rules_preserve :
    (signatureOf es).RulesPreserveTypes LFProfile.standardLF := by
  obtain ⟨verified,typed⟩ := doc.inferred passed
  exact doc.typed_steps verified typed

theorem Document.strengthening :
    (signatureOf es).Strengthens LFProfile.standardLF := by
  obtain ⟨verified,typed⟩ := doc.inferred passed
  exact doc.strengthens verified typed

/-- The consequence is typing after arbitrary finite reduction, with a
formed context and the ordinary typing judgment on both sides. -/
theorem Document.subject_reduction {Δ : Ctx} {t u A : LF.Term}
    (formed : WellFormedCtx LFProfile.standardLF (signatureOf es) Δ)
    (typed : LambdaPiModulo (signatureOf es) Δ t A)
    (red : Reduces (signatureOf es) t u) : LambdaPiModulo (signatureOf es) Δ u A :=
  doc.computed (doc.computes (doc.inferred passed).1) (doc.strengthening passed) formed typed red

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Programs
