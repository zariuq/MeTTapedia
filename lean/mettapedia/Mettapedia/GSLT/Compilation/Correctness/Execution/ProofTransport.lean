module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationReceipts

/-!
# Carrying a chosen proof and finding a new proof at the receiver
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

/-- When a provider vocabulary grows or readdresses (`Offer`), exact line-by-line proof
carrying (`Offer.moveEvidence`) succeeds AND agrees with `Projection.fresh`, preserving
the exact order of lines rather than requiring a fresh search. -/
theorem offer_carries_exact_lines {s : Submission} (offer : Offer s)
    (address : Nat → Nat) (stable : s.program.routes offer.services address)
    (t : Test) (x y : s.program.State) (w : s.program.Evidence t)
    (valid : s.program.verify x y t w) :
    offer.program.verify x y t (offer.evidenceAt address t w) = true ∧
    ∃ v, offer.submission.program.verify
      ((offer.projection address stable).point x)
      ((offer.projection address stable).point y) t v :=
  ⟨offer.moveEvidence address stable x y t w valid,
   (offer.projection address stable).fresh (offer.preserves address stable) t x y w valid⟩

/-- **Fresh target proof does not imply source provenance (equation case):**
Whenever a `Projection` fails equation reflection at `(x, y)` (a target equation identifies
two source-distinct states), a fresh checked target conversion proof exists while NO source
conversion proof exists. -/
theorem fresh_equiv_without_source {A B : Submission} (f : Projection A B)
    {x y : A.program.State}
    (htgt : B.program.sourceGraph.Equiv (f.point x) (f.point y))
    (hsrc : ¬ A.program.sourceGraph.Equiv x y) :
    (∃ v, B.program.verify (f.point x) (f.point y) .equivalent v) ∧
    (¬ ∃ w, A.program.verify x y .equivalent w) := by
  exact ⟨(B.program.verifies .equivalent _ _).mpr htgt,
    fun h => hsrc ((A.program.verifies .equivalent _ _).mp h)⟩

/-- **Fresh target proof does not imply source provenance (action case):**
Whenever `f.outgoing x` fails at a target step `f.point x ~> y` (for example, a newly added
target rewrite rule), a fresh checked target `Program.Action` exists while no source step
lifts it up to target conversion. -/
theorem fresh_action_without_source {A B : Submission} (f : Projection A B)
    {x : A.program.State} {y : B.program.State}
    (htgt : B.program.sourceGraph.Step (f.point x) y)
    (hunlifted : ∀ z, A.program.sourceGraph.Step x z →
      ¬ B.program.sourceGraph.Equiv (f.point z) y) :
    (∃ w : B.program.Action, w.start = f.point x ∧ w.finish = y ∧ B.program.fires w) ∧
    ¬ f.outgoing x := by
  obtain ⟨w, hw⟩ := (B.program.fires_iff (f.point x) y).mpr htgt
  obtain ⟨hstart, hfinish⟩ : w.start = f.point x ∧ w.finish = y := by
    simpa [PathPremises.step, Program.edge] using hw.1
  refine ⟨⟨w, hstart, hfinish, hw.2⟩, ?_⟩
  intro hout
  have hok : decide (w.start = f.point x ∧ w.finish = y) && B.program.fires w = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hstart, hfinish⟩, hw.2⟩
  obtain ⟨z, ⟨vs, hvs⟩, hconv⟩ := hout y w hok
  have hvs' : decide (vs.start = x ∧ vs.finish = z) && A.program.fires vs = true := hvs
  obtain ⟨hends, hfires⟩ := Bool.and_eq_true_iff.mp hvs'
  obtain ⟨hs, hf⟩ := of_decide_eq_true hends
  have hsrc : A.program.sourceGraph.Step x z :=
    (A.program.fires_iff x z).mp ⟨vs, by simp [PathPremises.step, Program.edge, hs, hf], hfires⟩
  exact hunlifted z hsrc ((B.program.converts_iff _ _).mp hconv)

end Mettapedia.GSLT.FamilyInterpretation
