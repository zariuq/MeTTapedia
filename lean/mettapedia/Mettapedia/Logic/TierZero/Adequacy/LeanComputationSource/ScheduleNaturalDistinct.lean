module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalDiscrimination
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleProducts

/-!
# Literal questions after publishing the large natural recursor

A later independent declaration may add equations. The two
case-analysis functions still have the same computation laws.
With sort and domain inversion, no new literal equality follows.
This also rules out the exceptional selector case in the mixed
arithmetic proof.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open SelectedSpine (Host)
open TypeGeneration (Proposition)
open NatLitArith (litE natE)
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open NatWeakHead (natTheory)
open TypeGeneration (ShapeLaws)
open ReadbackTerms (Entered)

variable {xs : List Command} {U i j : Nat} {Γ : List LocalDecl} {P : Name → Prop}
    {R yes no op c A : Expr} {a b d : Bool}
    (good : ordered [] xs = true) (used : Entry.standard .natural ∈ published xs)
include good used

theorem large_extension : Revision.Grows natTheory (finalTheory true xs) :=
  growth Revision.Theory.init (Subject.standard .large).issued ((reference true).mpr good).1 (posted true used)

variable (laws : ShapeLaws (finalTheory true xs) U .safe P)
include laws

theorem literal_result (ctx : Entered .introduced U P (finalTheory true xs) .safe Γ)
    (comparison : Revision.Derives (finalTheory true xs) U .safe Γ (litE i) (litE j) A) :
    i = j :=
  NaturalCases.any_type (large_extension good used) (generation true good) laws ctx comparison

theorem literal_question {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}
    (M : Places N) (assigned : Labels D f xs) (i j : Nat) (F : Host N) :
    Question M D f true xs U (litE i) (litE j) natE F ↔ i = j := by
  rw [question M D assigned true good (.of_shape_laws good laws)]
  refine ⟨literal_result good used laws .initial,?_⟩
  rintro rfl
  exact (installed true good used).basis.numeral i

theorem bit_operations (ctx : Entered .introduced U P (finalTheory true xs) .safe Γ)
    (table : ConditionalRounds.Table (finalTheory true xs) U .safe Γ R yes no op c a b d) :
    CommonCalls.Operations (finalTheory true xs) U .safe Γ R op c :=
  table.support.resolve_right (NaturalCases.distinct (large_extension good used) laws ctx)

theorem selector_data (ctx : Entered .introduced U P (finalTheory true xs) .safe Γ)
    (table : ConditionalRounds.Table (finalTheory true xs) U .safe Γ R yes no op c a b d) :
    ¬ Proposition (finalTheory true xs) U .safe Γ R := by
  intro small
  have generated := generation true good
  have proofs := (equivalence_only true good).proof_records
  exact NaturalCases.distinct (large_extension good used) laws ctx
    (laws.selector generated ctx proofs small (table.ff.symm.trans table.ff) table.first table.second)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
