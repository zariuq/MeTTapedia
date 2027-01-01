module

public import Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource.Admission
public import Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs

/-!
# Checked proofs and interrupted firings for the Relay definitions

Each profile selects a theory of Dependent.module. Its inferences
determine a proof language, a reader and an operational interpretation.
The compiler in this theorem is the mathematical direct compilation
with an explicit stack of local hypotheses. The spelling of the native
instructions and the native type checker are separate questions.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (reconstructed DerivesOf)
open GuardedPremises (Query Facts)
open JudgmentsWithProofs
open JudgmentContinuations (Run Job Reached Residual)

inductive Profile where
  | core | explicitPaths

namespace Profile

def context : Profile → ParametricDecode.Context
  | .core => Core.page
  | .explicitPaths => ExplicitPaths.page

def source : Profile → Except String ParametricDecode.Context
  | .core => Core.language
  | .explicitPaths => ExplicitPaths.language

variable (l : Profile)

theorem read : l.source = .ok l.context := by
  cases l
  · exact Core.language_eq
  · exact ExplicitPaths.language_eq

abbrev sorts := ParametricDecode.heads l.context.families
abbrev rules : ParametricDecode.Declarations l.sorts := l.context.signature

theorem admitted : Admitted l.rules := by
  cases l
  · exact Core.admitted
  · exact ExplicitPaths.admitted

theorem fresh : l.sorts "Proof" = none := by
  cases l
  · exact Core.fresh
  · exact ExplicitPaths.fresh

theorem term_sort : l.sorts "Term" = some 0 := by
  cases l
  · exact Core.term_sort
  · exact ExplicitPaths.term_sort

variable {V : Type} [DecidableEq V] {A : Frame (ParametricSource.objects l.rules V)}
    [DecidableEq A.Names] (I : GuardedPremises.Interpretation A)
    (J : GuardedPremises.Interpretation (checkerFrame l.rules l.fresh A))
    {Γ : List (Ty l.sorts V)} (hs : Facts (ParametricSource.relations l.rules) A Γ)
    (j : DeclaredAt l.rules A Γ) (p : ProofIn l.fresh ⟨Γ, hs, stated j⟩)

abbrev machine := ExplicitContexts.program (checkerOf l.rules l.fresh)
  (checkerFrame l.rules l.fresh A) J

abbrev layout := JudgmentContinuations.Answers.layout (l.machine J)

abbrev request : Job (JudgmentContinuations.Answers.signature (l.machine J)) Unit :=
  .goal (.reply (ExplicitContexts.call (proves l.rules l.fresh hs p j)) ()) (.answer ())

/-- The Boolean proof checker and the direct firings agree on *this*
proof of *this* statement under the supplied local assumptions. -/
theorem proof_iff :
    (∃ sites, Run (l.layout J) (l.request J hs j p) sites (.answer ())) ↔
      approves l.fresh ⟨Γ, hs, stated j⟩ p = true :=
  (ExplicitContexts.direct_proof_iff l.fresh l.admitted.untested J hs j p () ()).trans
    (and_iff_left rfl)

/-- Every derivable judgment has a successful proof run and every such
run witnesses a derivable judgment, in either profile. -/
theorem derives_iff :
    DerivesOf (reconstructed l.rules) A I ⟨Γ, hs, stated j⟩ ↔
      ∃ p sites, Run (l.layout J) (l.request J hs j p) sites (.answer ()) := by
  refine (JudgmentsWithProofs.derivesOf_iff_approves l.fresh l.admitted.fits l.admitted.untested
    (.con "Term" [] l.term_sort) I ⟨Γ, hs, stated j⟩ rfl).trans ?_
  exact exists_congr fun p => (l.proof_iff J hs j p).symm

/-- The fields recovered from the proof alone agree with the requested
judgment, weakened under the variables for the supplied assumptions.
There is no residual equation to decide outside the definition. -/
theorem recovered_iff :
    (∃ sites, Run (l.layout J) (l.request J hs j p) sites (.answer ())) ↔
      (pageOf l.rules).statementOf l.fresh (shownOf l.rules) (spelling l.rules) mem_shownOf
        (suppositions l.rules l.fresh hs) p =
          some ((((pageOf l.rules).declaredThere l.fresh (shownOf l.rules) (spelling l.rules) j).weaken
            (Page.proofVariables l.sorts "Proof" V
              (hs.map ((pageOf l.rules).restated l.fresh (shownOf l.rules) (spelling l.rules))).length)),
            []) :=
  ExplicitContexts.recovery_iff l.fresh l.admitted.untested J hs j p

/-- When all alternatives have stopped, absence of an answer is a
negative decision about the supplied proof. -/
theorem rejected_iff (n : ℕ)
    (closed : ∀ g k, ¬ Residual (l.layout J) n (l.request J hs j p) g k) :
    ¬ Reached (l.layout J) n (l.request J hs j p) () ↔
      approves l.fresh ⟨Γ, hs, stated j⟩ p = false := by
  rw [ExplicitContexts.decision_at l.fresh l.admitted.untested J hs j p n closed]
  simp

/-- If the term is valid but no answer was delivered within n firings,
one of the remaining jobs can still discharge it. -/
theorem outstanding (n : ℕ) (valid : approves l.fresh ⟨Γ, hs, stated j⟩ p = true)
    (miss : ¬ Reached (l.layout J) n (l.request J hs j p) ()) :
    ∃ g k m, Residual (l.layout J) n (l.request J hs j p) g k ∧
             Reached (l.layout J) m (.goal g k) () := by
  obtain ⟨sites, path⟩ := (l.proof_iff J hs j p).mpr valid
  have reached : Reached (l.layout J) (n + sites.length) (l.request J hs j p) () :=
    ⟨sites, path, by omega⟩
  obtain ⟨g,k,first,later⟩ := ((JudgmentContinuations.resumed _ _ _ _ _).mp reached).resolve_left miss
  exact ⟨g,k,_,first,later⟩

end Profile
end Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource
