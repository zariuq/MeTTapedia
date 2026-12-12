module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls
public import Mettapedia.GSLT.Control.EvaluationStrategyNeedControls

/-!
# Controls: when an evaluation declaration is needed, on the addressed step

The need examples of `Control.Controls.Need`, on scoped values: every step is a contraction at an
address of the scoped encoding, and a `λ` body is entered through its port, opened at a fresh name.
The unrestricted step is FullLambda's addressed step of `Beta` (`fullA`), and each declaration
contracts at an address its frames allow, at a ready root (`cbvA`, `cbnA`, `lazyA`, `strictA`).

The scoped encoding embeds each step exactly into its addressed step (`scopedEmbedding`,
`loweredEmbedding`): `Beta` and the selections of `If` read no names. So each need, and each
agreement, holds on the addressed step with the same statement (`cbv_needed`, `cbn_results_dropOmega`,
`cbn_needed_for_termination`, `cbv_agrees_on_values`, `cbv_creates_normal_form`,
`cbn_results_unmatched`, `lazyIf_needed`, `lazyIf_results_agree`, `strictIf_needed`,
`if_values_agree`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedNeedControls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Logic.Relation.StrategyNeed (Needed results Terminates needed_results_embed
  needed_terminates_embed results_embed terminates_embed)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Mettapedia.GSLT.Control (FrameSet Equivariant swapName declared_equivariant arguments_equivariant)
open Mettapedia.GSLT.Control.DeclaredFramesControls (beta)
open Mettapedia.GSLT.Control.Controls.Need
open Mettapedia.GSLT.Corpus (fullLambda)
open Mettapedia.GSLT.Compilation.EvaluationScopedValues (scope scope_injective)
open Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls (beta_equivariant)

/-! ## The addressed steps -/

/-- **The unrestricted step on scoped values**: FullLambda's addressed step of `Beta`. -/
abbrev fullA : Tree → Tree → Prop := Addressed (FrameSet.declared fullLambda) beta

/-- Call by value on scoped values. -/
abbrev cbvA : Tree → Tree → Prop :=
  Addressed (FrameSet.ofDeclaration cbv) (fun r r' => cbv.Ready r ∧ beta r r')

/-- Call by name on scoped values. -/
abbrev cbnA : Tree → Tree → Prop :=
  Addressed (FrameSet.ofDeclaration cbn) (fun r r' => cbn.Ready r ∧ beta r r')

/-- The selections of `If` read no names. -/
theorem ifRoot_equivariant : Equivariant ifRoot := by
  rintro a b r r' (⟨x, y, rfl, same⟩ | ⟨x, y, rfl, same⟩ | ⟨rfl, rfl⟩)
  · subst same
    exact .inl ⟨renameFVars (swapName a b) r', renameFVars (swapName a b) y, by simp [renameFVars], rfl⟩
  · subst same
    exact .inr (.inl ⟨renameFVars (swapName a b) x, renameFVars (swapName a b) r', by simp [renameFVars],
      rfl⟩)
  · exact .inr (.inr ⟨by simp [renameFVars], by simp [renameFVars]⟩)

/-- The unrestricted step of `if` on scoped values: a selection or `Loop` at any argument address. -/
abbrev fullIfA : Tree → Tree → Prop := Addressed FrameSet.arguments ifRoot

/-- Lazy `if` on scoped values. -/
abbrev lazyA : Tree → Tree → Prop :=
  Addressed (FrameSet.ofDeclaration lazyIf) (fun r r' => lazyIf.Ready r ∧ ifRoot r r')

/-- Strict `if` on scoped values. -/
abbrev strictA : Tree → Tree → Prop :=
  Addressed (FrameSet.ofDeclaration strictIf) (fun r r' => strictIf.Ready r ∧ ifRoot r r')

/-- The scoped encoding of FullLambda's step. -/
def fullE := scopedEmbedding (declared_equivariant fullLambda) beta_equivariant
def cbvE := loweredEmbedding cbv beta_equivariant
def cbnE := loweredEmbedding cbn beta_equivariant
def fullIfE := scopedEmbedding arguments_equivariant ifRoot_equivariant
def lazyE := loweredEmbedding lazyIf ifRoot_equivariant
def strictE := loweredEmbedding strictIf ifRoot_equivariant

/-! ## Call by value and call by name -/

/-- **Call by value is needed on the addressed step.** -/
theorem cbv_needed : Needed results cbvA fullA :=
  needed_results_embed cbvE fullE rfl Mettapedia.GSLT.Control.Controls.Need.cbv_needed

/-- Call by name reaches what the addressed step reaches from `(λ. I) Ω`. -/
theorem cbn_results_dropOmega : results cbnA (scope dropOmega) = results fullA (scope dropOmega) :=
  (results_embed cbnE dropOmega).trans
    ((congrArg (scope '' ·) Mettapedia.GSLT.Control.Controls.Need.cbn_results_dropOmega).trans (results_embed fullE dropOmega).symm)

/-- **Call by name is needed for termination on the addressed step.** -/
theorem cbn_needed_for_termination : Needed Terminates cbnA fullA :=
  needed_terminates_embed cbnE fullE rfl Mettapedia.GSLT.Control.Controls.Need.cbn_needed_for_termination

/-- **Negative example: on `I I` call by value is not needed on the addressed step.** -/
theorem cbv_agrees_on_values :
    results cbvA (scope selfApplied) = results fullA (scope selfApplied) ∧
      Terminates cbvA (scope selfApplied) ∧ Terminates fullA (scope selfApplied) :=
  ⟨(results_embed cbvE selfApplied).trans
      ((congrArg (scope '' ·) Mettapedia.GSLT.Control.Controls.Need.cbv_agrees_on_values.1).trans (results_embed fullE selfApplied).symm),
    (terminates_embed cbvE selfApplied).mpr Mettapedia.GSLT.Control.Controls.Need.cbv_agrees_on_values.2.1,
    (terminates_embed fullE selfApplied).mpr Mettapedia.GSLT.Control.Controls.Need.cbv_agrees_on_values.2.2⟩

/-- **A strategy can create a normal form on the addressed step.** -/
theorem cbv_creates_normal_form :
    results cbvA (scope unmatched) = {scope unmatched} ∧ results fullA (scope unmatched) = {scope zero} ∧
      scope unmatched ∉ results fullA (scope unmatched) := by
  obtain ⟨stopped, reached, missed⟩ := Mettapedia.GSLT.Control.Controls.Need.cbv_creates_normal_form
  refine ⟨?_, ?_, ?_⟩
  · exact (results_embed cbvE unmatched).trans (by rw [stopped, Set.image_singleton]; rfl)
  · exact (results_embed fullE unmatched).trans (by rw [reached, Set.image_singleton]; rfl)
  · rw [show results fullA (scope unmatched) = scope '' results full unmatched from results_embed fullE unmatched]
    rintro ⟨v, member, same⟩
    obtain rfl := scope_injective same
    exact missed member

/-- On `(λ. 0) (0 0)` call by name observes what the addressed step observes. -/
theorem cbn_results_unmatched : results cbnA (scope unmatched) = results fullA (scope unmatched) :=
  (results_embed cbnE unmatched).trans
    ((congrArg (scope '' ·) Mettapedia.GSLT.Control.Controls.Need.cbn_results_unmatched).trans (results_embed fullE unmatched).symm)

/-! ## Laziness of `if` -/

/-- **Lazy `if` is needed for termination on the addressed step.** -/
theorem lazyIf_needed : Needed Terminates lazyA fullIfA :=
  needed_terminates_embed lazyE fullIfE rfl Mettapedia.GSLT.Control.Controls.Need.lazyIf_needed

/-- The lazy declaration and the addressed step reach the same normal forms. -/
theorem lazyIf_results_agree : results lazyA (scope ifLoop) = results fullIfA (scope ifLoop) :=
  (results_embed lazyE ifLoop).trans
    ((congrArg (scope '' ·) Mettapedia.GSLT.Control.Controls.Need.lazyIf_results_agree).trans (results_embed fullIfE ifLoop).symm)

/-- **Evaluating both branches strictly is needed on the addressed step.** -/
theorem strictIf_needed : Needed results strictA fullIfA :=
  needed_results_embed strictE fullIfE rfl Mettapedia.GSLT.Control.Controls.Need.strictIf_needed

/-- **Negative example: on `if True then 0 else False` neither declaration is needed on the
addressed step.** -/
theorem if_values_agree :
    results lazyA (scope ifDone) = results fullIfA (scope ifDone) ∧
      results strictA (scope ifDone) = results fullIfA (scope ifDone) ∧
      Terminates lazyA (scope ifDone) ∧ Terminates strictA (scope ifDone) ∧
      Terminates fullIfA (scope ifDone) := by
  obtain ⟨lazyAgree, strictAgree, lazyEnds, strictEnds, fullEnds⟩ := Mettapedia.GSLT.Control.Controls.Need.if_values_agree
  exact ⟨(results_embed lazyE ifDone).trans
      ((congrArg (scope '' ·) lazyAgree).trans (results_embed fullIfE ifDone).symm),
    (results_embed strictE ifDone).trans
      ((congrArg (scope '' ·) strictAgree).trans (results_embed fullIfE ifDone).symm),
    (terminates_embed lazyE ifDone).mpr lazyEnds, (terminates_embed strictE ifDone).mpr strictEnds,
    (terminates_embed fullIfE ifDone).mpr fullEnds⟩

/-! ## Axiom audit -/

#print axioms cbv_needed
#print axioms cbn_results_dropOmega
#print axioms cbn_needed_for_termination
#print axioms cbv_agrees_on_values
#print axioms cbv_creates_normal_form
#print axioms cbn_results_unmatched
#print axioms lazyIf_needed
#print axioms lazyIf_results_agree
#print axioms strictIf_needed
#print axioms if_values_agree

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedNeedControls
