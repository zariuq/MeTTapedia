module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.RootCommits
public import Mettapedia.GSLT.Compilation.Hosting.FlatRoot

/-!
# At the policy `top` the hosting of evaluation contexts is the flat-root one

A declaration without strict positions has the licence `top`. If it also has no value constructor, its step is the
language's own one-step reduction, the source of flat root rewriting.

* `sourceStep_lazy`, `sourceStep_top`: the source step is the root contraction, and without values the reduction
  of the flat-root source system.
* `hostingTop`, `hostingTop_strict`: the hosting, from the flat-root source system.
* `top_flatRoot`: the settled step and the step of the flat-root program simulate each other step for step, on the
  states that host the same term.
* `fired_top_iff`: a firing writes at the empty path of a present occurrence.
* `fired_top_roots`, `roots_fired_top`, `fired_top_ne_roots`: a firing and a root commit of the same rules have
  the same knowledge and the same atoms; they differ in the occurrence that holds the contractum.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (contextualStep_iff_step)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageClasses (stepModulo_iff_step)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Root SourceStep)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (compile sourceSystem)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax
open RuleSyntax.Representation.Hosting (WeakCorrespondence)
open RuleSyntax.Presentation.Schematic (Tm SState)
open RuleSyntax.Machines (rootRules stepSystem)
open RuleSyntax.Metagraph.RulePositions (Policy probe top)
open RuleSyntax.Metagraph.RuleDomains

variable {O : Type}

/-! ## The source -/

/-- Without strict positions the declaration's step has no congruence rule. -/
theorem lowered_lazy {d : Declaration TermView.ofPattern} {root : Pattern → Pattern → Prop}
    (lazy : ∀ c, d.strict c = []) {a b : TermView.ofPattern.Term} (step : d.Lowered root a b) : root a b := by
  cases step with
  | rule _ rooted => exact rooted
  | congruence strictAt _ _ _ =>
      rw [lazy] at strictAt
      simp at strictAt

/-- **A declaration without strict positions steps by root contraction only.** -/
theorem sourceStep_lazy (env : RelationEnv) (lang : LanguageDef.Source) (spec : Spec)
    (lazy : ∀ c, spec.declaration.strict c = []) (a b : Pattern) :
    SourceStep env lang spec a b ↔ Root env lang spec a b := by
  constructor
  · exact fun step => lowered_lazy lazy step
  · intro rooted
    refine .rule (fun c args _ q inStrict => ?_) rooted
    rw [lazy] at inStrict
    cases inStrict

/-- Without value constructors the root contraction is the language's reduction. -/
theorem root_noValues (env : RelationEnv) (lang : LanguageDef.Source) (spec : Spec)
    (noValues : spec.declaration.values = []) (a b : Pattern) :
    Root env lang spec a b ↔ Mettapedia.OSLF.MeTTaIL.ReferenceStep.OnePass.StepModulo env lang a b := by
  have never : spec.declaration.isValue a = false := by
    unfold Declaration.isValue
    rw [noValues]
    split <;> simp
  exact ⟨fun rooted => rooted.2, fun step => ⟨never, step⟩⟩

/-- **Without strict positions and without values the source step is the language's own one-step reduction**, the
step of the source system of flat root rewriting. -/
theorem sourceStep_top (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    (lazy : ∀ c, spec.declaration.strict c = []) (noValues : spec.declaration.values = []) (a b : Pattern) :
    SourceStep env lang spec a b ↔ (sourceSystem env lang).Step a b := by
  rw [sourceStep_lazy env lang spec lazy, root_noValues env lang spec noValues,
    stepModulo_iff_step ok.equationFree, ← contextualStep_iff_step env lang ok.profile]
  rfl

/-! ## The hosting -/

/-- **The hosting at the policy `top`, from the source system of flat root rewriting.** -/
def hostingTop [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang)
    (lazy : ∀ c, spec.declaration.strict c = []) (noValues : spec.declaration.values = []) (o₀ : O) :
    WeakCorrespondence (sourceSystem env lang)
      (equalityGSLT (State (@Values Unit) O) (SettledStep spec.declaration lang)) :=
  strictOfObservedSteps (hosting env spec ok o₀).related (hosting env spec ok o₀).shows
    (fun {_ _ _} first second => (hosting env spec ok o₀).shows_unique first second)
    (by
      intro a t t' related stepped
      obtain ⟨b, step, related', shown⟩ := (hosting_strict env spec ok o₀).observed related stepped
      exact ⟨b, (sourceStep_top env spec ok lazy noValues a b).mp step, related', shown⟩)
    (fun {_ _ _} related stepped => (hosting_strict env spec ok o₀).forward_one related
      ((sourceStep_top env spec ok lazy noValues _ _).mpr stepped))

theorem hostingTop_strict [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec)
    (ok : Admitted lang) (lazy : ∀ c, spec.declaration.strict c = []) (noValues : spec.declaration.values = [])
    (o₀ : O) : Strict (hostingTop env spec ok lazy noValues o₀) := fun _ _ _ => rfl

/-- **At the policy `top` the settled step and the step of the flat-root program simulate each other step for
step**: from states that host the same term, every step of one is answered by one step of the other, to states that
host the same term. -/
theorem top_flatRoot [DecidableEq O] (env : RelationEnv) {lang : LanguageDef.Source} {schemas : List (Tm × Tm)}
    (compiled : compile lang = .ok schemas) (spec : Spec) (ok : Admitted lang)
    (lazy : ∀ c, spec.declaration.strict c = []) (noValues : spec.declaration.values = [])
    {o₀ : O} {a : Pattern} {s₁ : SState ℕ} {s₂ : State (@Values Unit) O}
    (hosted₁ : (FlatRoot.stepWeak env compiled).related a s₁) (hosted₂ : Holds s₂ {o₀} (fun _ => a)) :
    (∀ s₁', (stepSystem ℕ (rootRules schemas)).Step s₁ s₁' →
        ∃ (b : Pattern) (s₂' : State (@Values Unit) O), SettledStep spec.declaration lang s₂ s₂' ∧
          (FlatRoot.stepWeak env compiled).related b s₁' ∧ Holds s₂' {o₀} (fun _ => b)) ∧
      ∀ s₂', SettledStep spec.declaration lang s₂ s₂' →
        ∃ (b : Pattern) (s₁' : SState ℕ), (stepSystem ℕ (rootRules schemas)).Step s₁ s₁' ∧
          (FlatRoot.stepWeak env compiled).related b s₁' ∧ Holds s₂' {o₀} (fun _ => b) := by
  constructor
  · intro s₁' stepped
    obtain ⟨b, step, hosted₁'⟩ := FlatRoot.firing_observed compiled hosted₁ stepped
    have sourceStep : SourceStep env lang spec a b := (sourceStep_top env spec ok lazy noValues a b).mpr step
    exact ⟨b, hold {o₀} (fun _ => b),
      (settled_single_iff env spec ok hosted₂).mpr ⟨b, sourceStep, holds_hold _ _⟩, hosted₁', holds_hold _ _⟩
  · intro s₂' stepped
    obtain ⟨b, sourceStep, hosted₂'⟩ := (settled_single_iff env spec ok hosted₂).mp stepped
    obtain ⟨s₁', step, hosted₁'⟩ := FlatRoot.step_fired compiled hosted₁
      ((sourceStep_top env spec ok lazy noValues a b).mp sourceStep)
    exact ⟨b, s₁', step, hosted₁', hosted₂'⟩

/-! ## Firings at the empty path and root commits -/

/-- At a declaration without strict positions a firing is a firing under `top`. -/
theorem fired_iff_top [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (lazy : ∀ c, d.strict c = []) (s t : State (@Values Unit) O) :
    Fired d lang s t ↔
      Fires (E := extensions d) (.parts top (clauses d lang)) (frame d) s t (fun _ => true) := by
  unfold Fired
  rw [licence_top d lazy]

/-- **At the policy `top` a firing writes at the empty path**: it replaces the whole atom of a present
occurrence, which keeps its identity. -/
theorem fired_top_iff [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (lazy : ∀ c, d.strict c = []) (s t : State (@Values Unit) O) :
    Fired d lang s t ↔
      ∃ (L R : Tree) (θ : Sub d) (o : O), inPlace L R ∈ (clauses d lang).clauses ∧ o ∈ s.present ∧
        GenericRoot (frame d) s θ L R ∧
        (frame d).Solvable (a := ()) (s.knowledge ++ [((frame d).act (a := ()) (b := ()) θ L, s.label o)]) ∧
        t = after (frame d) s θ L o (s.label o) ((frame d).act (a := ()) (b := ()) θ R) := by
  rw [fired_iff_top d lang lazy]
  exact fires_top_iff (frame d) (clause_shape d lang) s t

/-- **Every firing at the policy `top` has a root commit of the same rules with the same knowledge and the same
atoms**, for each occurrence identity that is not present. -/
theorem fired_top_roots [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (lazy : ∀ c, d.strict c = []) {s t : State (@Values Unit) O} (fired : Fired d lang s t) {o' : O}
    (unused : o' ∉ s.present) :
    ∃ t', Fires (E := extensions d) (.roots (cores (clauses d lang))) (frame d) s t'
        (fun _ => true, fun _ _ _ => true) ∧ SameContent t t' ∧ o' ∈ t'.present :=
  top_to_roots (frame d) (clause_shape d lang) ((fired_iff_top d lang lazy s t).mp fired) unused

/-- **Every root commit of the rules has a firing at the policy `top` with the same knowledge and the same
atoms.** -/
theorem roots_fired_top [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (lazy : ∀ c, d.strict c = []) {s t' : State (@Values Unit) O}
    (fired : Fires (E := extensions d) (.roots (cores (clauses d lang))) (frame d) s t'
      (fun _ => true, fun _ _ _ => true)) :
    ∃ t, Fired d lang s t ∧ SameContent t t' := by
  obtain ⟨t, inPlaceFired, same⟩ := roots_to_top (frame d) (clause_shape d lang) fired
  exact ⟨t, (fired_iff_top d lang lazy s t).mpr inPlaceFired, same⟩

/-- **A firing and a root commit never give the same state**: the fired occurrence stays present after the
firing, and the root commit removes it. -/
theorem fired_top_ne_roots [DecidableEq O] (d : Declaration TermView.ofPattern) (lang : LanguageDef.Source)
    (lazy : ∀ c, d.strict c = []) {s t t' : State (@Values Unit) O} (fired : Fired d lang s t)
    (rootFired : Fires (E := extensions d) (.roots (cores (clauses d lang))) (frame d) s t'
      (fun _ => true, fun _ _ _ => true)) : t.present ≠ t'.present :=
  top_ne_roots (frame d) (clause_shape d lang) ((fired_iff_top d lang lazy s t).mp fired) rootFired

#print axioms sourceStep_top
#print axioms hostingTop
#print axioms hostingTop_strict
#print axioms top_flatRoot
#print axioms fired_top_iff
#print axioms fired_top_roots
#print axioms roots_fired_top
#print axioms fired_top_ne_roots

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
