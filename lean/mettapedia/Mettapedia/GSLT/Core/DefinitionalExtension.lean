module

public import Mettapedia.GSLT.Core.OperationalRealization

/-!
# Definitional extensions of a GSLT

The inclusion preserves old equations and steps. Expansion fixes the old
syntax, unfolds each extended term by an equation, and implements each
extended step by a finite path. In particular, a primitive rule for a
defined operation needs a path proof in the base.

Old equations and finite runs are conservative. At any extended term,
reachability of an equation-invariant base observation agrees with its
reachability after expansion. The path certificate retains the base steps,
so the latter theorem does not identify their costs with the costs of the
extended rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT

open IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe uBase uExtended uFurther

/-- A split operational realization with a defining equation for expansion. -/
structure DefinitionalExtension (base : GSLT.{uBase}) (extended : GSLT.{uExtended}) where
  inclusion : OperationalTranslation base extended
  expansion : OperationalRealization extended base
  expand_inclusion : Function.LeftInverse expansion.mapTerm inclusion.mapTerm
  unfold_equiv : ∀ term, extended.Equiv term (inclusion.mapTerm (expansion.mapTerm term))

namespace DefinitionalExtension

variable {base : GSLT.{uBase}} {extended : GSLT.{uExtended}}

private theorem step_resp_left {theory : GSLT} {source redex target : theory.Term}
    (before : theory.Equiv source redex) (step : theory.Step redex target) :
    theory.Step source target := by
  obtain ⟨next, moved, equivalent⟩ :=
    theory.rewrites_resp_left (theory.equations.iseqv.symm before) step
  exact theory.rewrites_resp_right moved (theory.equations.iseqv.symm equivalent)

theorem inclusion_injective (extension : DefinitionalExtension base extended) :
    Function.Injective extension.inclusion.mapTerm :=
  extension.expand_inclusion.injective

/-- The defining equations add no equations between old terms. -/
theorem inclusion_equiv_iff (extension : DefinitionalExtension base extended)
    (source target : base.Term) :
    extended.Equiv (extension.inclusion.mapTerm source) (extension.inclusion.mapTerm target) ↔
      base.Equiv source target := by
  constructor
  · intro equivalent
    have expanded := extension.expansion.mapEquiv equivalent
    rw [extension.expand_inclusion source, extension.expand_inclusion target] at expanded
    exact expanded
  · exact extension.inclusion.mapEquiv

/-- Even paths using new rules have a base execution between the same old
endpoints. The expansion may use a different number of steps. -/
theorem inclusion_multiStep_iff (extension : DefinitionalExtension base extended)
    (source target : base.Term) :
    extended.MultiStep (extension.inclusion.mapTerm source) (extension.inclusion.mapTerm target) ↔
      base.MultiStep source target := by
  constructor
  · intro path
    have expanded := extension.expansion.mapMultiStep path
    rw [extension.expand_inclusion source, extension.expand_inclusion target] at expanded
    exact expanded
  · exact (OperationalRealization.ofTranslation extension.inclusion).mapMultiStep

/-- Every finite base path out of an expansion lifts to the defined
expression and retains its exact endpoint under expansion. -/
theorem lift_expansion_path (extension : DefinitionalExtension base extended)
    {source : extended.Term} {target : base.Term}
    (path : base.MultiStep (extension.expansion.mapTerm source) target) :
    ∃ final, extended.MultiStep source final ∧ extension.expansion.mapTerm final = target := by
  cases path with
  | refl => exact ⟨source, .refl _, rfl⟩
  | step edge rest =>
      exact ⟨extension.inclusion.mapTerm target,
        .step (step_resp_left (extension.unfold_equiv source) (extension.inclusion.mapStep edge))
          ((OperationalRealization.ofTranslation extension.inclusion).mapMultiStep rest),
        extension.expand_inclusion target⟩

/-- Two expressions are definitionally equal exactly when their expansions
are equal in the base equation theory. -/
theorem expansion_equiv_iff (extension : DefinitionalExtension base extended)
    (source target : extended.Term) :
    base.Equiv (extension.expansion.mapTerm source) (extension.expansion.mapTerm target) ↔
      extended.Equiv source target := by
  constructor
  · intro equivalent
    exact extended.equations.iseqv.trans (extension.unfold_equiv source)
      (extended.equations.iseqv.trans (extension.inclusion.mapEquiv equivalent)
        (extended.equations.iseqv.symm (extension.unfold_equiv target)))
  · exact extension.expansion.mapEquiv

/-- Expansion and folding preserve reachability of base observations. The
reverse uses the defining equation at the actual source expression. -/
theorem expansion_reachable_iff {extended : GSLT.{uBase}}
    (extension : DefinitionalExtension base extended)
    (observation : EquationPredicate base) (source : extended.Term) :
    semanticReach extended (extension.expansion.equationMap.pullback observation) source ↔
      semanticReach base observation (extension.expansion.mapTerm source) := by
  constructor
  · exact extension.expansion.preserves_semanticReach observation source
  · rintro ⟨target, path, observed⟩
    obtain ⟨final, lifted, expanded⟩ := extension.lift_expansion_path path
    refine ⟨final, lifted, ?_⟩
    change observation (extension.expansion.mapTerm final)
    rw [expanded]
    exact observed

/-- Successive definitions expand in reverse order to their inclusions. -/
def comp {further : GSLT.{uFurther}} (first : DefinitionalExtension base extended)
    (second : DefinitionalExtension extended further) : DefinitionalExtension base further where
  inclusion := first.inclusion.comp second.inclusion
  expansion := second.expansion.comp first.expansion
  expand_inclusion := by
    intro term
    change first.expansion.mapTerm (second.expansion.mapTerm
      (second.inclusion.mapTerm (first.inclusion.mapTerm term))) = term
    rw [second.expand_inclusion, first.expand_inclusion]
  unfold_equiv term := further.equations.iseqv.trans (second.unfold_equiv term)
    (second.inclusion.mapEquiv (first.unfold_equiv (second.expansion.mapTerm term)))

/-! ## Definitions with primitive rules -/

section Rules

variable {Term : Type uExtended}

/-- Extend the term syntax by definitions and give it additional primitive
rules. Equations compare expansions, and a step uses one base rule or one
primitive rule modulo these equations. -/
def withDefinitions (base : GSLT.{uBase}) (expand : Term → base.Term)
    (primitive : Term → Term → Prop) : GSLT.{uExtended} where
  Term := Term
  equations := Setoid.comap expand base.equations
  rewrites source target :=
    ∃ redex contractum,
      base.Equiv (expand source) (expand redex) ∧
      (base.Step (expand redex) (expand contractum) ∨ primitive redex contractum) ∧
      base.Equiv (expand contractum) (expand target)
  rewrites_resp_left := by
    rintro _ _ target equivalent ⟨redex, contractum, before, rule, after⟩
    exact ⟨target,
      ⟨redex, contractum,
        base.equations.iseqv.trans (base.equations.iseqv.symm equivalent) before, rule, after⟩,
      base.equations.iseqv.refl _⟩
  rewrites_resp_right := by
    rintro _ _ _ ⟨redex, contractum, before, rule, after⟩ equivalent
    exact ⟨redex, contractum, before, rule, base.equations.iseqv.trans after equivalent⟩

theorem primitive_step {expand : Term → base.Term} {primitive : Term → Term → Prop}
    {source target : Term} (rule : primitive source target) :
    (withDefinitions base expand primitive).Step source target :=
  ⟨source, target, base.equations.iseqv.refl _, .inr rule, base.equations.iseqv.refl _⟩

private theorem nonemptyPath_resp_left {source redex target : base.Term}
    (before : base.Equiv source redex) (path : Relation.TransGen base.Step redex target) :
    Relation.TransGen base.Step source target := by
  induction path with
  | single step => exact .single (step_resp_left before step)
  | tail _ step ih => exact .tail ih step

private theorem nonemptyPath_resp_right {source contractum target : base.Term}
    (path : Relation.TransGen base.Step source contractum)
    (after : base.Equiv contractum target) : Relation.TransGen base.Step source target := by
  cases path with
  | single step => exact .single (base.rewrites_resp_right step after)
  | tail previous step => exact .tail previous (base.rewrites_resp_right step after)

theorem executionPath_of_nonemptyPath {source target : base.Term}
    (path : Relation.TransGen base.Step source target) : Nonempty (ExecutionPath base source target) := by
  induction path with
  | single step => exact ⟨.cons ⟨step⟩ (.refl _)⟩
  | tail _ step ih =>
      obtain ⟨previous⟩ := ih
      exact ⟨previous.append (.cons ⟨step⟩ (.refl _))⟩

theorem step_expands {expand : Term → base.Term} {primitive : Term → Term → Prop}
    (realize : ∀ {source target}, primitive source target →
      Relation.TransGen base.Step (expand source) (expand target))
    {source target : Term} (step : (withDefinitions base expand primitive).Step source target) :
    Relation.TransGen base.Step (expand source) (expand target) := by
  obtain ⟨_, _, before, rule, after⟩ := step
  exact nonemptyPath_resp_right (nonemptyPath_resp_left before
    (rule.elim Relation.TransGen.single realize)) after

private theorem reverse_nonemptyPath {source target : base.Term}
    (path : Relation.TransGen base.Step source target) :
    Relation.TransGen (fun next state => base.Step state next) target source := by
  induction path with
  | single step => exact .single step
  | tail _ step ih => exact Relation.TransGen.head step ih

/-- Fusing nonempty paths preserves strong normalization. The base steps
remain available and each new step is a strict descent in the base path
relation. -/
theorem accessibility_iff_ofRules (embed : base.Term → Term) (expand : Term → base.Term)
    (retract : Function.LeftInverse expand embed) (primitive : Term → Term → Prop)
    (realize : ∀ {source target}, primitive source target →
      Relation.TransGen base.Step (expand source) (expand target)) (term : Term) :
    Acc (fun next state => (withDefinitions base expand primitive).Step state next) term ↔
      Acc (fun next state => base.Step state next) (expand term) := by
  constructor
  · intro accessible
    induction accessible with
    | intro state _ ih =>
        refine Acc.intro (expand state) ?_
        intro next step
        have extendedStep : (withDefinitions base expand primitive).Step state (embed next) := by
          refine ⟨state, embed next, base.equations.iseqv.refl _, .inl ?_, base.equations.iseqv.refl _⟩
          rw [retract next]
          exact step
        have result := ih (embed next) extendedStep
        rw [retract next] at result
        exact result
  · intro accessible
    have lifted := InvImage.accessible expand accessible.transGen
    refine Subrelation.accessible (a := term) ?_ lifted
    intro next state step
    exact reverse_nonemptyPath (step_expands (expand := expand) (primitive := primitive)
      (source := state) (target := next) realize step)

/-- The primitive rules are derived when each executes by an actual
nonempty base path. This supplies the conservative extension and the
two-sided reachability theorem for its defining equations. -/
noncomputable def ofRules (embed : base.Term → Term) (expand : Term → base.Term)
    (retract : Function.LeftInverse expand embed) (primitive : Term → Term → Prop)
    (realize : ∀ {source target}, primitive source target →
      Relation.TransGen base.Step (expand source) (expand target)) :
    DefinitionalExtension base (withDefinitions base expand primitive) where
  inclusion :=
    { mapTerm := embed
      mapEquiv := fun {source target} equivalent => by
        change base.Equiv (expand (embed source)) (expand (embed target))
        rw [retract source, retract target]
        exact equivalent
      mapStep := fun {source target} step => by
        refine ⟨_, _, base.equations.iseqv.refl _, .inl ?_, base.equations.iseqv.refl _⟩
        rw [retract source, retract target]
        exact step }
  expansion :=
    { mapTerm := expand
      mapEquiv := fun equivalent => equivalent
      mapStep := fun {source target} step => Classical.choice (executionPath_of_nonemptyPath
        (step_expands (expand := expand) (primitive := primitive)
          (source := source) (target := target) realize step)) }
  expand_inclusion := retract
  unfold_equiv term := by
    change base.Equiv (expand term) (expand (embed (expand term)))
    rw [retract]
    exact base.equations.iseqv.refl _

end Rules

end DefinitionalExtension
end Mettapedia.GSLT
