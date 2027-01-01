module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedBinderSteps
public import Mettapedia.GSLT.LanguageDef.NamedPresentation
public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueryIssue

/-!
# The proof fibre of a resolved rule and of its core

A resolved rule runs with its original binder displays. The compiler
receives the canonical presentation. Both endpoints and each premise
of a witness have an α-class. An observer of those classes gets the
same proof alternatives, in both directions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Mettapedia.GSLT.LanguageDef (NamedPresentation)
open MatchProjection (project)
open Engine (RelationEnv)

@[simp] theorem projected (p : Premise) :
    p.eraseBinderMetadata.eraseBinderMetadata = p.eraseBinderMetadata := by
  induction p with
  | forAll _ _ _ ih => simp only [Premise.eraseBinderMetadata,ih]
  | relationQuery =>
    simp only [Premise.eraseBinderMetadata,List.map_map,Function.comp_def,Pattern.eraseBinderMetadata_idempotent]
  | _ => simp only [Premise.eraseBinderMetadata,Pattern.eraseBinderMetadata_idempotent]

theorem declaration (r : RewriteRule) : rule r.eraseBinderMetadata = rule r := by
  simp only [rule,RewriteRule.eraseBinderMetadata,List.map_map,Function.comp_def,projected,
    Pattern.eraseBinderMetadata_idempotent]

theorem declarations (p : NamedPresentation) :
    p.language.rewrites.map rule = p.nameless.rewrites.map rule := by
  change _ = (p.language.rewrites.map RewriteRule.eraseBinderMetadata).map rule
  simp only [List.map_map,Function.comp_def,declaration]

theorem literal {env : RelationEnv} (service : Independent env)
    {l k : LanguageDef.Source} (rules : l.rewrites.map rule = k.rewrites.map rule)
    {s u : Pattern} (same : s.AlphaEquiv u) {w : Witness} {t : Pattern}
    (valid : StepValid env l s w t) :
    ∃ w' t', StepValid env k u w' t' ∧ witness w = witness w' ∧ t.AlphaEquiv t' := by
  have action : Simulation env l k ⊥ ⊥ := ⟨service,rules,lifts_eq⟩
  obtain ⟨w',t',ok,hw,ht⟩ := action.fires same w (stepValid_equational_of_presentation ⊥ w valid)
  exact ⟨w',t',stepValid_presentation_of_equational (fun _ _ => Iff.rfl) _ ok,hw,ht⟩

/-- Only witness and term displays are forgotten. In particular no
rule index or ordered premise is projected out. -/
def observations (steps : Witness → Pattern → Prop) : Set (Witness × Pattern) :=
  {z | ∃ w t, steps w t ∧ (witness w,t.eraseBinderMetadata) = z}

theorem observations_eq {env : RelationEnv} (service : Independent env)
    {l k : LanguageDef.Source} (rules : l.rewrites.map rule = k.rewrites.map rule)
    {s u : Pattern} (same : s.AlphaEquiv u) :
    observations (fun w t => StepValid env l s w t) =
      observations (fun w t => StepValid env k u w t) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨w,t,ok,rfl⟩
    obtain ⟨w',t',yes,hw,ht⟩ := literal service rules same ok
    exact ⟨w',t',yes,congrArg₂ Prod.mk hw.symm (Eq.symm ht)⟩
  · rintro ⟨w,t,ok,rfl⟩
    obtain ⟨w',t',yes,hw,ht⟩ := literal service rules.symm (Eq.symm same) ok
    exact ⟨w',t',yes,congrArg₂ Prod.mk hw.symm (Eq.symm ht)⟩

/-- Every named firing has a compiled firing with the same projected
derivation and conversely. The cut between static and dynamic positions
can be chosen independently of the binder spelling. -/
theorem compiled {env : RelationEnv} (service : Independent env)
    (p : NamedPresentation) (select : Nat → Bool) (s : Pattern) :
    observations (fun w t => StepValid env p.language s w t) =
      observations (ScopedContexts.fires .presentation select
        (p.compile env) s.eraseBinderMetadata) := by
  have same : s.AlphaEquiv s.eraseBinderMetadata :=
    (Pattern.eraseBinderMetadata_idempotent s).symm
  rw [observations_eq service (declarations p) same, NamedPresentation.compile_eq,
    ResidualQueries.Scoped.fires_eq]
  apply congrArg observations
  funext w t
  exact propext (ScopedContexts.fires_iff env p.nameless .presentation select _ w t).symm

/-- A consistency check available to a receiver of a concrete proof. The
alternative witness is existential because its labels may differ. -/
theorem replay {env : RelationEnv} (service : Independent env)
    (p : NamedPresentation) {s t : Pattern} {w : Witness}
    (valid : StepValid env p.language s w t) :
    ∃ w' t', checkStep env p.nameless s.eraseBinderMetadata w' = some t' ∧
      witness w = witness w' ∧ t.AlphaEquiv t' := by
  obtain ⟨w',t',yes,hw,ht⟩ := literal service (declarations p)
    (u := s.eraseBinderMetadata) (Pattern.eraseBinderMetadata_idempotent s).symm valid
  exact ⟨_,_,(ReferenceStep.checkStep_eq_some_iff _ _ _).mpr yes,hw,ht⟩

theorem discover {env : RelationEnv} (service : Independent env)
    (p : NamedPresentation) (hints : List Pattern) {s t : Pattern} {w : Witness}
    (valid : StepValid env p.language s w t) :
    ∃ w' t' depth, ScopedPremiseCorrespondence.answer (w',t') ∈
        p.toCore.search env hints depth s.eraseBinderMetadata ∧
      witness w = witness w' ∧ t.AlphaEquiv t' := by
  obtain ⟨w',t',checked,hw,ht⟩ := replay service p valid
  rw [← p.nameless_exact] at checked
  obtain ⟨depth,seen⟩ := (p.toCore.discover_iff_checked env hints _ _ _).mpr checked
  exact ⟨w',t',depth,seen,hw,ht⟩

#print axioms discover
#print axioms compiled
#print axioms replay

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
