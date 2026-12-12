module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession

/-! Model soundness for an observed live theorem handle. Only the grants
actually cited by the occurrence must be justified in the model background. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeInference

theorem represented_unique (a : Represents w g allowed p first)
    (b : Represents w g allowed p second) : first = second :=
  Theorem.ext (Finset.ext fun x => (a.support x).trans (b.support x).symm)
    (Sequent.ext (Finset.ext fun x => (a.hypotheses x).trans (b.hypotheses x).symm)
      (term_unique a.conclusion b.conclusion))

/-- Equal statements granted at two slots have indistinguishable support in
the statement-valued source theorem. The native occurrence still records
which slot licensed it. -/
theorem repeated_grant_observation (w : Symbols) (g : Graph) (root : Id) (th : Theorem) :
    Represents w g #[root,root] ⟨[],root,[0]⟩ th ↔ Represents w g #[root,root] ⟨[],root,[1]⟩ th := by
  have same (q : Sequent) : GrantAt w g #[root,root] 0 q ↔ GrantAt w g #[root,root] 1 q := by
    simp [GrantAt]
  constructor <;> intro given <;> refine ⟨given.conclusion,given.hypotheses,fun q => ?_⟩
  · have old : q ∈ th.axioms ↔ GrantAt w g #[root,root] 0 q := by simpa using given.support q
    simpa using old.trans (same q)
  · have old : q ∈ th.axioms ↔ GrantAt w g #[root,root] 1 q := by simpa using given.support q
    simpa using old.trans (same q).symm

theorem observed_derives (s : Session v) (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy]
    (world : DecodesTypes w s.store.graph) (opId : Function.Injective w.operator)
    (constId : Function.Injective w.constant) (permitted : ∀ i q, GrantAt w v.initial v.grants i q → policy q)
    (read : view s.store i = some p) (means : Represents w s.store.graph v.grants p th) :
    Derives (Rule policy) th := by
  obtain ⟨out,located,proof⟩ := issued_derives s w policy world opId constId permitted read
  exact represented_unique located means ▸ proof

theorem handle_models (s : Session v) (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy]
    (world : DecodesTypes w s.store.graph) (opId : Function.Injective w.operator)
    (constId : Function.Injective w.constant) (permitted : ∀ i q, GrantAt w v.initial v.grants i q → policy q)
    (read : view s.store i = some p) (means : Represents w s.store.graph v.grants p th)
    {Θ : HOL.ClosedTheorySet Symbol} (closed : VariableFreeSubstitutionClosed Θ)
    (cited : ∀ j ∈ p.grants, ∀ q, GrantAt w s.store.graph v.grants j q → TranslatedProvable Θ q)
    (model : HOL.HenkinModel AtomicTy Symbol) (extensional : model.FunctionsRespectEqv)
    (holds : ∀ ψ ∈ Θ, model.models ψ) :
    ∃ φ, Translates [] th.sequent.concl.term .prop φ ∧
      ((∀ ψ ∈ translatedHypotheses th.sequent.hyp, model.models ψ) → model.models φ) := by
  have proof := derives_shared policy (observed_derives s w policy world opId constId permitted read means)
  apply derives_models closed proof _ model extensional holds
  intro q hq
  obtain ⟨j,mem,authority⟩ := (means.support q).mp hq
  exact cited j mem q authority

/-- A grant-free handle cannot denote closed falsity, including in a session
that has authorized other axioms. -/
theorem handle_not_falsity (s : Session v) (w : Symbols) (policy : AxiomPolicy) [DecidablePred policy]
    (world : DecodesTypes w s.store.graph) (opId : Function.Injective w.operator)
    (constId : Function.Injective w.constant) (permitted : ∀ i q, GrantAt w v.initial v.grants i q → policy q)
    (read : view s.store i = some p) (means : Represents w s.store.graph v.grants p th)
    (unused : p.grants = []) : th.sequent ≠ ⟨∅,falsity⟩ := by
  apply falsity_not_derivable_of_axioms_eq_empty
    (derives_shared policy (observed_derives s w policy world opId constId permitted read means))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨j,mem,_⟩ := (means.support q).mp hq
  simp [unused] at mem

#print axioms handle_models
#print axioms handle_not_falsity
end Mettapedia.Logic.TierZero.Adequacy.HOLNativeSession
