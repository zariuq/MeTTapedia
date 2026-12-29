module

public import Mettapedia.OSLF.Syntax.QuotientAssignments
public import Mettapedia.OSLF.Syntax.QuotientContextCategory

/-!
# Located firings with a class for the frame and for every captured term

Instruments can inspect the joint choice of frame, substitution and result.
Keeping those choices together matters for non-injective patterns. Projection
is onto, and an instrument descends exactly when its readout is constant on
each fibre. The closed edge relation is the original step modulo equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

/-- An action label including the position of the redex. -/
@[ext] structure Firing (E : List (EqAxiom S K))
    (P : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) (s : S.Srt) where
  assignment : Assignment E P Γ
  frame : LinearClass E Γ P.sort s

namespace Firing

abbrev Raw (P : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) (s : S.Srt) :=
  ContextualLocatedEvents.Instance P Γ s

def project (E : List (EqAxiom S K)) (p : Raw P Γ s) : Firing E P Γ s :=
  ⟨Assignment.project E p.root, LinearClass.ofContext E p.context⟩

theorem project_surjective : Function.Surjective (project (P := P) (Γ := Γ) (s := s) E) := by
  rintro ⟨a, k⟩
  obtain ⟨r, rfl⟩ := Assignment.project_surjective a
  obtain ⟨l, rfl⟩ := LinearClass.representative E k
  exact ⟨⟨r, l⟩, rfl⟩

theorem project_eq_iff (p q : Raw P Γ s) :
    project E p = project E q ↔
      (∀ i, EqClosure E (p.root.body i) (q.root.body i)) ∧
      (∀ r x, EqClosure E (p.root.close r x) (q.root.close r x)) ∧
      EqClosure E p.context.toTerm q.context.toTerm := by
  simp only [project, Firing.mk.injEq, Assignment.project_eq_iff,
    LinearClass.ofContext_eq_iff, and_assoc]

/-- Every equation-invariant observation has a unique readout on class firings.
This applies to predicates, multi-output records and quantitative readings. -/
theorem descent_iff {α : Type*} (f : Raw P Γ s → α) :
    (∃! g : Firing E P Γ s → α, ∀ e, g (project E e) = f e) ↔
      (∀ p q, (∀ i, EqClosure E (p.root.body i) (q.root.body i)) →
        (∀ r x, EqClosure E (p.root.close r x) (q.root.close r x)) →
        EqClosure E p.context.toTerm q.context.toTerm → f p = f q) := by
  constructor
  · rintro ⟨g, hg, _⟩ p q hb hc hk
    rw [← hg p, ← hg q, (project_eq_iff _ _).mpr ⟨hb, hc, hk⟩]
  · intro h
    choose rep hrep using (project_surjective (E := E) (P := P) (Γ := Γ) (s := s))
    have valid (p : Raw P Γ s) : f (rep (project E p)) = f p := by
      obtain ⟨hb, hc, hk⟩ := (project_eq_iff _ _).mp (hrep (project E p))
      exact h _ _ hb hc hk
    refine ⟨fun d => f (rep d), valid, ?_⟩
    intro g hg
    funext d
    exact (congrArg g (hrep d).symm).trans (hg _)

noncomputable def source (p : Firing E P Γ s) :=
  LinearClass.plug E p.frame p.assignment.source

noncomputable def target (p : Firing E P Γ s) :=
  LinearClass.plug E p.frame p.assignment.target

theorem source_project (p : Raw P Γ s) :
    (project E p).source = Quotient.mk _ p.source := by
  simp only [source, project, Assignment.source_project]
  rfl

theorem target_project (p : Raw P Γ s) :
    (project E p).target = Quotient.mk _ p.target := by
  simp only [target, project, Assignment.target_project]
  rfl

/-- Composition of frames exposes the same assignment inside a larger term. -/
def under (L : LinearClass E Γ s b) (p : Firing E P Γ s) : Firing E P Γ b :=
  ⟨p.assignment, LinearClass.comp E L p.frame⟩

theorem under_endpoints (L : LinearClass E Γ s b) (p : Firing E P Γ s) :
    (p.under L).source = LinearClass.plug E L p.source ∧
    (p.under L).target = LinearClass.plug E L p.target :=
  ⟨LinearClass.plug_comp _ _ _ _, LinearClass.plug_comp _ _ _ _⟩

noncomputable def map (σ : Environment S (TermQ E) Γ Δ) (p : Firing E P Γ s) :
    Firing E P Δ s :=
  ⟨p.assignment.map σ, LinearClass.substitute E (representativeEnv E σ) p.frame⟩

theorem map_under (σ : Environment S (TermQ E) Γ Δ)
    (L : LinearClass E Γ s b) (p : Firing E P Γ s) :
    (p.under L).map σ = (p.map σ).under
      (LinearClass.substitute E (representativeEnv E σ) L) :=
  Firing.ext rfl (LinearClass.substitute_comp _ _ _ _)

theorem map_represented (σ : Environment S (TermQ E) Γ Δ) (τ : Sub S Γ Δ)
    (h : ∀ r x, (Quotient.mk _ (τ r x) : TermQ E Δ r) = σ r x) (p : Raw P Γ s) :
    (project E p).map σ = project E (p.map τ) := by
  apply Firing.ext (Assignment.map_represented σ τ h p.root)
  change LinearClass.substitute E _ (LinearClass.ofContext E p.context) =
    LinearClass.ofContext E (ContextualLinearSubstitution.map τ p.context)
  rw [← LinearClass.substitute_ofContext]
  apply Subtype.ext
  exact Quotient.sound (eqClosure_bind_pointwise _ _
    (eqClosure_liftSub _ _ (fun r x => Quotient.exact
      ((mk_representativeEnv E σ r x).trans (h r x).symm)) [P.sort]) p.context.toTerm)

theorem map_project (σ : Environment S (TermQ E) Γ Δ) (p : Raw P Γ s) :
    (project E p).map σ = project E (p.map (representativeEnv E σ)) :=
  map_represented σ _ (mk_representativeEnv E σ) p

theorem map_identity (p : Firing E P Γ s) :
    p.map (fun _ x => Quotient.mk _ (.var x)) = p := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_represented _ (fun _ x => .var x) (fun _ _ => rfl), p.map_id]

theorem map_comp (σ : Environment S (TermQ E) Γ Δ)
    (τ : Environment S (TermQ E) Δ Θ) (p : Firing E P Γ s) :
    (p.map σ).map τ = p.map (fun r x => substitute E τ (σ r x)) := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_project, map_project, ContextualLocatedEvents.Instance.map_comp]
  exact (map_represented _ _ (fun r x => by
    rw [← mk_representativeEnv E σ r x]
    rfl) _).symm

theorem source_map (σ : Environment S (TermQ E) Γ Δ) (p : Firing E P Γ s) :
    (p.map σ).source = substitute E σ p.source := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_project, source_project, source_project, ContextualLocatedEvents.Instance.source_map,
    substitute_mk]

theorem target_map (σ : Environment S (TermQ E) Γ Δ) (p : Firing E P Γ s) :
    (p.map σ).target = substitute E σ p.target := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_project, target_project, target_project, ContextualLocatedEvents.Instance.target_map,
    substitute_mk]

/-- A single instrument applied to a single firing. -/
def Reads (test : Firing E P Γ s → Prop) (x y : TermQ E Γ s) : Prop :=
  ∃ p, p.source = x ∧ test p ∧ p.target = y

theorem reads_iff (test : Firing E P Γ s → Prop) (x y : TermQ E Γ s) :
    Reads test x y ↔
      ∃ p : Raw P Γ s, Quotient.mk _ p.source = x ∧ test (project E p) ∧
        Quotient.mk _ p.target = y := by
  constructor
  · rintro ⟨p, hs, ht, hu⟩
    obtain ⟨e, rfl⟩ := project_surjective p
    exact ⟨e, (source_project e).symm.trans hs, ht, (target_project e).symm.trans hu⟩
  · rintro ⟨e, hs, ht, hu⟩
    exact ⟨_, (source_project e).trans hs, ht, (target_project e).trans hu⟩

theorem stepQ_iff (R : PositionedRewrite (withMetas S M))
    {E : List (EqAxiom S M)} (x y : TermQ E [] s) :
    StepQ E R x y ↔ ∃ p : Firing E R.unpositioned [] s, p.source = x ∧ p.target = y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      rw [stepQ_mk, ContextualLocatedEvents.stepModE_iff]
      constructor
      · rintro ⟨p, hs, ht⟩
        exact ⟨project E p, (source_project p).trans hs, (target_project p).trans ht⟩
      · rintro ⟨p, hs, ht⟩
        obtain ⟨e, rfl⟩ := project_surjective p
        exact ⟨e, (source_project e).symm.trans hs, (target_project e).symm.trans ht⟩

end Firing

end Mettapedia.OSLF.Binding.QuotientMatching

