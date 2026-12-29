module

public import Mettapedia.OSLF.Syntax.ContextualRootEvents
public import Mettapedia.OSLF.Syntax.ContextualEquationCongruence
public import Mettapedia.OSLF.Syntax.BindingEquationQuotientSubstitution

/-!
# An equation class for each component of a scoped rule instance

Ordinary variables denote terms at the ambient scope. A metavariable denotes
a body at its own dependency prefix followed by that scope. The equation
signature may have different metavariables from the rule signature.

This factors simultaneous instantiation through all those classes, even after
the ambient variables are themselves replaced by arbitrary equation classes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

/-- Typed coordinates of a match, keeping all dependency prefixes. -/
@[ext] structure Assignment (E : List (EqAxiom S K))
    (P : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) where
  body : (i : Fin M.length) → TermQ E ((M.get i).1 ++ Γ) (M.get i).2
  close : Environment S (TermQ E) P.ctx Γ

namespace Assignment

abbrev Raw (P : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) :=
  ContextualRootEvents.Instance P Γ

def project (E : List (EqAxiom S K)) (p : Raw P Γ) : Assignment E P Γ :=
  ⟨fun i => Quotient.mk _ (p.body i), fun r x => Quotient.mk _ (p.close r x)⟩

noncomputable def representative (p : Assignment E P Γ) : Raw P Γ :=
  ⟨fun i => (p.body i).out, representativeEnv E p.close⟩

theorem project_representative (p : Assignment E P Γ) :
    project E p.representative = p := by
  apply Assignment.ext
  · funext i
    exact Quotient.out_eq _
  · funext r x
    exact mk_representativeEnv E p.close r x

theorem project_surjective : Function.Surjective (project (P := P) (Γ := Γ) E) :=
  fun p => ⟨p.representative, p.project_representative⟩

theorem project_eq_iff (p q : Raw P Γ) :
    project E p = project E q ↔
      (∀ i, EqClosure E (p.body i) (q.body i)) ∧
      (∀ r x, EqClosure E (p.close r x) (q.close r x)) := by
  constructor
  · intro h
    exact ⟨fun i => Quotient.exact (congrArg (fun a => a.body i) h),
      fun r x => Quotient.exact (congrArg (fun a => a.close r x) h)⟩
  · rintro ⟨hb, hc⟩
    exact Assignment.ext (funext fun i => Quotient.sound (hb i))
      (funext fun r => funext fun x => Quotient.sound (hc r x))

/-- Instantiation is independent of every chosen representative. -/
noncomputable def eval (p : Assignment E P Γ)
    (t : Term (withMetas S M) P.ctx s) : TermQ E Γ s :=
  Quotient.mk _ (ContextualAssignment.instantiate p.representative.body
    (fun _ x => .var x) p.representative.close t)

theorem eval_project (p : Raw P Γ) (t : Term (withMetas S M) P.ctx s) :
    (project E p).eval t =
      Quotient.mk _ (ContextualAssignment.instantiate p.body (fun _ x => .var x) p.close t) := by
  obtain ⟨hb, hc⟩ := (project_eq_iff _ _).mp (project_representative (project E p))
  exact Quotient.sound (ContextualAssignment.instantiate_eqClosure _ _ hb
    _ _ (fun _ _ => .refl _) _ _ hc t)

noncomputable def source (p : Assignment E P Γ) := p.eval P.lhs
noncomputable def target (p : Assignment E P Γ) := p.eval P.rhs

theorem source_project (p : Raw P Γ) :
    (project E p).source = Quotient.mk _ p.source := eval_project p P.lhs

theorem target_project (p : Raw P Γ) :
    (project E p).target = Quotient.mk _ p.target := eval_project p P.rhs

/-- An ambient substitution is lifted separately over each dependency list. -/
noncomputable def map (σ : Environment S (TermQ E) Γ Δ) (p : Assignment E P Γ) :
    Assignment E P Δ :=
  ⟨fun i => substitute E ((algebra E).liftEnvironment σ (M.get i).1) (p.body i),
   fun r x => substitute E σ (p.close r x)⟩

theorem map_project (σ : Environment S (TermQ E) Γ Δ) (p : Raw P Γ) :
    (project E p).map σ = project E (p.map (representativeEnv E σ)) := by
  apply Assignment.ext
  · funext i
    exact substitute_eq_bindQ E _ _ (liftEnvironment_represented E σ (M.get i).1)
      (Quotient.mk _ (p.body i))
  · rfl

theorem map_represented (σ : Environment S (TermQ E) Γ Δ) (τ : Sub S Γ Δ)
    (h : ∀ r x, (Quotient.mk _ (τ r x) : TermQ E Δ r) = σ r x) (p : Raw P Γ) :
    (project E p).map σ = project E (p.map τ) := by
  rw [map_project, project_eq_iff]
  have point : ∀ r x, EqClosure E (representativeEnv E σ r x) (τ r x) :=
    fun r x => Quotient.exact ((mk_representativeEnv E σ r x).trans (h r x).symm)
  exact ⟨fun i => eqClosure_bind_pointwise _ _
    (eqClosure_liftSub _ _ point (M.get i).1) (p.body i),
    fun r x => eqClosure_bind_pointwise _ _ point (p.close r x)⟩

theorem map_identity (p : Assignment E P Γ) :
    p.map (fun _ x => Quotient.mk _ (.var x)) = p := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_represented _ (fun _ x => .var x) (fun _ _ => rfl), p.map_id]

theorem map_comp (σ : Environment S (TermQ E) Γ Δ)
    (τ : Environment S (TermQ E) Δ Θ) (p : Assignment E P Γ) :
    (p.map σ).map τ = p.map (fun r x => substitute E τ (σ r x)) := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_project, map_project, ContextualRootEvents.Instance.map_comp]
  exact (map_represented _ _ (fun r x => by
    rw [← mk_representativeEnv E σ r x]
    rfl) _).symm

theorem eval_map (σ : Environment S (TermQ E) Γ Δ) (p : Assignment E P Γ)
    (t : Term (withMetas S M) P.ctx s) :
    (p.map σ).eval t = substitute E σ (p.eval t) := by
  obtain ⟨p, rfl⟩ := project_surjective p
  rw [map_project, eval_project, eval_project]
  unfold ContextualRootEvents.Instance.map
  rw [ContextualAssignment.instantiate_mapSub, substitute_mk,
    ContextualAssignment.bind_instantiate]
  simp only [bind, bind_id]

end Assignment

end Mettapedia.OSLF.Binding.QuotientMatching

