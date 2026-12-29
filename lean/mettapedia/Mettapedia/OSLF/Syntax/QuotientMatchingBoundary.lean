module

public import Mettapedia.OSLF.Syntax.QuotientMatching

/-!
# The equation-decision obligation of exact matching

Existential matching accepts any scoped pattern or target. It specializes
to the assignment semantics of rewrite firings. Even the closed, literal
fragment is equivalent to the closed word problem of the supplied theory.
The stronger task of enumerating all assignments also needs finite coverage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

/-- Unrestricted semantic matching, with no supplied assignment and with
independent equation and pattern signatures. -/
def Matches (E : List (EqAxiom S K)) (p : Term (withMetas S M) Δ s)
    (t : Term S Γ s) : Prop :=
  ∃ (m : ContextualAssignment S M Γ) (σ : Sub S Δ Γ),
    EqClosure E (ContextualAssignment.instantiate m (fun _ x => .var x) σ p) t

theorem assignment_iff (P : UnpositionedRewrite (withMetas S M)) (t : Term S Γ P.sort) :
    Matches E P.lhs t ↔ ∃ a : Assignment E P Γ, a.source = Quotient.mk _ t := by
  constructor
  · rintro ⟨m,σ,h⟩
    exact ⟨Assignment.project E ⟨m,σ⟩,
      (Assignment.source_project _).trans (Quotient.sound h)⟩
  · rintro ⟨a,h⟩
    obtain ⟨p,rfl⟩ := Assignment.project_surjective a
    exact ⟨p.body,p.close,Quotient.exact ((Assignment.source_project _).symm.trans h)⟩

theorem target_congr {t u : Term S Γ s} (h : EqClosure E t u)
    (p : Term (withMetas S M) Δ s) :
    Matches E p t ↔ Matches E p u := by
  exact ⟨fun ⟨m,σ,e⟩ => ⟨m,σ,e.trans h⟩, fun ⟨m,σ,e⟩ => ⟨m,σ,e.trans h.symm⟩⟩

theorem substitute (p : Term (withMetas S M) Δ s) {t : Term S Γ s}
    (h : Matches E p t) (τ : Sub S Γ Θ) :
    Matches E p (bind τ t) := by
  obtain ⟨m,σ,h⟩ := h
  refine ⟨ContextualAssignment.mapSub τ m,fun r x => bind τ (σ r x),?_⟩
  have eq := eqClosure_bind τ h
  rw [ContextualAssignment.instantiate_mapSub]
  rw [ContextualAssignment.bind_instantiate] at eq
  simpa only [bind,bind_id] using eq

theorem literal_iff (x y : Term S [] s) :
    Matches E (embed (M := []) x) y ↔ EqClosure E x y := by
  constructor
  · rintro ⟨m,σ,h⟩
    have e : σ = fun _ x => .var x := by
      funext r v
      exact nomatch v
    rw [ContextualAssignment.instantiate_noMetas, instantiate_embed, e, bind_id] at h
    exact h
  · intro h
    refine ⟨fun i => Fin.elim0 i,fun _ x => .var x,?_⟩
    rw [ContextualAssignment.instantiate_noMetas, instantiate_embed, bind_id]
    exact h

/-- A literal matcher and an equation checker are mutually implementable,
even when the full matching problem is more demanding. -/
theorem literal_decidable_iff (test : ∀ s : S.Srt, Term S [] s → Term S [] s → Bool) :
    (∀ s x y, test s x y = true ↔ Matches E (embed (M := []) x) y) ↔
      (∀ s x y, test s x y = true ↔ EqClosure E x y) := by
  simp only [literal_iff]

/-- In particular, deciding *existence* of any match would already supply
an equation decision procedure. This does not require the solver to return
the assignment or enumerate alternative proofs. -/
def reduceToMatching
    (solver : ∀ (M : List (MetaArity S)) (Δ : Ctx S) (s : S.Srt),
      Term (withMetas S M) Δ s → Term S [] s → Bool)
    (exact : ∀ M Δ s p t, solver M Δ s p t = true ↔ Matches E p t) :
    {test : ∀ s : S.Srt, Term S [] s → Term S [] s → Bool //
      ∀ s x y, test s x y = true ↔ EqClosure E x y} :=
  ⟨fun s x y => solver [] [] s (embed x) y,
    fun _ x y => (exact _ _ _ _ _).trans (literal_iff x y)⟩

/-- A finite scanner for the scoped literal-matching fragment need not
know all representatives of the subject, provided it covers all solutions. -/
theorem found_match_iff [∀ r : S.Srt, DecidableEq (S.Op r)] [DecidableEq S.Srt]
    (supported : MatchingSupportedT [] P.lhs)
    (t : Term S [] P.sort) (ts : List (Term S [] P.sort))
    (sound : ∀ u ∈ ts, EqClosure E u t)
    (complete : Assignment.Covers P (Quotient.mk (eqSetoid E [] P.sort) t) ts) :
    (∃ a : Assignment E P [], Assignment.Found ts a) ↔ Matches E P.lhs t := by
  rw [assignment_iff P]
  exact exists_congr ((Assignment.scan_exact_iff supported _ ts
    (fun u h => Quotient.sound (sound u h))).mpr complete)

end Mettapedia.OSLF.Binding.QuotientMatching

