module

public import Mettapedia.OSLF.Syntax.QuotientInstruments

/-!
# Finite search for all matching class labels

Finite ranges are needed only for values that can occur in a successful
firing at the given subject. The algorithm enumerates ordinary substitutions,
bodies in their dependency contexts and frames. No assumption of linearity
of a pattern is used. Soundness requires only a sound equality test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

namespace Candidates

def consVar {a : S.Srt} (t : Term S Γ a) (σ : Sub S Δ Γ) : Sub S (a :: Δ) Γ
  | _, .zero => t
  | r, .succ v => σ r v

/-- All assignments from a family of candidate lists indexed by sort. -/
def valuations (xs : (a : S.Srt) → List (Term S Γ a)) :
    (Δ : Ctx S) → List (Sub S Δ Γ)
  | [] => [fun _ v => nomatch v]
  | a :: Δ => (xs a).flatMap fun t => (valuations xs Δ).map (consVar t)

theorem valuations_cover (E : List (EqAxiom S K))
    (xs : (a : S.Srt) → List (Term S Γ a)) (σ : Sub S Δ Γ)
    (h : ∀ a v, ∃ t ∈ xs a, EqClosure E t (σ a v)) :
    ∃ τ ∈ valuations xs Δ, ∀ a v, EqClosure E (τ a v) (σ a v) := by
  induction Δ with
  | nil => exact ⟨_, .head _, fun _ v => nomatch v⟩
  | cons a Δ ih =>
    obtain ⟨t, ht, eq⟩ := h a .zero
    obtain ⟨τ, hτ, he⟩ := ih (fun r v => σ r (.succ v)) (fun r v => h r (.succ v))
    refine ⟨consVar t τ, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩, ?_⟩
    intro r v
    cases v with
    | zero => exact eq
    | succ v => exact he r v

def consMeta {d : MetaArity S} (t : Term S (d.1 ++ Γ) d.2)
    (u : ContextualAssignment S M Γ) : ContextualAssignment S (d :: M) Γ
  | ⟨0, _⟩ => t
  | ⟨n+1, h⟩ => u ⟨n, Nat.lt_of_succ_lt_succ h⟩

def bodies (xs : (d : MetaArity S) → List (Term S (d.1 ++ Γ) d.2)) :
    (M : List (MetaArity S)) → List (ContextualAssignment S M Γ)
  | [] => [fun i => Fin.elim0 i]
  | d :: M => (xs d).flatMap fun t => (bodies xs M).map (consMeta t)

theorem bodies_cover (E : List (EqAxiom S K))
    (xs : (d : MetaArity S) → List (Term S (d.1 ++ Γ) d.2))
    (p : ContextualAssignment S M Γ)
    (h : ∀ i, ∃ t ∈ xs (M.get i), EqClosure E t (p i)) :
    ∃ u ∈ bodies xs M, ∀ i, EqClosure E (u i) (p i) := by
  induction M with
  | nil => exact ⟨_, .head _, fun i => Fin.elim0 i⟩
  | cons d M ih =>
    obtain ⟨t, ht, eq⟩ := h ⟨0, by simp⟩
    obtain ⟨u, hu, he⟩ := ih (fun i => p i.succ) (fun i => h i.succ)
    refine ⟨consMeta t u, List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
    rintro ⟨_ | n, hn⟩
    · exact eq
    · exact he ⟨n, Nat.lt_of_succ_lt_succ hn⟩

/-- The box may depend on the subject and rule. -/
structure Box (P : UnpositionedRewrite (withMetas S M)) (Γ : Ctx S) (s : S.Srt) where
  vars : (a : S.Srt) → List (Term S Γ a)
  metas : (d : MetaArity S) → List (Term S (d.1 ++ Γ) d.2)
  frames : List (LinCtx S P.sort Γ s)

namespace Box

def all (b : Box P Γ s) : List (Firing.Raw P Γ s) :=
  (bodies b.metas M).flatMap fun p =>
    (valuations b.vars P.ctx).flatMap fun σ =>
      b.frames.map fun k => ⟨⟨p, σ⟩, k⟩

def Covers (b : Box P Γ s) (x : TermQ E Γ s) : Prop :=
  ∀ p : Firing.Raw P Γ s, Quotient.mk _ p.source = x →
    (∀ a v, ∃ t ∈ b.vars a, EqClosure E t (p.root.close a v)) ∧
    (∀ i, ∃ t ∈ b.metas (M.get i), EqClosure E t (p.root.body i)) ∧
    (∃ k ∈ b.frames, EqClosure E k.toTerm p.context.toTerm)

theorem covers_all (b : Box P Γ s) (x : TermQ E Γ s) (h : b.Covers x)
    (p : Firing E P Γ s) (hp : p.source = x) :
    ∃ e ∈ b.all, Firing.project E e = p := by
  obtain ⟨r, rfl⟩ := Firing.project_surjective p
  obtain ⟨hv, hm, k, hk, ek⟩ := h r ((Firing.source_project _).symm.trans hp)
  obtain ⟨τ, hτ, eτ⟩ := valuations_cover E b.vars r.root.close hv
  obtain ⟨u, hu, eu⟩ := bodies_cover E b.metas r.root.body hm
  exact ⟨⟨⟨u, τ⟩, k⟩, List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr
    ⟨τ, hτ, List.mem_map.mpr ⟨k, hk, rfl⟩⟩⟩,
    (Firing.project_eq_iff _ _).mpr ⟨eu, eτ, ek⟩⟩

def find (b : Box P Γ s) (eq : Term S Γ s → Term S Γ s → Bool) (x : Term S Γ s) :
    List (Firing.Raw P Γ s) :=
  b.all.filter fun p => eq p.source x

theorem sound (b : Box P Γ s) {eq : Term S Γ s → Term S Γ s → Bool}
    (correct : ∀ t u, eq t u = true → EqClosure E t u)
    {x : Term S Γ s} {p : Firing.Raw P Γ s} (h : p ∈ b.find eq x) :
    (Firing.project E p).source = Quotient.mk _ x :=
  (Firing.source_project p).trans (Quotient.sound (correct _ _ (List.mem_filter.mp h).2))

theorem exact_iff (b : Box P Γ s) {eq : Term S Γ s → Term S Γ s → Bool}
    (correct : ∀ t u, eq t u = true ↔ EqClosure E t u)
    (x : Term S Γ s) (cover : b.Covers (Quotient.mk (eqSetoid E Γ s) x))
    (p : Firing E P Γ s) :
    (∃ e ∈ b.find eq x, Firing.project E e = p) ↔ p.source = Quotient.mk _ x := by
  constructor
  · rintro ⟨e, he, rfl⟩
    exact b.sound (fun t u => (correct t u).mp) he
  · intro hp
    obtain ⟨e, he, rfl⟩ := b.covers_all _ cover p hp
    exact ⟨e, List.mem_filter.mpr ⟨he, (correct _ _).mpr (Quotient.exact
      ((Firing.source_project _).symm.trans hp))⟩, rfl⟩

/-- Joint evaluation on the enumerated labels. No decidable equality on
functions, frames or quotient terms is required. -/
theorem reads_iff (b : Box P Γ s) {eq : Term S Γ s → Term S Γ s → Bool}
    (correct : ∀ t u, eq t u = true ↔ EqClosure E t u)
    (x : Term S Γ s) (cover : b.Covers (Quotient.mk (eqSetoid E Γ s) x))
    (test : Firing E P Γ s → Prop) (y : TermQ E Γ s) :
    Firing.Reads test (Quotient.mk _ x) y ↔
      ∃ e ∈ b.find eq x, test (Firing.project E e) ∧ Quotient.mk _ e.target = y := by
  constructor
  · rintro ⟨p, hp, ht, hu⟩
    obtain ⟨e, he, rfl⟩ := (b.exact_iff correct x cover p).mpr hp
    exact ⟨e, he, ht, (Firing.target_project e).symm.trans hu⟩
  · rintro ⟨e, he, ht, hu⟩
    exact ⟨_, b.sound (fun t u => (correct t u).mp) he, ht, (Firing.target_project e).trans hu⟩

end Box
end Candidates

end Mettapedia.OSLF.Binding.QuotientMatching

