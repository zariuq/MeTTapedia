module

public import Mettapedia.OSLF.Syntax.QuotientCandidates
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.List.Nodup

/-!
# Counting observed firings

If each input list is duplicate free modulo equations, the product search
lists each label exactly once. Applying an instrument and counting hits then
computes the cardinality of its semantic fibre. Different labels may produce
the same residual.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.QuotientMatching

open BindingSubstitutionAlgebra BindingEquationQuotientSubstitution

variable {S : Signature} {M K : List (MetaArity S)}
  {Γ Δ Θ : Ctx S} {s b : S.Srt}
  {P : UnpositionedRewrite (withMetas S M)} {E : List (EqAxiom S K)}

namespace Candidates

theorem distinct_product {α β γ : Type} {R : α → α → Prop} {S : β → β → Prop}
    {T : γ → γ → Prop} {xs : List α} {ys : List β} {f : α → β → γ}
    (hx : xs.Pairwise fun x y => ¬ R x y) (hy : ys.Pairwise fun x y => ¬ S x y)
    (split : ∀ x y x' y', T (f x y) (f x' y') → R x x' ∧ S y y') :
    (xs.flatMap fun x => ys.map (f x)).Pairwise fun p q => ¬ T p q := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.pairwise_map.mpr (hy.imp fun h e => h (split _ _ _ _ e).2)
  · apply hx.imp
    intro x x' h d hd d' hd' e
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hd
    obtain ⟨y', _, rfl⟩ := List.mem_map.mp hd'
    exact h (split _ _ _ _ e).1

theorem distinct_valuations (E : List (EqAxiom S K))
    (xs : (a : S.Srt) → List (Term S Γ a))
    (h : ∀ a, (xs a).Pairwise fun x y => ¬ EqClosure E x y) (Δ : Ctx S) :
    (valuations xs Δ).Pairwise fun σ τ => ¬ ∀ a v, EqClosure E (σ a v) (τ a v) := by
  induction Δ with
  | nil => exact List.pairwise_singleton _ _
  | cons a Δ ih =>
    rw [valuations]
    exact distinct_product (h a) ih fun _ _ _ _ eq =>
      ⟨eq _ .zero, fun _ v => eq _ (.succ v)⟩

theorem distinct_bodies (E : List (EqAxiom S K))
    (xs : (d : MetaArity S) → List (Term S (d.1 ++ Γ) d.2))
    (h : ∀ d, (xs d).Pairwise fun x y => ¬ EqClosure E x y) (M : List (MetaArity S)) :
    (bodies xs M).Pairwise fun p q => ¬ ∀ i, EqClosure E (p i) (q i) := by
  induction M with
  | nil => exact List.pairwise_singleton _ _
  | cons d M ih =>
    rw [bodies]
    exact distinct_product (h d) ih fun _ _ _ _ eq =>
      ⟨eq ⟨0, by simp⟩, fun i => eq i.succ⟩

namespace Box

structure Distinct (E : List (EqAxiom S K)) (b : Box P Γ s) : Prop where
  vars : ∀ a, (b.vars a).Pairwise fun x y => ¬ EqClosure E x y
  metas : ∀ d, (b.metas d).Pairwise fun x y => ¬ EqClosure E x y
  frames : b.frames.Pairwise fun x y => ¬ EqClosure E x.toTerm y.toTerm

theorem distinct (b : Box P Γ s) (h : b.Distinct E) :
    b.all.Pairwise fun p q => ¬ Firing.project E p = Firing.project E q := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    apply distinct_product (distinct_valuations E b.vars h.vars P.ctx) h.frames
    exact fun _ _ _ _ e => ((Firing.project_eq_iff _ _).mp e).2
  · apply (distinct_bodies E b.metas h.metas M).imp
    intro u v hne p hp q hq e
    obtain ⟨σ, _, hσ⟩ := List.mem_flatMap.mp hp
    obtain ⟨τ, _, hτ⟩ := List.mem_flatMap.mp hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hσ
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hτ
    exact hne ((Firing.project_eq_iff _ _).mp e).1

/-- Distinct labels in the filtered answer list. -/
theorem nodup (b : Box P Γ s) (h : b.Distinct E)
    (eq : Term S Γ s → Term S Γ s → Bool) (x : Term S Γ s) :
    ((b.find eq x).map (Firing.project E)).Nodup :=
  List.pairwise_map.mpr ((b.distinct h).filter _)

end Box

/-- A list enumerating precisely a predicate without repetitions gives its
cardinality, whether or not its ambient type is finite. -/
theorem length_eq_card {α : Type*} (p : α → Prop) (xs : List α) (h : xs.Nodup)
    (hp : ∀ a, a ∈ xs ↔ p a) :
    xs.length = Nat.card {a // p a} := by
  let f : Fin xs.length → {a // p a} :=
    fun i => ⟨xs.get i, (hp _).mp (List.get_mem _ _)⟩
  have bi : Function.Bijective f := by
    constructor
    · exact fun _ _ e => List.nodup_iff_injective_get.mp h (congrArg Subtype.val e)
    · rintro ⟨a, ha⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hp a).mpr ha)
      exact ⟨i, Subtype.ext hi⟩
  exact (Nat.card_fin xs.length).symm.trans (Nat.card_congr (Equiv.ofBijective f bi))

theorem Box.count_exact (b : Box P Γ s) (d : b.Distinct E)
    {eq : Term S Γ s → Term S Γ s → Bool}
    (correct : ∀ t u, eq t u = true ↔ EqClosure E t u)
    (x : Term S Γ s) (cover : b.Covers (Quotient.mk (eqSetoid E Γ s) x))
    {test : Firing E P Γ s → Prop} {check : Firing.Raw P Γ s → Bool}
    (valid : ∀ p, check p = true ↔ test (Firing.project E p)) :
    ((b.find eq x).filter check).length =
      Nat.card {p : Firing E P Γ s // p.source = Quotient.mk _ x ∧ test p} := by
  have h : (((b.find eq x).filter check).map (Firing.project E)).Nodup :=
    List.pairwise_map.mpr (((b.distinct d).filter _).filter _)
  rw [← List.length_map (f := Firing.project E)]
  apply length_eq_card _ _ h
  intro p
  rw [List.mem_map, ← b.exact_iff correct x cover p]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨he, ht⟩ := List.mem_filter.mp he
    exact ⟨⟨e, he, rfl⟩, (valid e).mp ht⟩
  · rintro ⟨⟨e, he, rfl⟩, ht⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, (valid e).mpr ht⟩, rfl⟩

end Candidates

end Mettapedia.OSLF.Binding.QuotientMatching

