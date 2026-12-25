module

public import Mettapedia.Logic.LP.FiniteClauseModels

/-!
# Branch covers

A finished splitting run reads a disjunctive problem as a finite set of branches. Two statements must be
kept apart:

* one branch gives a model: a model of a branch is a model of the problem (when each branch contains or
  implies the problem's clauses; see `NonUnitAVATAR.avatar_branch_model_sound`);
* an answer about all models needs a cover: every model of the problem satisfies some branch. Then a query
  true in every model of every branch is true in every model of the problem (`cover_entails`), and a
  refuted branch can be dropped from the cover (`cover_drop`).

A cover comes from splitting a clause into components without shared variables: a model of
`C₁ ∨ C₂` then satisfies `∀ C₁` or `∀ C₂` (`split_of_disjoint`). With a shared variable this fails
(`split_shared_fails`): `p(x) ∨ ¬ p(x)` holds everywhere, while neither `∀ x, p(x)` nor `∀ x, ¬ p(x)` need.
`split_of_disjoint_clause` is the statement for the clauses of the LP library.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

/-! ## Splitting, abstractly -/

section Abstract

variable {V D L : Type*} (TrueAt : (V → D) → L → Prop) (supp : L → V → Prop)

/-- Truth of a literal depends only on the values of its variables. -/
def Local : Prop :=
  ∀ l (ρ ρ' : V → D), (∀ x, supp l x → ρ x = ρ' x) → (TrueAt ρ l ↔ TrueAt ρ' l)

/-- A clause holds for every assignment. -/
def Sat (c : List L) : Prop := ∀ ρ : V → D, ∃ l ∈ c, TrueAt ρ l

/-- Components without shared variables: a model of the clause is a model of one component. -/
theorem split_of_disjoint (hloc : Local TrueAt supp) (c₁ c₂ : List L)
    (hdisj : ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, ∀ x, supp l₁ x → ¬ supp l₂ x)
    (h : Sat TrueAt (c₁ ++ c₂)) : Sat TrueAt c₁ ∨ Sat TrueAt c₂ := by
  classical
  by_contra hn
  obtain ⟨h1, h2⟩ := not_or.mp hn
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : V → D, ∀ l ∈ c₁, ¬ TrueAt ρ₁ l := by
    by_contra hc
    exact h1 fun ρ => by
      by_contra hr
      exact hc ⟨ρ, fun l hl ht => hr ⟨l, hl, ht⟩⟩
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : V → D, ∀ l ∈ c₂, ¬ TrueAt ρ₂ l := by
    by_contra hc
    exact h2 fun ρ => by
      by_contra hr
      exact hc ⟨ρ, fun l hl ht => hr ⟨l, hl, ht⟩⟩
  let S₁ : V → Prop := fun x => ∃ l ∈ c₁, supp l x
  let ρ : V → D := fun x => if S₁ x then ρ₁ x else ρ₂ x
  obtain ⟨l, hl, ht⟩ := h ρ
  rcases List.mem_append.mp hl with hl1 | hl2
  · refine hρ₁ l hl1 ((hloc l ρ ρ₁ fun x hx => ?_).mp ht)
    exact ite_eq_left (⟨l, hl1, hx⟩ : S₁ x)
  · refine hρ₂ l hl2 ((hloc l ρ ρ₂ fun x hx => ?_).mp ht)
    have hn : ¬ S₁ x := fun ⟨l', hl', hx'⟩ => hdisj l' hl' l hl2 x hx' hx
    exact ite_eq_right hn

/-- The converse direction needs nothing: a component that always holds makes the clause hold. -/
theorem sat_of_left {c₁ c₂ : List L} (h : Sat TrueAt c₁) : Sat TrueAt (c₁ ++ c₂) :=
  fun ρ => by
    obtain ⟨l, hl, ht⟩ := h ρ
    exact ⟨l, List.mem_append_left _ hl, ht⟩

theorem sat_of_right {c₁ c₂ : List L} (h : Sat TrueAt c₂) : Sat TrueAt (c₁ ++ c₂) :=
  fun ρ => by
    obtain ⟨l, hl, ht⟩ := h ρ
    exact ⟨l, List.mem_append_right _ hl, ht⟩

end Abstract

/-- With a shared variable the split fails: `p(x) ∨ ¬ p(x)` over `Bool`, with `p` the identity. -/
theorem split_shared_fails :
    ∃ (TrueAt : (Unit → Bool) → Bool → Prop) (c₁ c₂ : List Bool),
      Sat TrueAt (c₁ ++ c₂) ∧ ¬ Sat TrueAt c₁ ∧ ¬ Sat TrueAt c₂ := by
  refine ⟨fun ρ l => ρ () = l, [true], [false], ?_, ?_, ?_⟩
  · intro ρ
    cases h : ρ () with
    | false => exact ⟨false, by simp, h⟩
    | true => exact ⟨true, by simp, h⟩
  · intro h
    obtain ⟨l, hl, ht⟩ := h fun _ => false
    simp only [List.mem_singleton] at hl
    subst hl
    exact Bool.false_ne_true ht
  · intro h
    obtain ⟨l, hl, ht⟩ := h fun _ => true
    simp only [List.mem_singleton] at hl
    subst hl
    exact absurd ht (by decide)

/-! ## Covers -/

section Covers

variable {M : Type*}

/-- A query true in every model of every branch of a cover is true in every model of the problem. -/
theorem cover_entails (models : M → Prop) (branches : List (M → Prop))
    (hcover : ∀ m, models m → ∃ b ∈ branches, b m) (φ : M → Prop)
    (hb : ∀ b ∈ branches, ∀ m, b m → φ m) : ∀ m, models m → φ m := by
  intro m hm
  obtain ⟨b, hb', hbm⟩ := hcover m hm
  exact hb b hb' m hbm

/-- A branch without models can be dropped from a cover. -/
theorem cover_drop (models : M → Prop) (b : M → Prop) (rest : List (M → Prop))
    (hcover : ∀ m, models m → ∃ c ∈ b :: rest, c m) (hb : ∀ m, ¬ b m) :
    ∀ m, models m → ∃ c ∈ rest, c m := by
  intro m hm
  obtain ⟨c, hc, hcm⟩ := hcover m hm
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact (hb m hcm).elim
  · exact ⟨c, hc', hcm⟩

/-- Each branch of a cover satisfied by some model contributes a model of the problem when the branch
implies the problem. -/
theorem branch_model (models b : M → Prop) (hsound : ∀ m, b m → models m) {m : M} (h : b m) : models m :=
  hsound m h

end Covers

/-! ## Clauses of the LP library -/

section LP

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.ClauseModels

variable {σ : LPSignature}

/-- `x` occurs in a term. -/
def Term.Occurs : Term σ → σ.vars → Prop
  | .var y, x => y = x
  | .const _, _ => False
  | .app _ ts, x => ∃ i, Term.Occurs (ts i) x

/-- `x` occurs in a test. -/
def Test.Occurs : Test σ → σ.vars → Prop
  | .inl a, x => ∃ i, Term.Occurs (a.args i) x
  | .inr (s, t), x => Term.Occurs s x ∨ Term.Occurs t x

/-- `x` occurs in a literal. -/
def Lit.Occurs : Lit (Test σ) → σ.vars → Prop
  | .pos p, x => Test.Occurs p x
  | .neg p, x => Test.Occurs p x

variable {D : Type*} [(language σ).Structure D]

theorem realizeTerm_congr (t : Term σ) (ρ ρ' : σ.vars → D) (h : ∀ x, Term.Occurs t x → ρ x = ρ' x) :
    realizeTerm ρ t = realizeTerm ρ' t := by
  induction t with
  | var y => exact h y rfl
  | const c => rfl
  | app f ts ih =>
    simp only [realizeTerm]
    congr 1
    funext i
    exact ih i fun x hx => h x ⟨i, hx⟩

theorem holds_congr (p : Test σ) (ρ ρ' : σ.vars → D) (h : ∀ x, Test.Occurs p x → ρ x = ρ' x) :
    Holds ρ p ↔ Holds ρ' p := by
  rcases p with a | ⟨s, t⟩
  · simp only [Holds, realizeAtom]
    have : (fun i => realizeTerm ρ (a.args i)) = fun i => realizeTerm ρ' (a.args i) :=
      funext fun i => realizeTerm_congr _ ρ ρ' fun x hx => h x ⟨i, hx⟩
    rw [this]
  · simp only [Holds]
    rw [realizeTerm_congr s ρ ρ' fun x hx => h x (Or.inl hx),
      realizeTerm_congr t ρ ρ' fun x hx => h x (Or.inr hx)]

theorem trueAt_local : Local (D := D) (TrueAt (σ := σ)) Lit.Occurs := by
  intro l ρ ρ' h
  rcases l with p | p
  · exact holds_congr p ρ ρ' h
  · exact not_congr (holds_congr p ρ ρ' h)

/-- Splitting a clause of the LP library into components without shared variables. -/
theorem split_of_disjoint_clause (c₁ c₂ : List (Lit (Test σ)))
    (hdisj : ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, ∀ x, Lit.Occurs l₁ x → ¬ Lit.Occurs l₂ x)
    (h : Models [c₁ ++ c₂] D) : Models [c₁] D ∨ Models [c₂] D := by
  have hs : Sat (D := D) TrueAt (c₁ ++ c₂) := h _ (List.mem_singleton_self _)
  rcases split_of_disjoint (TrueAt (σ := σ)) Lit.Occurs trueAt_local c₁ c₂ hdisj hs with h1 | h2
  · exact Or.inl fun c hc => by
      simp only [List.mem_singleton] at hc
      exact hc ▸ h1
  · exact Or.inr fun c hc => by
      simp only [List.mem_singleton] at hc
      exact hc ▸ h2

end LP

end Mettapedia.Logic.SaturatedModels.SaturationReadout
