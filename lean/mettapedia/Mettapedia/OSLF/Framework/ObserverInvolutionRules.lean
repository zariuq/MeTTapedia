module

public import Mettapedia.OSLF.Framework.ObserverInvolutionSubstitution

/-!
# When the normal representative suffices for directed firings

With no directed rule for F, any firing must start at another head. To
use just the normal source, it is necessary and sufficient that
normalizing all the children of a redex retain its output class. This
holds for scoped rule schemes with a rigid F-free left template and a
guard invariant under conversion of the assignment. The contractum can
use F or repeat captured terms without breaking the theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Unary

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts

variable {f c : String} {p q t : Pattern} {xs ys : List Pattern}

open ContextSubstitution Substitution

variable {σ τ : Assignment}

variable {R : Pattern → Pattern → Prop}

def Modulo (f : String) (R : Pattern → Pattern → Prop) (p q : Pattern) : Prop :=
  ∃ x y, (theory f).r p x ∧ R x y ∧ (theory f).r y q

def Inert (f : String) (R : Pattern → Pattern → Prop) : Prop :=
  ∀ p q, ¬ R (wrap f p) q

def Stable (f : String) (R : Pattern → Pattern → Prop) : Prop :=
  ∀ p q, R p q → ∃ z, R (shallow f p) z ∧ (theory f).r z q

theorem presentations_suffice (stable : Stable f R) :
    Modulo f R p q ↔ ∃ x ∈ presentations f p, ∃ y, R x y ∧ normal f y = normal f q := by
  constructor
  · rintro ⟨x,y,h,r,e⟩
    obtain ⟨z,s,d⟩ := stable x y r
    exact ⟨_,covered h,z,s,(sound d).trans (sound e)⟩
  · rintro ⟨x,seen,y,r,h⟩
    exact ⟨_,_,presented seen,r,equivalent_iff.mpr h⟩

theorem Inert.plain (inert : Inert f R) (step : R p q) : argument f p = none := by
  cases h : argument f p with
  | none => rfl
  | some t =>
    rw [argument_iff.mp h] at step
    exact (inert _ _ step).elim

theorem normal_suffices_iff (inert : Inert f R) :
    (∀ p q, Modulo f R p q ↔ ∃ y, R (normal f p) y ∧ normal f y = normal f q) ↔
      Stable f R := by
  constructor
  · intro test p q h
    obtain ⟨y,step,e⟩ := (test p q).mp ⟨_,_,(theory f).refl _,h,(theory f).refl _⟩
    rw [shallow_plain (inert.plain h)]
    exact ⟨y,step,equivalent_iff.mpr e⟩
  · intro stable p q
    rw [presentations_suffice stable]
    constructor
    · rintro ⟨x,seen,y,step,e⟩
      rcases mem_presentations.mp seen with rfl|rfl
      · exact ⟨y,step,e⟩
      · exact (inert _ _ step).elim
    · rintro ⟨y,step,e⟩
      exact ⟨_,mem_presentations.mpr (.inl rfl),y,step,e⟩

/-- A scoped scheme uses ambient de Bruijn slots as variables. The
ambient substitution fixes locally bound slots and weakens its images
under the binders it traverses. -/
structure Rule where
  left : Pattern
  right : Pattern
  guard : Assignment → Prop

structure Independent (f : String) (r : Rule) : Prop where
  rigid : ∀ i, r.left ≠ .bvar i
  absent : Avoids f r.left
  preserve : ∀ σ τ : Assignment, (∀ i, (theory f).r (σ i) (τ i)) → r.guard σ → r.guard τ

def Fires (rules : Set Rule) (p q : Pattern) : Prop :=
  ∃ r ∈ rules, ∃ σ, r.guard σ ∧ p = substitute σ r.left ∧ q = substitute σ r.right

theorem no_wrapper_instance (absent : Avoids f p) (rigid : ∀ i, p ≠ .bvar i) (σ : Assignment) :
    substitute σ p ≠ wrap f q := by
  intro e
  cases p with
  | bvar => exact rigid _ rfl
  | apply c xs =>
    obtain rfl := (Pattern.apply.inj e).1
    exact absent _ (root _) _ rfl
  | _ => cases e

theorem independently_inert {rules : Set Rule} (ok : ∀ r ∈ rules, Independent f r) :
    Inert f (Fires rules) := by
  rintro p q ⟨r,m,σ,_,e,_⟩
  exact no_wrapper_instance (ok r m).absent (ok r m).rigid σ e.symm

theorem independently_stable {rules : Set Rule} (ok : ∀ r ∈ rules, Independent f r) :
    Stable f (Fires rules) := by
  intro p q fires
  rw [shallow_plain ((independently_inert ok).plain fires)]
  obtain ⟨r,m,σ,guard,rfl,rfl⟩ := fires
  let τ := normal f ∘ σ
  have eq (i : ℕ) : (theory f).r (σ i) (τ i) := to_normal _ _
  exact ⟨substitute τ r.right,⟨r,m,τ,(ok r m).preserve σ τ eq guard,
    (ok r m).absent.normal_instance σ,rfl⟩, (theory f).symm (images r.right eq)⟩

theorem firing_iff {rules : Set Rule} (ok : ∀ r ∈ rules, Independent f r) :
    Modulo f (Fires rules) p q ↔
      ∃ y, Fires rules (normal f p) y ∧ normal f y = normal f q :=
  (normal_suffices_iff (independently_inert ok)).mpr (independently_stable ok) p q

/-- This conclusion bounds the number of immediate result classes if
the ordinary rule relation itself enumerates finitely many results. -/
theorem finite_results (inert : Inert f R) (stable : Stable f R)
    (results : Pattern → List Pattern) (spec : ∀ p q, q ∈ results p ↔ R p q) :
    normal f q ∈ (results (normal f p)).map (normal f) ↔ Modulo f R p q := by
  rw [List.mem_map,(normal_suffices_iff inert).mpr stable]
  exact exists_congr fun y => and_congr_left' (spec _ y)

end Mettapedia.OSLF.Framework.ObserverExtension.Unary

