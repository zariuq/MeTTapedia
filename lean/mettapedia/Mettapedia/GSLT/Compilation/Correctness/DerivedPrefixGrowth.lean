module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixCost

/-!
# Finite support in growing tables of permissions

The controlling policy can be presented gradually. Even when some
finite tables are unrealizable as a whole, the permitted part of the
union is obtained by taking the union of the realizable parts. This
uses growth of permissions at fixed source and target languages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Growth

universe u

variable {I : Type u} [Nonempty I]
  (D : I → History A → History B → Prop)

def Together : Prop :=
  ∀ i j, ∃ k, (∀ p q, D i p q → D k p q) ∧ (∀ p q, D j p q → D k p q)

def limit (p : History A) (q : History B) := ∃ i, D i p q

theorem finite (directed : Together D) (t : Table A B) :
    (∀ p q, (p,q) ∈ t → limit D p q) ↔ ∃ i, ∀ p q, (p,q) ∈ t → D i p q := by
  constructor
  · intro whole
    induction t with
    | nil =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨i,by simp⟩
    | cons h t ih =>
      rcases h with ⟨p,q⟩
      obtain ⟨i,ok⟩ := whole p q List.mem_cons_self
      obtain ⟨j,all⟩ := ih (fun x y m => whole x y (List.mem_cons_of_mem _ m))
      obtain ⟨k,left,right⟩ := directed i j
      refine ⟨k,?_⟩
      intro x y member
      rcases List.mem_cons.mp member with same | tail
      · cases same
        exact left _ _ ok
      · exact right x y (all _ _ tail)
  · rintro ⟨i,all⟩ p q m
    exact ⟨i,all p q m⟩

theorem continuous (directed : Together D) (f : State A → State B)
    (p : History A) (q : History B) :
    (interior (limit D) f).carries p q ↔ ∃ i, (interior (D i) f).carries p q := by
  constructor
  · intro h
    obtain ⟨t,passes,member,small,covers⟩ := (compact ..).mp h
    obtain ⟨i,inStage⟩ := (finite D directed t).mp covers
    exact ⟨i,(compact ..).mpr ⟨t,passes,member,small,inStage⟩⟩
  · rintro ⟨i,h⟩
    exact monotone _ _ (fun _ _ yes => ⟨i,yes⟩) f p q h

variable (ts : ℕ → Table A B)
  (grows : ∀ {i j : ℕ}, i ≤ j → ∀ p q, (p,q) ∈ ts i → (p,q) ∈ ts j)

def shown (i : ℕ) (p : History A) (q : History B) := lookup (ts i) p q = true

include grows in
theorem directed : Together (shown ts) := by
  intro i j
  refine ⟨max i j,?_,?_⟩ <;> intro p q h <;> apply (lookup_iff ..).mpr
  · exact grows (le_max_left ..) _ _ ((lookup_iff ..).mp h)
  · exact grows (le_max_right ..) _ _ ((lookup_iff ..).mp h)

include grows in
theorem persistent {i j : ℕ} (le : i ≤ j) (rs : List (Row f))
    (ok : Licensed (shown ts i) rs) : Licensed (shown ts j) rs := by
  intro us pre p q cuts
  exact (lookup_iff ..).mpr (grows le p q ((lookup_iff ..).mp (ok us pre p q cuts)))

include grows in
/-- A fixed segmentation, including its origin cuts, works at every
later stage. A different valid plan need not replace it. -/
theorem eventual (f : State A → State B) (p : History A) (q : History B) :
    (interior (limit (shown ts)) f).carries p q ↔
      ∃ i, ∃ rs : List (Row f), ∀ j ≥ i, rs ∈ accepted (lookup (ts j)) f p q := by
  rw [continuous _ (directed ts grows)]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨rs,ok,seg⟩ := (interior_iff ..).mp h
    exact ⟨i,rs,fun j le => (accepted_iff ..).mpr ⟨seg,persistent ts grows le rs ok⟩⟩
  · rintro ⟨i,rs,h⟩
    exact ⟨i,(effective ..).mpr ⟨rs,h i le_rfl⟩⟩

theorem at_limit {L M : Language} (t : ℕ → Table L.stage M.stage)
    (growth : ∀ {i j : ℕ}, i ≤ j → ∀ p q, (p,q) ∈ t i → (p,q) ∈ t j)
    (a : Arrow L M) (presented : ∀ p q, a.carries p q ↔ ∃ i, (p,q) ∈ t i)
    (p : History L.stage) (q : History M.stage) :
    a.carries p q ↔ ∃ i, ∃ rs : List (Row a.term), ∀ j ≥ i, rs ∈ accepted (lookup (t j)) a.term p q := by
  have eq : limit (shown t) = a.carries := by
    funext x y
    simp only [limit,shown,lookup_iff]
    exact propext (presented x y).symm
  have step := eventual t growth a.term p q
  rw [eq,(exact_iff ..).mpr (every a)] at step
  exact step

end Growth

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
