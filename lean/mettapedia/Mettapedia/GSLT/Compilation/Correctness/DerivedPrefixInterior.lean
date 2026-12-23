module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTests

/-!
# The largest realizable part of a proposed relation

Starting from an arbitrary policy on checked proof pairs, retain every
pair that can be segmented without violating the policy at any prefix.
This construction is monotone and idempotent. On a decidable policy
it computes all admissible segmentations for the submitted pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R S : History A → History B → Prop)

def interior (f : State A → State B) : Arrow ⟨A⟩ ⟨B⟩ :=
  controllers f (family R f)

theorem interior_iff (p : History A) (q : History B) :
    (interior R f).carries p q ↔
      ∃ rs : List (Row f), Licensed R rs ∧ Segments p q rs := by
  constructor
  · rintro ⟨_,⟨plan,ok,rfl⟩,hit⟩
    obtain ⟨rs,short,eq⟩ := (plays ..).mp hit
    exact ⟨rs,fun us h => ok us (h.trans short),eq⟩
  · rintro ⟨rs,ok,eq⟩
    exact ⟨player rs,⟨rs,ok,rfl⟩,(plays ..).mpr ⟨rs,⟨[],List.append_nil _⟩,eq⟩⟩

theorem included {p : History A} {q : History B}
    (h : (interior R f).carries p q) : R p q := by
  obtain ⟨rs,ok,eq⟩ := (interior_iff ..).mp h
  exact ok rs ⟨[],List.append_nil _⟩ p q eq

theorem greatest (a : Arrow ⟨A⟩ ⟨B⟩) (within : ∀ p q, a.carries p q → R p q)
    {p : History A} {q : History B} (h : a.carries p q) :
    (interior R a.term).carries p q := by
  obtain ⟨rs,ok,eq⟩ := every a p q h
  exact (interior_iff ..).mpr ⟨rs,fun us pre u v matchAt => within u v (ok us pre u v matchAt),eq⟩

theorem monotone (h : ∀ p q, R p q → S p q) (f : State A → State B) (p : History A) (q : History B)
    (yes : (interior R f).carries p q) : (interior S f).carries p q :=
  greatest S (interior R f) (fun u v ok => h u v (included R ok)) yes

theorem retained (a : Arrow ⟨A⟩ ⟨B⟩) : interior a.carries a.term = a := by
  refine Arrow.ext rfl ?_
  funext p q
  exact propext ⟨included a.carries, greatest a.carries a (fun _ _ => id)⟩

theorem idempotent (f : State A → State B) :
    interior (interior R f).carries f = interior R f :=
  retained _

theorem exact_iff (f : State A → State B) :
    (interior R f).carries = R ↔ Segmented R f := by
  constructor
  · intro h
    have proof := every (interior R f)
    rw [h] at proof
    exact proof
  · intro ok
    funext p q
    exact propext ⟨included R,fun h => (interior_iff ..).mpr (ok p q h)⟩

theorem effective (T : History A → History B → Bool) (p : History A) (q : History B) :
    (interior (fun x y => T x y = true) f).carries p q ↔
      ∃ plan, plan ∈ accepted T f p q := by
  simp only [interior_iff,accepted_iff,and_comm]

/-- Independently licensing each stage can only reduce the set
obtainable by licensing the composite policy as a whole. -/
theorem composable (T : History B → History C → Prop)
    (f : State A → State B) (g : State B → State C)
    (p : History A) (r : History C)
    (h : (compose (interior R f) (interior T g)).carries p r) :
    (interior (fun x z => ∃ y, R x y ∧ T y z) (g ∘ f)).carries p r := by
  refine greatest _ (compose (interior R f) (interior T g)) ?_ h
  rintro x z ⟨y,a,b⟩
  exact ⟨y,included R a,included T b⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
