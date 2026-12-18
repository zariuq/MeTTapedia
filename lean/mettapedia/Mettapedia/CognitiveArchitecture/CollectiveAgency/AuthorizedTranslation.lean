module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.TeamInformation
public import Mettapedia.GSLT.Dynamics.LiveRoutes
public import Mettapedia.Logic.Metaphysics.ObservableContinuations

/-!
# Translating with pooled information but separate authority

Which communication suffices for choosing an approved path? Reports
are shared, permissions are not. One criterion uses the intersection of
available premises on each report class; another gives an actual finite
dialogue when a compact team report presents exactly these classes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedTranslation

open Mettapedia.Cybernetics
open Mettapedia.GSLT.Dynamics.LiveRoutes
open Mettapedia.Logic.TheoryModel.LiveSupports
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.GSLT.Causality.HistoryPolicy
open TeamInformation

section

variable {I P W Agents : Type} {V : I → Type} {Report : Agents → Type}
  [DecidableEq P]
  (N : Network V P) (a b : Sigma V) (stock : W → Set P)
  (views : ∀ i, Observer W (Report i)) (team : Set Agents)

def justified (w : W) (p : N.Path a b) := N.Traversable (stock w) p

def cell (x : W) := {y | (pool views team).observe y = (pool views team).observe x}

theorem can_choose_iff :
    possible (pool views team) (justified N a b stock) ↔
      ∀ x, ∃ p : N.Path a b, (N.uses p : Set P) ⊆ core (stock '' cell views team x) := by
  refine (decision_exists_iff (pool views team).observe _).trans ?_
  constructor
  · intro choose x
    obtain ⟨p,h⟩ := choose _ ⟨x,rfl⟩
    refine ⟨p,fun token used _ hw => ?_⟩
    obtain ⟨y,e,rfl⟩ := hw
    exact (N.traversal (stock y) p).mp (h y e) used
  · rintro solve _ ⟨x,rfl⟩
    obtain ⟨p,h⟩ := solve x
    exact ⟨p,fun y e => (N.traversal (stock y) p).mpr fun _ hp => h hp _ ⟨y,e,rfl⟩⟩

theorem finite_dialogue [TopologicalSpace W] [CompactSpace W] [Nonempty (N.Path a b)]
    (m : W → ℕ → Bool) (hm : Continuous m)
    (reports : ∀ x y, m x = m y ↔
      (pool views team).observe x = (pool views team).observe y)
    (visible : ∀ t, IsOpen {w | t ∈ stock w}) :
    (∃ d : DecisionTree (N.Path a b), ∀ x, justified N a b stock x (d.run (m x))) ↔
      possible (pool views team) (justified N a b stock) := by
  rw [can_choose_iff]
  simp only [justified, Network.traversal, Reconstruction.policy_iff m stock N.uses hm visible,
    cell, reports]

omit [DecidableEq P] in
/-- A missing grant in even a single possible world cannot be repaired
by a larger coalition. -/
theorem cannot_authorize (w : W) (impossible : ∀ p : N.Path a b, ¬ N.Traversable (stock w) p) :
    ¬ possible (pool views team) (justified N a b stock) := by
  rintro ⟨policy,works⟩
  exact impossible _ (works w)

end

namespace Pair

open Mettapedia.GSLT.Dynamics.LiveRoutes.Controls

abbrev W := Bool × Bool

def key (w : W) : ℕ := if w.1 = w.2 then 1 else 2
def stock (w : W) : Set ℕ := {key w}
def sensor (i : Bool) : Observer W Bool := ⟨fun w => if i then w.1 else w.2⟩

abbrev Task := justified (W := W) net (point false) (point true)

theorem together :
    possible (pool (V := fun _ => Bool) sensor Set.univ) (Task stock) := by
  apply (decision_exists_iff _ _).mpr
  rintro _ ⟨w,rfl⟩
  refine ⟨receipt (key w),fun z e => ?_⟩
  have first := (pooled_eq ..).mp e true (Set.mem_univ _)
  have last := (pooled_eq ..).mp e false (Set.mem_univ _)
  have eq : z = w := Prod.ext first last
  subst z
  rw [Task, justified, Network.traversal, dependencies, Finset.coe_singleton]
  exact Set.Subset.rfl

theorem alone (i : Bool) :
    ¬ possible (pool (V := fun _ => Bool) sensor {i}) (Task stock) := by
  intro can
  let w : W := (false,false)
  let z : W := (!i,i)
  obtain ⟨p,h⟩ := (can_choose_iff ..).mp can w
  have same : z ∈ cell (Report := fun _ => Bool) sensor {i} w := by
    apply (pooled_eq ..).mpr
    rintro j (rfl : j = i)
    cases j <;> rfl
  have present : (net.uses p).Nonempty := by
    cases p with
    | cons e rest =>
      rw [Network.uses]
      exact ⟨version e.1, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  obtain ⟨v,hv⟩ := present
  have left : v = 1 := h hv _ ⟨w,rfl,rfl⟩
  have right : v = key z := h hv _ ⟨z,same,rfl⟩
  cases i <;> simp [key,z,left] at right

end Pair
end Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedTranslation
