module

public import Mettapedia.GSLT.Control.UniformDecision
public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mathlib.Data.Finset.Card

/-!
# The least number of additional questions for a decision

A base view is free. Further questions have unit cost. The decision
test can require a single policy to work on the entire reachable part
of a game. It can therefore impose a global progress condition. For
independently admissible actions it reduces to the common-action test.

The same account applies to histories. A question can return its
sequence of past readings. Minimality is among the supplied questions,
for the specified domain and decision test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.QuestionBasis

open Mettapedia.GSLT.Core.NonFactorization
open UniformDecision

variable {H V Q D A : Type*} [DecidableEq Q]
variable (base : H → V) (ask : Q → H → D)

def view (qs : Finset Q) (h : H) : V × (Q → Option D) :=
  (base h,fun q => if q ∈ qs then some (ask q h) else none)

theorem agree (qs : Finset Q) (x y : H) :
    view base ask qs x = view base ask qs y ↔
      base x = base y ∧ ∀ q ∈ qs, ask q x = ask q y := by
  constructor
  · intro eq
    refine ⟨congrArg Prod.fst eq,fun q inside => ?_⟩
    simpa [view,inside] using congrFun (congrArg Prod.snd eq) q
  · rintro ⟨h,all⟩
    refine Prod.ext h (funext fun q => ?_)
    by_cases inside : q ∈ qs <;> simp [view,inside,all]

variable (accept : (H → A) → Prop)

def Sufficient (qs : Finset Q) :=
  ∃ decide : H → A, accept decide ∧ ConstantOnFibers (view base ask qs) decide

theorem sufficient_iff_policy [Nonempty A] (qs : Finset Q) :
    Sufficient base ask accept qs ↔ ∃ p, accept (p ∘ view base ask qs) := by
  constructor
  · rintro ⟨d,h,c⟩
    obtain ⟨p,hp⟩ := (factors_iff_constantOnFibers_of_nonempty _ _).mpr c
    exact ⟨p,show accept (p ∘ view base ask qs) from (funext hp : p ∘ view base ask qs = d).symm ▸ h⟩
  · rintro ⟨p,h⟩
    exact ⟨_,h,fun _ _ same => congrArg p same⟩

theorem monotone : Monotone (Sufficient base ask accept) := by
  rintro I J sub ⟨p,ok,cp⟩
  refine ⟨p,ok,fun x y eq => cp x y ((agree ..).mpr ?_)⟩
  obtain ⟨same,all⟩ := (agree ..).mp eq
  exact ⟨same,fun q h => all q (sub h)⟩

def Minimum (available kept : Finset Q) :=
  kept ⊆ available ∧ Sufficient base ask accept kept ∧
  ∀ s ⊆ available, Sufficient base ask accept s → kept.card ≤ s.card

theorem exists_minimum {pool : Finset Q} (ok : Sufficient base ask accept pool) :
    ∃ qs, Minimum base ask accept pool qs := by
  classical
  have someCost : ∃ k, ∃ qs ⊆ pool, Sufficient base ask accept qs ∧ qs.card = k :=
    ⟨pool.card,pool,Finset.Subset.refl _,ok,rfl⟩
  obtain ⟨qs,sub,valid,cost⟩ := Nat.find_spec someCost
  refine ⟨qs,sub,valid,fun s included enough => ?_⟩
  rw [cost]
  exact Nat.find_min' someCost ⟨s,included,enough,rfl⟩

variable {base ask accept}

/-- Every successful implementation on a minimum view has a separating
pair for each question it kept. Which pair may depend on the policy. -/
theorem separates {pool qs : Finset Q} (best : Minimum base ask accept pool qs)
    {q : Q} (inside : q ∈ qs) {p : H → A} (valid : accept p)
    (visible : ConstantOnFibers (view base ask qs) p) :
    ∃ x y, view base ask (qs.erase q) x = view base ask (qs.erase q) y ∧
      ask q x ≠ ask q y ∧ p x ≠ p y := by
  have needed : ¬ConstantOnFibers (view base ask (qs.erase q)) p := by
    intro smaller
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem inside))
      (best.2.2 _ ((Finset.erase_subset _ _).trans best.1) ⟨p,valid,smaller⟩)
  unfold ConstantOnFibers at needed
  push Not at needed
  obtain ⟨x,y,same,diff⟩ := needed
  refine ⟨x,y,same,fun equal => diff (visible _ _ ?_),diff⟩
  obtain ⟨given,rest⟩ := (agree ..).mp same
  refine (agree ..).mpr ⟨given,fun t mem => ?_⟩
  by_cases h : t = q
  · exact h.symm ▸ equal
  · exact rest t (Finset.mem_erase.mpr ⟨h,mem⟩)

theorem independent (base : H → V) (ask : Q → H → D) (live : H → Prop)
    (allow : H → A → Prop) (qs : Finset Q) :
    Sufficient base ask (fun p => ∀ h, live h → ∃ a, p h = some a ∧ allow h a) qs ↔
      ∀ v, (∃ h, live h ∧ view base ask qs h = v) →
        ∃ a, Common live (view base ask qs) allow v a := by
  rw [sufficient_iff_policy,← UniformDecision.sufficient_iff]
  rfl

section Future
open TaskRelativeMemory

variable {Input Query : Type*} {Result : Query → Type*}
variable (step : H → Input → H) (observe : (q : Query) → H → Result q)

/-- A missing bit of a minimum predictive memory can be exposed by a
finite continuation and a final observation, even if the current
observations of the two states coincide. -/
theorem future_test {pool qs : Finset Q}
    (best : Minimum base ask (fun p => p = profile step observe) pool qs)
    {q : Q} (inside : q ∈ qs) :
    ∃ x y, view base ask (qs.erase q) x = view base ask (qs.erase q) y ∧
      ask q x ≠ ask q y ∧
      ∃ (word : List Input) (out : Query),
        observe out (word.foldl step x) ≠ observe out (word.foldl step y) := by
  obtain ⟨p,rfl,c⟩ := best.2.1
  obtain ⟨x,y,same,different,detect⟩ := separates best inside rfl c
  refine ⟨x,y,same,different,?_⟩
  by_contra! silent
  exact detect (funext fun w => funext (silent w))

end Future

end Mettapedia.GSLT.Control.QuestionBasis
