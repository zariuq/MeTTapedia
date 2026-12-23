module

public import Mettapedia.Algorithms.WellFoundedServices.InertRecursor

/-!
# Transporting accessibility recursion through its graph

A caller that uses only the propositional unfolding equation need not
eliminate an accessibility proof into data. At each accessible point
the least relation closed under the recursion step has a unique value.
Choosing that value realizes the inert recursor. Its proof of agreement
with direct elimination needs no computation rule for the choice.

This realizes the change of recursion principle in ordinary Lean. It
does not identify the two judgmental equalities of the kernels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Accessibility

open Mettapedia.Order Mettapedia.Algorithms.WellFoundedServices

universe u v w

variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v} {D : α → Sort w}
  (F : ∀ x, (∀ y, r y x → C y) → C x)

def Closed (P : ∀ x, C x → Prop) : Prop :=
  ∀ x g, (∀ y h, P y (g y h)) → P x (F x g)

/-- The graph as an impredicative intersection of closed relations. -/
def Graph (x : α) (c : C x) : Prop :=
  ∀ P, Closed F P → P x c

variable {F} {x : α} {c : C x}

theorem Graph.step : Closed F (Graph F) :=
  fun x g prev P close => close x g fun y h => prev y h P close

theorem Graph.unfold (h : Graph F x c) :
    ∃ g, c = F x g ∧ ∀ y h, Graph F y (g y h) := by
  let P (x : α) (c : C x) :=
    Graph F x c ∧ ∃ g, c = F x g ∧ ∀ y h, Graph F y (g y h)
  have closed : Closed F P := by
    intro a g below
    have children := fun y h => (below y h).1
    exact ⟨step a g children,g,rfl,children⟩
  exact (h P closed).2

theorem Graph.accessible (h : Graph F x c) : AccCode r x :=
  h (fun x _ => AccCode r x) (fun _ _ children => AccCode.intro children)

/-- Only proposition-valued induction is needed for existence. -/
theorem total (F : ∀ x, (∀ y, r y x → C y) → C x) (q : AccCode r x) :
    Nonempty {c : C x // Graph F x c} := by
  apply q (fun a => Nonempty {v : C a // Graph F a v})
  intro a below
  let child := fun y h => Classical.choice (below y h)
  exact ⟨⟨F a (fun y h => (child y h).val),Graph.step a _ (fun y h => (child y h).property)⟩⟩

theorem domain_iff (F : ∀ x, (∀ y, r y x → C y) → C x) :
    (∃ c, Graph F x c) ↔ AccCode r x := by
  constructor
  · rintro ⟨_,h⟩
    exact h.accessible
  · intro q
    obtain ⟨c,h⟩ := Classical.choice (total F q)
    exact ⟨c,h⟩

theorem Graph.unique {c' : C x} (h : Graph F x c) (k : Graph F x c') : c = c' := by
  have q := h.accessible
  suffices ∀ a b, Graph F x a → Graph F x b → a = b from this c c' h k
  apply q (fun t => ∀ a b, Graph F t a → Graph F t b → a = b)
  intro t below a b ha hb
  obtain ⟨f,rfl,left⟩ := ha.unfold
  obtain ⟨g,rfl,right⟩ := hb.unfold
  exact congrArg (F t) (funext fun y => funext fun p => below y p _ _ (left y p) (right y p))

/-- The selected value is justified by its graph membership at the
point of use. No global well-foundedness premise is required. -/
noncomputable def value (F : ∀ x, (∀ y, r y x → C y) → C x) (q : AccCode r x) : C x :=
  (Classical.choice (total F q)).val

theorem member (F : ∀ x, (∀ y, r y x → C y) → C x) (q : AccCode r x) :
    Graph F x (value F q) :=
  (Classical.choice (total F q)).property

theorem evaluate (F : ∀ x, (∀ y, r y x → C y) → C x) (q : AccCode r x) :
    value F q = F x fun y h => value F (q.inv y h) :=
  (member F q).unique (Graph.step x _ fun y h => member F (q.inv y h))

noncomputable def byGraph (r : α → α → Prop) : InertRecursor.{u,v} r where
  recursor F _ q := value F q
  unfold F _ q := evaluate F q

theorem agree (F : ∀ x, (∀ y, r y x → C y) → C x) (q : AccCode r x) :
    (InertRecursor.ofAcc r).recursor F x q = value F q :=
  InertRecursor.rec_eq (InertRecursor.ofAcc r) (byGraph r) F q

/-- Transport may change the result type, provided it commutes with
one unfolding and keeps the local dependencies. -/
theorem Graph.map (G : ∀ x, (∀ y, r y x → D y) → D x) (φ : ∀ x, C x → D x)
    (commute : ∀ a g, φ a (F a g) = G a (fun y h => φ y (g y h)))
    (h : Graph F x c) : Graph G x (φ x c) := by
  apply h (fun x c => Graph G x (φ x c))
  intro a g lower
  rw [commute]
  exact Graph.step _ _ lower

theorem transport (G : ∀ x, (∀ y, r y x → D y) → D x) (φ : ∀ x, C x → D x)
    (commute : ∀ a g, φ a (F a g) = G a (fun y h => φ y (g y h)))
    (q : AccCode r x) :
    φ x ((InertRecursor.ofAcc r).recursor F x q) = value G q := by
  rw [agree]
  exact ((member F q).map G φ commute).unique (member G q)

/-- Replacing the least graph with all fixed points would lose this
boundary for recursive equations with arbitrary cyclic solutions. -/
theorem no_self_call (loop : r x x) : ¬ Graph F x c :=
  fun h => not_accCode_of_refl loop h.accessible

end Mettapedia.Languages.Lean.Spec.Revision.Accessibility
