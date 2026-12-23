module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockAlternatives
public import Mathlib.Logic.Equiv.Basic

/-!
# Coordinated exchanges of proof occurrences

An involution may change a checked event to another checked event
with the same start and finish. One action on a path exchanges every
event consistently. Offering both this action and the identity gives
an idempotent relation. It does not permit independently changing any
subset of repeated occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

/-- Reversible exchange of labels within each fibre of the endpoint map. -/
structure Rule (A : Stage) where
  flip : Firing A → Firing A
  twice : Function.Involutive flip
  endpoints : ∀ e, ((flip e).val.start,(flip e).val.finish) = (e.val.start,e.val.finish)

variable {A : Stage} (u : Rule A)

def Rule.act (u : Rule A) : Action A A id :=
  fun e h => some (single (u.flip e) ((u.endpoints e).trans h.down))

theorem total : Total u.act := by intro x y e _; rfl

theorem on_edge {x y : State A} (e : Firing A)
    (ends : (e.val.start,e.val.finish) = (x,y)) :
    Action.carry u.act (single e ends) =
      some (single (u.flip e) ((u.endpoints e).trans ends)) := by rfl

private theorem same_edge {x y : State A} (e d : Firing A)
    (a : (e.val.start,e.val.finish) = (x,y)) (b : (d.val.start,d.val.finish) = (x,y))
    (eq : e = d) : single e a = single d b := by
  cases eq
  rfl

theorem twice : @Action.compose A A A id id u.act u.act = @Action.identity A := by
  funext x y e h
  change Action.carry u.act (single (u.flip e) ((u.endpoints e).trans h.down)) =
    some (single e h.down)
  rw [on_edge]
  exact congrArg some (same_edge _ _ _ _ (u.twice e))

theorem twice_image (p : History A) :
    (imageOf u.act p).bind (imageOf u.act) = some p := by
  have eq := image_comp u.act u.act p
  change imageOf (f := id) (Action.compose u.act u.act) p = _ at eq
  rw [twice,image_id] at eq
  exact eq.symm

def arrow (u : Rule A) : (⟨A⟩ : Language) ⟶ (⟨A⟩ : Language) :=
  choices id {a | @a = @Action.identity A ∨ @a = @u.act}

theorem offered (p q : History A) :
    (arrow u).carries p q ↔ p = q ∨ imageOf u.act p = some q := by
  constructor
  · rintro ⟨_,rfl|rfl,h⟩
    · exact Or.inl (Option.some.inj ((image_id p).symm.trans h))
    · exact Or.inr h
  · rintro (rfl|h)
    · exact ⟨_,Or.inl rfl,image_id _⟩
    · exact ⟨_,Or.inr rfl,h⟩

theorem keep (p : History A) : (arrow u).carries p p :=
  (offered u p p).mpr (Or.inl rfl)

theorem inverse {p q : History A} (h : (arrow u).carries p q) : (arrow u).carries q p := by
  rcases (offered u _ _).mp h with rfl|hit
  · exact keep u _
  · have eq := twice_image u p
    rw [hit] at eq
    exact (offered u _ _).mpr (Or.inr eq)

theorem trans {p q r : History A} (l : (arrow u).carries p q) (m : (arrow u).carries q r) :
    (arrow u).carries p r := by
  rcases (offered u _ _).mp l with rfl|hit
  · exact m
  rcases (offered u _ _).mp m with rfl|next
  · exact l
  have eq := twice_image u p
  rw [hit, Option.bind_some, next] at eq
  rw [Option.some.inj eq]
  exact keep u _

theorem idempotent : arrow u ≫ arrow u = arrow u := by
  apply Arrow.ext
  · rfl
  · funext p q
    exact propext ⟨fun ⟨_,l,r⟩ => trans u l r, fun h => ⟨_,h,keep u _⟩⟩

/-- One step, including the actual event. -/
def unit (e : Firing A) : History A := ⟨_,_,single e rfl⟩

theorem unit_injective : Function.Injective (unit (A := A)) := by
  intro e d h
  have eq := congrArg (fun p : History A => p.block.val.sites _) h
  change [e] = [d] at eq
  exact (List.cons.inj eq).1

private theorem unit_eq {x y : State A} (d : Firing A)
    (eq : (d.val.start,d.val.finish) = (x,y)) :
    (⟨x,y,single d eq⟩ : History A) = unit d := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rfl

theorem image_unit (e : Firing A) :
    imageOf u.act (unit e) = some (unit (u.flip e)) :=
  congrArg some (unit_eq (u.flip e) (u.endpoints e))

theorem exchange (e : Firing A) : (arrow u).carries (unit e) (unit (u.flip e)) :=
  (offered u _ _).mpr (Or.inr (image_unit u e))


/-- The two labels are already checked at this stage. Equality of
endpoints permits replacing a label inside any of its histories. -/
noncomputable def swap (e d : Firing A)
    (ends : (e.val.start,e.val.finish) = (d.val.start,d.val.finish)) : Rule A := by
  classical
  refine ⟨Equiv.swap e d,Equiv.swap_apply_self _ _,?_⟩
  intro r
  by_cases a : r = e
  · rw [a, Equiv.swap_apply_left]
    exact ends.symm
  by_cases b : r = d
  · rw [b, Equiv.swap_apply_right]
    exact ends
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem swap_first (e d : Firing A)
    (ends : (e.val.start,e.val.finish) = (d.val.start,d.val.finish)) :
    (swap e d ends).flip e = d := by
  classical
  exact Equiv.swap_apply_left e d

theorem swap_second (e d : Firing A)
    (ends : (e.val.start,e.val.finish) = (d.val.start,d.val.finish)) :
    (swap e d ends).flip d = e := by
  classical
  exact Equiv.swap_apply_right e d

theorem exact_pair (e d : Firing A)
    (ends : (e.val.start,e.val.finish) = (d.val.start,d.val.finish)) :
    Growth.alternatives (arrow (swap e d ends)) (unit e) = {unit e,unit d} := by
  ext p
  rw [Growth.alternative_iff, offered, image_unit, swap_first, Option.some.injEq]
  exact or_congr eq_comm eq_comm

/-- The state change of every alternative agrees. -/
theorem ends {p q : History A} (h : (arrow u).carries p q) :
    (q.start,q.finish) = (p.start,p.finish) :=
  Prod.ext (carries_endpoints _ h).1 (carries_endpoints _ h).2.1

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange
