module

public import Mettapedia.GSLT.Control.OpeningOrbits

/-!
# Which positions are filled by literal names?

A tuple of fresh names is just one case. A distinguished literal may
also occupy a position. Its identity matters. For the other positions
one canonical fresh name per index suffices. Exchanging two generic
names fixes the parameter positions and the body of the binder.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take Cut Segment partOf restOf)

namespace OpeningOrbits

def Alike (fixed : Names) (x y : String) := x = y ∨ x ∉ fixed ∧ y ∉ fixed

def Same (fixed : Names) (xs ys : Names) := List.Forall₂ (Alike fixed) xs ys

theorem swap_closed {fixed : Names} {a b : String} (left : a ∉ fixed) (right : b ∉ fixed)
    {x y : String} (xy : Alike fixed x y) : Alike fixed (swapName a b x) y := by
  by_cases first : x = a
  · subst x
    rw [swapName_left]
    exact .inr ⟨right,xy.elim (fun h => h ▸ left) And.right⟩
  by_cases second : x = b
  · subst x
    have eq : swapName a b b = a := by simp [swapName,first]
    rw [eq]
    exact .inr ⟨left,xy.elim (fun h => h ▸ right) And.right⟩
  rwa [swapName_of_ne first second]

theorem swaps {fixed : Names} {x y : String} (step : Alike fixed x y)
    (ys : Names) :
    ∃ move : String → String, Function.Injective move ∧ move x = y ∧
      (∀ a b, Alike fixed a b → Alike fixed (move a) b) ∧
      ∀ p : Names → Prop, Stable fixed p → p (x::ys) → p (y::ys.map move) := by
  rcases step with rfl | ⟨left,right⟩
  · exact ⟨id,Function.injective_id,rfl,fun _ _ h => h,fun _ _ h => by rw [List.map_id];exact h⟩
  refine ⟨swapName x y,(undo x y).injective,swapName_left ..,fun _ _ => swap_closed left right,?_⟩
  intro p stable yes
  simpa only [List.map_cons,swapName_left] using stable _ _ left right _ yes

theorem transfer {fixed : Names} {p : Names → Prop} (stable : Stable fixed p)
    {xs ys : Names} (same : Same fixed xs ys) (fresh : xs.Nodup) (other : ys.Nodup) (yes : p xs) :
    p ys := by
  induction ys generalizing fixed p xs with
  | nil => cases same;exact yes
  | cons y ys ih =>
    cases same with
    | @cons x _ xs _ aligned tail =>
      obtain ⟨move,injective,first,each,moved⟩ := swaps aligned xs
      let q := fun ts : Names => p (y::ts)
      have rest : Stable (y::fixed) q := by
        intro a b away clear zs ok
        obtain ⟨ne,left⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) away
        obtain ⟨diff,right⟩ := (not_or.mp ∘ mt List.mem_cons.mpr) clear
        have h := stable _ _ left right (y::zs) ok
        rw [List.map_cons,swapName_of_ne (Ne.symm ne) (Ne.symm diff)] at h
        exact h
      have nd := (List.nodup_cons.mp (fresh.map injective))
      rw [first] at nd
      have keep : Same (y::fixed) (xs.map move) ys := by
        have before : Same fixed (xs.map move) ys := by
          exact List.forall₂_map_left_iff.mpr (tail.imp (fun a b => each a b))
        apply List.forall₂_iff_get.mpr
        obtain ⟨len,related⟩ := List.forall₂_iff_get.mp before
        refine ⟨len,fun i u v => ?_⟩
        rcases related i u v with eq|⟨ha,hb⟩
        · exact .inl eq
        exact .inr ⟨mt List.mem_cons.mp ∘ not_or.mpr <| ⟨fun eq => nd.1 (eq ▸ List.get_mem _ ⟨i,u⟩),ha⟩,
          mt List.mem_cons.mp ∘ not_or.mpr <| ⟨fun eq => (List.nodup_cons.mp other).1 (eq ▸ List.get_mem _ ⟨i,v⟩),hb⟩⟩
      exact ih rest keep nd.2 (List.nodup_cons.mp other).2 (moved p stable yes)

end OpeningOrbits

end Mettapedia.GSLT.Control
