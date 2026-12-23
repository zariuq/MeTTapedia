module

public import Mettapedia.GSLT.Control.SelectedOpening

/-!
# Finite tests for a cofinite premise with a designated tuple

A binder can be opened at a specified tuple of distinct names. Some
of them can already occur literally in the computation. A cofinite
premise that also covers this tuple must work at all mixed tuples of
such names and generic fresh ones. Equivariance off a finite support
lets one test a finite pool, of the binder's own arity, for the latter.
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

abbrev Names := List String

def Stable (fixed : Names) (p : Names → Prop) : Prop :=
  ∀ a b, a ∉ fixed → b ∉ fixed → ∀ xs, p xs → p (xs.map (swapName a b))

def Good (fixed keep xs : Names) : Prop :=
  ∀ z ∈ xs, z ∈ keep ∨ z ∉ fixed

def bad (allowed : String → Prop) [DecidablePred allowed] (xs : Names) :=
  xs.toFinset.filter (fun z => ¬allowed z)

variable {fixed keep xs : Names} {p : Names → Prop}
    {allowed : String → Prop} [DecidablePred allowed]

theorem undo (a b : String) : Function.Involutive (swapName a b) := by
  intro x
  by_cases left : x = a
  · subst x
    simp [swapName]
  by_cases right : x = b
  · subst x
    simp [swapName,left]
  rw [swapName_of_ne left right,swapName_of_ne left right]

theorem fewer {a b : String} (old : a ∈ xs) (outside : ¬allowed a) (free : b ∉ xs)
    (inside : allowed b) :
    bad allowed (xs.map (swapName a b)) ⊂ bad allowed xs := by
  constructor
  · intro y mem
    obtain ⟨hit,no⟩ := Finset.mem_filter.mp mem
    obtain ⟨z,member,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    by_cases h : z = a
    · exact (no (by rw [h,swapName_left];exact inside)).elim
    have same := swapName_of_ne h (show z ≠ b by rintro rfl;contradiction)
    rw [same] at no ⊢
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member,no⟩
  intro all
  have yes := all (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr old,outside⟩)
  obtain ⟨z,member,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp yes).1)
  have change := (undo a b).injective ((undo a b a).trans eq.symm)
  exact free (by rw [← swapName_left a b,change];exact member)

theorem spare (pool : Names) (distinct : pool.Nodup) (width : pool.length = xs.length)
    {a : String} (mem : a ∈ xs) (other : a ∉ pool) :
    ∃ b ∈ pool, b ∉ xs := by
  by_contra! h
  have sub : pool.toFinset ⊂ xs.toFinset := by
    refine ⟨fun z m => List.mem_toFinset.mpr (h z (List.mem_toFinset.mp m)),?_⟩
    exact fun back => other (List.mem_toFinset.mp (back (List.mem_toFinset.mpr mem)))
  have strict := Finset.card_lt_card sub
  rw [List.toFinset_card_of_nodup distinct,width] at strict
  exact Nat.not_lt_of_ge (List.toFinset_card_le _) strict

end OpeningOrbits

namespace OpeningOrbits

variable {fixed keep xs : Names} {p : Names → Prop}
    {allowed : String → Prop} [DecidablePred allowed]

/-- Every sample tuple can be moved into the permitted region,
one out-of-pool value at a time, keeping fixed names in place. -/
theorem spread (stable : Stable fixed p) (protectedNames : ∀ a ∈ keep, allowed a)
    (pool : Names) (supply : ∀ b ∈ pool, allowed b ∧ b ∉ fixed)
    (poolOk : pool.Nodup)
    (known : ∀ ys : Names, ys.length = pool.length → ys.Nodup → (∀ y ∈ ys, allowed y) → p ys)
    {xs : Names} (width : xs.length = pool.length) (distinct : xs.Nodup) (valid : Good fixed keep xs) : p xs := by
  by_cases all : ∀ a ∈ xs, allowed a
  · exact known xs width distinct all
  push Not at all
  obtain ⟨a,hit,wrong⟩ := all
  obtain ⟨b,inside,free⟩ := spare pool poolOk width.symm hit
    (fun h => wrong (supply _ h).1)
  have notFixed := (valid a hit).resolve_left (fun h => wrong (protectedNames a h))
  have ok : Good fixed keep (xs.map (swapName a b)) := by
    intro z here
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp here
    by_cases same : x = a
    · rw [same,swapName_left]
      exact Or.inr (supply b inside).2
    rw [swapName_of_ne same (show x ≠ b by rintro rfl;contradiction)]
    exact valid x mem
  have yes := spread (xs := xs.map (swapName a b)) stable protectedNames pool supply poolOk known ((List.length_map ..).trans width)
    (distinct.map (undo a b).injective) ok
  have moved := stable a b notFixed (supply b inside).2 _ yes
  rwa [List.map_map,show swapName a b ∘ swapName a b = id from funext (undo a b),List.map_id] at moved
termination_by (bad allowed xs).card
decreasing_by exact Finset.card_lt_card (fewer hit wrong free (supply b inside).1)

def Cofinite (keep : Names) (p : Names → Prop) :=
  ∃ avoid : Names, (∀ a ∈ keep, a ∉ avoid) ∧ ∀ ys : Names, ys.length = keep.length →
    ys.Nodup → (∀ y ∈ ys, y ∉ avoid) → p ys

/-- All fresh variables suffice only if the designated tuple avoids
the entire support. Literal names retained by the designated tuple
must instead remain eligible at every position. -/
theorem cofinite_iff (stable : Stable fixed p) :
    Cofinite keep p ↔ ∀ ys : Names, ys.length = keep.length → ys.Nodup →
      Good fixed keep ys → p ys := by
  constructor
  · rintro ⟨avoid,yes,tests⟩ ys count distinct ok
    obtain ⟨extra,h,d,clear⟩ := exists_fresh_names keep.length (avoid ++ fixed)
    have supply (z : String) (m : z ∈ extra) : z ∉ avoid ∧ z ∉ fixed :=
      by simpa only [List.mem_append,not_or] using clear z m
    exact spread (allowed := fun a => a ∉ avoid) stable yes extra supply d
      (fun xs sz => tests xs (sz.trans h)) (count.trans h.symm) distinct ok
  intro tests
  refine ⟨fixed.filter (fun a => decide (a ∉ keep)),fun a h => ?_,fun xs sz d away => ?_⟩
  · simp [h]
  apply tests _ sz d
  intro a m
  by_cases hit : a ∈ keep
  · exact .inl hit
  · exact .inr (fun bad => away _ m (List.mem_filter.mpr ⟨bad,decide_eq_true hit⟩))

end OpeningOrbits

end Mettapedia.GSLT.Control
