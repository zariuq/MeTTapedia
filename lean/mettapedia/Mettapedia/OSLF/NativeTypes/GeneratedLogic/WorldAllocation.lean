module

public import Mettapedia.OSLF.MeTTaIL.Engine
public import Mathlib.Logic.Equiv.Basic

/-!
# An external relation for allocation in an explicit world

The first argument supplies the current world and the second receives
a free atom. The service chooses one representative fresh for the world
and the reserved support. The rule itself decides what to do with that
atom. No shape of a continuation or of the other products is prescribed.

Every fresh choice is in the orbit of this one under permutations fixing
the support. An observer which can name the chosen spelling requires a
specific policy. A lexical restriction is a different operation and does
not call this relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldAllocation

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Substitution (freeVars)

def longest : List String → ℕ
  | [] => 0
  | x :: xs => max x.length (longest xs)

theorem length_le {a : String} {xs : List String} (mem : a ∈ xs) : a.length ≤ longest xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [longest]
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact le_max_left ..
    · exact (ih inRest).trans (le_max_right ..)

/-- One representative, independent of the order and multiplicity of
already reserved atoms. -/
def choose (reserved : List String) (world : Pattern) : String :=
  String.ofList (List.replicate (longest (reserved ++ freeVars world) + 1) 'a')

variable (reserved : List String) (world : Pattern)

def Fresh (name : String) : Prop := name ∉ reserved ++ freeVars world

theorem unused : Fresh reserved world (choose reserved world) := by
  intro mem
  have bound := length_le mem
  simp [choose] at bound

theorem orbit {name : String} (fresh : Fresh reserved world name) :
    ∃ π : Equiv.Perm String, (∀ a ∈ reserved ++ freeVars world, π a = a) ∧ π (choose reserved world) = name := by
  refine ⟨Equiv.swap _ name,?_,Equiv.swap_apply_left ..⟩
  intro a mem
  exact Equiv.swap_apply_of_ne_of_ne (fun eq => unused _ _ (eq ▸ mem)) (fun eq => fresh (eq ▸ mem))

/-- The selected representative decides both quantifications exactly
for postconditions invariant under permutations of unsupported names. -/
theorem invariant_choices (P : String → Prop)
    (invariant : ∀ π : Equiv.Perm String, (∀ a ∈ reserved ++ freeVars world, π a = a) →
      ∀ a, P (π a) ↔ P a) :
    ((∃ a, Fresh reserved world a ∧ P a) ↔ P (choose reserved world)) ∧
    ((∀ a, Fresh reserved world a → P a) ↔ P (choose reserved world)) := by
  have same : ∀ a, Fresh reserved world a → (P a ↔ P (choose reserved world)) := by
    intro a fresh
    obtain ⟨π,fixed,selected⟩ := orbit _ _ fresh
    rw [← selected]
    exact invariant π fixed _
  exact ⟨⟨fun ⟨a,h,p⟩ => (same a h).mp p,fun p => ⟨_,unused _ _,p⟩⟩,
    ⟨fun all => all _ (unused _ _),fun p a h => (same a h).mpr p⟩⟩

/-- A binary world extension retains the previous support and reserves
the issued name, whatever the spelling of the extension constructor. -/
def reserve (constructor : String) : Pattern :=
  .apply constructor [world,.fvar (choose reserved world)]

theorem extended (constructor : String) :
    freeVars (reserve reserved world constructor) = freeVars world ++ [choose reserved world] := by
  simp [reserve,freeVars]

theorem next_ne (constructor : String) :
    choose reserved (reserve reserved world constructor) ≠ choose reserved world := by
  intro eq
  have h := unused reserved (reserve reserved world constructor)
  rw [eq] at h
  exact h (by simp [extended])

variable (relation : String)

/-- Bind an external name to the world service. Other names keep their
provider. The output column is matched by the scoped premise reader. -/
def service (base : RelationEnv) : RelationEnv where
  tuples name args :=
    if name = relation then
      match args with
      | [w,_] => [[w,.fvar (choose reserved w)]]
      | _ => []
    else base.tuples name args

theorem reply {base : RelationEnv} {slot : Pattern} {tuple : List Pattern}
    (mem : tuple ∈ (service reserved relation base).tuples relation [world,slot]) :
    ∃ a, tuple = [world,.fvar a] ∧ Fresh reserved world a := by
  simp [service] at mem
  exact ⟨_,mem,unused _ _⟩

theorem unrelated (base : RelationEnv) {name : String} (other : name ≠ relation) (args : List Pattern) :
    (service reserved relation base).tuples name args = base.tuples name args := by
  simp [service,other]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.WorldAllocation
