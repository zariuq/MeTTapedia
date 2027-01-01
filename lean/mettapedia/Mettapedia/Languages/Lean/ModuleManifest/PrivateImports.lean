module

public import Mettapedia.Languages.Lean.ModuleManifest.LogicalClosure
public import Mettapedia.Machines.DependencyWalkReads

/-!
# All private import paths

A client reads private proofs from exactly those modules reached by
following imports marked `all` at every step. An ordinary edge does not
grant access, even if it is public. Distinct paths combine by union,
so a longer private path still suffices after a short ordinary path.
The stack traversal visits each qualifying module once, including
the client itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.PrivateImports

open _root_.Lean (Name Import)
open ExportSupport (Headers readPath allEnabled)
open LogicalClosure (rootScope)
open Mettapedia.Machines.DependencyWalk (Reached visited reached_iff)

def imports (h : Headers) (m : Name) : List Name :=
  ((h m).toList.filter (·.importAll)).map (·.module)

/-- Available from the logical scope of at least one route. -/
def Allowed (h : Headers) (m n : Name) : Prop :=
  ∃ path edges, readPath h allEnabled m path = some (n, edges) ∧
    (rootScope.followPath edges).readsPrivate = true

variable {h : Headers} {m n o : Name} {u : Finset Name}
    {path : List Nat} {edges : List Import}

theorem mem_imports :
    n ∈ imports h m ↔ ∃ (i : Nat) (edge : Import), (h m)[i]? = some edge ∧ edge.importAll = true ∧ edge.module = n := by
  constructor
  · intro hn
    obtain ⟨edge, there, rfl⟩ := List.mem_map.mp hn
    obtain ⟨found, all⟩ := List.mem_filter.mp there
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp found
    exact ⟨i, edge, by simpa using hit, all, rfl⟩
  · rintro ⟨i, edge, hit, all, rfl⟩
    exact List.mem_map.mpr ⟨edge, List.mem_filter.mpr
      ⟨List.mem_iff_getElem?.mpr ⟨i, by simpa using hit⟩, all⟩, rfl⟩

theorem private_iff :
    Allowed h m n ↔ ∃ path edges, readPath h allEnabled m path = some (n, edges) ∧
      edges.all (·.importAll) = true := by
  simp only [Allowed, ImportScope.readsPrivate_followPath]
  simp [rootScope, ImportScope.readsPrivate]

theorem self (h : Headers) (m : Name) : Allowed h m m :=
  ⟨[], [], rfl, rfl⟩

theorem cons {i : Nat} {edge : Import} (present : (h m)[i]? = some edge)
    (tail : readPath h allEnabled edge.module path = some (n, edges)) :
    readPath h allEnabled m (i :: path) = some (n, edge :: edges) := by
  simp [readPath, present, tail, allEnabled]

theorem snoc (p : readPath h allEnabled m path = some (n, edges))
    {i : Nat} {edge : Import} (present : (h n)[i]? = some edge) :
    readPath h allEnabled m (path ++ [i]) = some (edge.module, edges ++ [edge]) := by
  induction path generalizing m edges with
  | nil =>
    simp only [readPath, Option.some.injEq, Prod.mk.injEq] at p
    obtain ⟨rfl, rfl⟩ := p
    exact cons present (path := []) rfl
  | cons j tail ih =>
    cases hj : (h m)[j]? with
    | none => simp [readPath, hj] at p
    | some e =>
      cases ht : readPath h allEnabled e.module tail with
      | none => simp [readPath, hj, ht] at p
      | some pair =>
        obtain ⟨k, rest⟩ := pair
        rw [cons hj ht] at p
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p)
        exact cons hj (ih ht)

theorem Allowed.step (path : Allowed h m n) (edge : o ∈ imports h n) :
    Allowed h m o := by
  obtain ⟨p, es, route, every⟩ := private_iff.mp path
  obtain ⟨i, e, present, all, rfl⟩ := mem_imports.mp edge
  exact private_iff.mpr ⟨_, _, snoc route present, by simp [every, all]⟩

theorem available (p : Reached (imports h) u [m] n) : Allowed h m n := by
  induction p with
  | root atHead _ =>
    rw [List.mem_singleton.mp atHead]
    exact self _ _
  | step _ edge _ ih => exact ih.step edge

theorem covered (contains : ∀ a, Allowed h m a → a ∈ u) (path : Allowed h m n) :
    Reached (imports h) u [m] n := by
  obtain ⟨steps, es, route, every⟩ := private_iff.mp path
  suffices ∀ origin, Reached (imports h) u [m] origin →
      readPath h allEnabled origin steps = some (n, es) → es.all (·.importAll) = true →
      Reached (imports h) u [m] n from
    this m (.root List.mem_cons_self (contains _ (self _ _))) route every
  clear route every
  induction steps generalizing es with
  | nil =>
    intro origin reached p _
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj p)
    exact reached
  | cons i steps ih =>
    intro origin reached p all
    cases hit : (h origin)[i]? with
    | none => simp [readPath, hit] at p
    | some edge =>
      cases more : readPath h allEnabled edge.module steps with
      | none => simp [readPath, hit, more] at p
      | some pair =>
        obtain ⟨t, rest⟩ := pair
        rw [cons hit more] at p
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p)
        obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp all
        have link : edge.module ∈ imports h origin := mem_imports.mpr ⟨i, edge, hit, here, rfl⟩
        exact ih rest _ (.step reached link (contains _ ((available reached).step link))) more later

theorem exact (contains : ∀ a, Allowed h m a → a ∈ u) :
    n ∈ visited (imports h) u [m] ↔ Allowed h m n :=
  reached_iff.trans ⟨available, covered contains⟩

end Mettapedia.Languages.Lean.ModuleManifest.PrivateImports
