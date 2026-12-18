module

public import Mettapedia.GSLT.Compilation.Correctness.ListedTranslations

/-!
# Reading only the part used by a search

A trial names a finite collection of starting vertices and a
continuation word for each. The finite reader checks the requested
starting objects, every generator on each route, and the receiving
object. A missing reading does not impose a choice for other paths.

For an admissible open diagram these finite actions agree with the
action of the full interpreted path category, including the actual
supports of all the maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal)
open ListedRepresentatives (ranks)

universe u

variable {V E T : Type} {G : NamedGraph V E} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C} {read : DiagramReader T E test}
  [DecidableEq V] (s : G.Selection read)

def present (S : Finset G.Index) := ∀ i ∈ S, (s.object (G.name i)).isSome

def offered (S : Finset G.Index) : Bool :=
  decide (∀ i ∈ S, (s.object (G.name i)).isSome = true)

omit [DecidableEq V] in
theorem offered_iff (S : Finset G.Index) : s.offered S ↔ s.present S := decide_eq_true_iff

variable {s} {S : Finset G.Index} (checked : s.present S)

def vertex (i : S) := (s.object (G.name i.val)).get (checked _ i.property)

structure Arrival (checked : s.present S) (k : G.Index) where
  endpoint : (s.object (G.name k)).isSome
  map : ∀ i : S, test.Arrow (vertex checked i) ((s.object (G.name k)).get endpoint)

def receive (k : G.Index) (r : ∀ i ∈ S, i ⟶ k) : Option (Arrival checked k) :=
  if endpoint : (s.object (G.name k)).isSome then
    if ok : ∀ i : S, (s.path (r i.val i.property)).isSome = true then
      some ⟨endpoint,fun i => ((s.path (r _ i.property)).get (ok i)).arrow⟩
    else none
  else none

variable (h : s.Accepted)

def action (k : G.Index) (r : ∀ i ∈ S, i ⟶ k) : Arrival checked k where
  endpoint := h.active.vertices _
  map i := ⟨_,h.stage.named (r _ i.property)⟩

theorem received (k : G.Index) (r : ∀ i ∈ S, i ⟶ k) :
    receive checked k r = some (action checked h k r) := by
  have reached (i : G.Index) (inside : i ∈ S) :
      s.path (r i inside) = some ⟨h.active.vertices _,h.active.vertices _,
        h.system.map (r i inside),h.stage.named _⟩ := path_iff h.active (r i inside)
  have every : ∀ i : S, (s.path (r i.val i.property)).isSome = true :=
    fun i => Option.isSome_iff_exists.mpr ⟨_,reached _ i.property⟩
  rw [receive,dite_eq_left (h.active.vertices _),dite_eq_left every]
  congr 2
  funext i
  exact congrArg (fun z : s.Action i.val k =>
    (show test.Arrow (vertex checked i) (h.system.obj k) from z.arrow))
      (Option.some.inj ((Option.some_get _).trans (reached _ i.property)))

/-- The scripts supporting the requested index squares can use
equations outside the initial list of generators. Check each of
those declarations at its own position. -/
def lawsUsed (s : G.Selection read) (edges : List Nat) (rank : Nat) :=
  (List.finRange edges.length).all fun i =>
    (scriptAt (ranks edges.length (diagonal rank).2 i)).all (fun e => s.law e.1)

theorem respects (h : s.Accepted) (edges : List Nat) (rank : Nat) :
    lawsUsed s edges rank := by
  exact List.all_eq_true.mpr (fun _ _ => List.all_eq_true.mpr fun _ _ => h.equations _)

#print axioms received
#print axioms respects

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
