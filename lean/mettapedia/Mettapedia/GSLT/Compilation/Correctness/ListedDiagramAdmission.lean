module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramReader

/-!
# Pointwise admission over an open listing

With fixed object and arrow choices the entire diagram is admissible
exactly when every finite request has a successful rank. The request
may ask for any finite list of equations in addition to the vertices
and arrows. A single finite answer establishes only that request.

The semantics is the quotient of the actual free path category, so
parallel arrows are equalized by the supplied index laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

universe u

variable {V E T : Type} {G : NamedGraph V E} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C} {read : DiagramReader T E test}
  [DecidableEq V] (s : G.Selection read)

def law (k : Nat) := (G.laws k).all fun d => s.compare (G.equation d)

def trial (vertices : List G.Index) (ne : vertices ≠ []) (edges equations : List Nat)
    (rank : Nat) : Bool :=
  vertices.all (fun i => (s.object (G.name i)).isSome) && edges.all s.generator &&
    equations.all s.law && (G.presentation.visit vertices ne edges rank).isSome

theorem trial_iff (vertices : List G.Index) (ne : vertices ≠ []) (edges equations : List Nat)
    (rank : Nat) :
    s.trial vertices ne edges equations rank ↔
      (∀ i ∈ vertices, (s.object (G.name i)).isSome) ∧ (∀ i ∈ edges, s.generator i) ∧
      (∀ i ∈ equations, s.law i) ∧ (G.presentation.visit vertices ne edges rank).isSome := by
  simp only [trial,Bool.and_eq_true,List.all_eq_true,and_assoc]

structure Accepted : Prop where
  active : s.Active
  equations : ∀ k, s.law k
  cones : G.presentation.Supported

variable {s}

theorem Accepted.agrees (h : s.Accepted) : (s.reading h.active).agrees := by
  intro k e seen
  have ok := h.equations k
  rw [law,seen,Option.all_some,comparison h.active] at ok
  exact ok

theorem accepted_iff : s.Accepted ↔
    ∃ h : s.Active, (s.reading h).agrees ∧ IsFiltered (Quotient G.presentation.relation) := by
  constructor
  · intro h
    exact ⟨h.active,h.agrees,G.presentation.filtered G.free h.cones⟩
  · rintro ⟨h,checks,filtered⟩
    refine ⟨h,fun k => ?_,(G.presentation.filtered_iff G.free).mp filtered⟩
    unfold law
    cases seen : G.laws k with
    | none => rfl
    | some e =>
      rw [Option.all_some,comparison h]
      exact checks k e seen

theorem fragments : s.Accepted ↔ Nonempty V ∧
    ∀ (vertices : List G.Index) (ne : vertices ≠ []) (edges equations : List Nat),
      G.presentation.Inside vertices.toFinset edges →
      ∃ rank, s.trial vertices ne edges equations rank := by
  have cones := (G.presentation.filtered_search G.free).symm.trans (G.presentation.filtered_iff G.free)
  constructor
  · intro all
    obtain ⟨⟨a⟩,supply⟩ := cones.mpr all.cones
    refine ⟨⟨G.name a⟩,?_⟩
    intro vertices ne edges equations ok
    obtain ⟨rank,found⟩ := supply vertices ne edges ok
    exact ⟨rank,(s.trial_iff ..).mpr ⟨fun _ _ => all.active.vertices _,
      fun i _ => all.active.edges i,fun i _ => all.equations i,found⟩⟩
  · rintro ⟨⟨seed⟩,all⟩
    have single (v : V) (eqs : List Nat) :=
      all [G.point v] (by simp) [] eqs (by intro i h; contradiction)
    refine ⟨⟨fun v => ?_,fun k => ?_⟩,fun k => ?_,cones.mp ⟨⟨G.point seed⟩,?_⟩⟩
    · obtain ⟨_,yes⟩ := single v []
      exact ((s.trial_iff ..).mp yes).1 _ List.mem_cons_self
    · cases e : G.generators k with
      | none =>
        unfold generator
        split
        · rfl
        · rename_i h; rw [e] at h; contradiction
      | some g =>
        let pair := [G.point g.source,G.point g.target]
        have inside : G.presentation.Inside pair.toFinset [k] := by
          intro r hr
          obtain rfl := List.mem_singleton.mp hr
          exact ⟨_,G.at_generator e,List.mem_toFinset.mpr List.mem_cons_self,
            List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        obtain ⟨_,yes⟩ := all pair (by simp [pair]) [k] [] inside
        exact ((s.trial_iff ..).mp yes).2.1 _ List.mem_cons_self
    · obtain ⟨_,yes⟩ := single seed [k]
      exact ((s.trial_iff ..).mp yes).2.2.1 _ List.mem_cons_self
    · intro vertices ne edges ok
      obtain ⟨rank,yes⟩ := all vertices ne edges [] ok
      exact ⟨rank,((s.trial_iff ..).mp yes).2.2.2⟩

noncomputable def Accepted.diagram (h : s.Accepted) : IndDiagram C :=
  G.presentation.diagram G.free h.cones (s.reading h.active).functor
    ((s.reading h.active).respects h.agrees)

#print axioms accepted_iff
#print axioms fragments
#print axioms Accepted.diagram

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
