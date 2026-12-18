module

public import Mettapedia.GSLT.Compilation.Correctness.ParallelTower

/-!
# Unbounded diagrams following a finite graph of checked declarations

Read finitely many presentations and interpretations. Any infinite
walk on this graph then supplies a filtered diagram of readings.
This uses the graph as a set of possible successive changes. It need
not itself have a common receiving vertex, and we do not impose its
own path equations on the unfolding.

Each position is a new stage. In particular, traversing a loop twice
can apply a nontrivial interpretation twice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory

universe u

variable {E T : Type} {n : Nat} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C} {read : DiagramReader T E test}

namespace NamedGraph.Selection

variable {V : Type} {G : NamedGraph V E} (s : G.Selection read)

/-- This test retains the two chosen declarations in the type of the
arrow being tested. -/
theorem recognized {k : Nat} (e : Generator V E) (declared : G.generators k = some e)
    (x : (s.object e.source).isSome) (y : (s.object e.target).isSome) :
    s.generator k =
      (read.edge ((s.object e.source).get x) ((s.object e.target).get y)
        e.label (s.interpretation k)).isSome := by
  obtain ⟨i,j,a⟩ := e
  unfold generator
  split
  · rename_i h
    rw [declared] at h; contradiction
  · rename_i h
    rw [declared] at h
    cases h
    simp only [edge,dite_eq_left x,dite_eq_left y,Option.isSome_map]

end NamedGraph.Selection

namespace Scheme

structure Stream (D : Scheme n E) where
  vertex : ℕ → Fin (n+1)
  choice : ℕ → Fin D.arrows.length
  start : ∀ i, (D.arrows.get (choice i)).source = vertex i
  finish : ∀ i, (D.arrows.get (choice i)).target = vertex (i+1)

namespace Stream

variable {D : Scheme n E} (z : D.Stream) (r : DiagramReader T E test)
  (files : Fin (n+1) → T) (w : D.Choices)

def labels (i : ℕ) := (D.arrows.get (z.choice i)).label

def follow := ParallelTower.selected z.labels r (files ∘ z.vertex) (w.1 ∘ z.vertex) (w.2 ∘ z.choice)

theorem admitted {R : D.Reading test} (known : D.interpret r files w = some R) :
    (z.follow r files w).Accepted := by
  obtain ⟨objects,arrows⟩ := (D.interpret_iff r files w R).mp known
  let s := z.follow r files w
  have obj (i : ℕ) : s.object i = some (R.objects (z.vertex i)) := objects _
  have ok (i : ℕ) : (s.object i).isSome := Option.isSome_iff_exists.mpr ⟨_,obj i⟩
  have atVertex (i : ℕ) : (s.object i).get (ok i) = R.objects (z.vertex i) :=
    Option.some.inj ((Option.some_get _).trans (obj i))
  have link (i : ℕ) :
      (r.edge (R.objects (z.vertex i)) (R.objects (z.vertex (i+1)))
        (z.labels i) (w.2 (z.choice i))).isSome := by
    rw [← z.start i,← z.finish i,labels,arrows]
    rfl
  apply (ParallelTower.admission ..).mpr
  refine ⟨ok,fun k => ?_⟩
  let i := k / 2
  change s.generator k = true
  rw [s.recognized ⟨i,i+1,z.labels i⟩ rfl (ok i) (ok (i+1))]
  change (r.edge ((s.object i).get (ok i)) ((s.object (i+1)).get (ok (i+1)))
    (z.labels i) (w.2 (z.choice i))).isSome
  rw [atVertex,atVertex]
  exact link i

structure Checked (D : Scheme n E) (r : DiagramReader T E test)
    (files : Fin (n+1) → T) (w : D.Choices) where
  reading : D.Reading test
  selected : D.interpret r files w = some reading
  admits : ∀ p : D.Stream, (p.follow r files w).Accepted

/-- A successful finite read gives a certificate for every walk, including
walks whose future choices are not ultimately periodic. -/
def allStreams (D : Scheme n E) (r : DiagramReader T E test)
    (files : Fin (n+1) → T) (w : D.Choices) : Option (Checked D r files w) :=
  match ok : D.interpret r files w with
  | none => none
  | some R => some ⟨R,ok,fun p => p.admitted r files w ok⟩

theorem allStreams_iff :
    (allStreams D r files w).isSome ↔ ∃ R, D.interpret r files w = some R := by
  unfold allStreams
  split <;> simp_all

#print axioms admitted
#print axioms allStreams_iff

end Stream
end Scheme
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
