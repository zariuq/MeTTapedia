module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramSquares

/-!
# Comparing actual interpretations of diagram vertices

The arrows used in one comparison carry their supports. No global
decision procedure on all functions between two objects is needed.
A single receiving cone can witness the generator squares of an
entire proposed map, or eventual equality of two different families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

universe u

variable {E T : Type} {n m count : Nat} {C : Type u} [Category.{0} C]
  {D : Scheme n E} {R : Scheme m T} {test : ArrowEquality C}
  {X : D.Checked (test := test)} {Y : R.Checked (test := test)}

structure Comparison (Y : R.Checked (test := test)) where
  question : Presentation.Pair Y.reading.functor R.objects.toFinset
  first : test.Support question.first
  second : test.Support question.second

namespace Comparison

def testAt (p : Comparison Y) {k : R.graph.Index} (r : ∀ i ∈ R.objects.toFinset, i ⟶ k) :=
  test.compare
    (test.combine p.first (Y.reading.named (r _ p.question.left.property)))
    (test.combine p.second (Y.reading.named (r _ p.question.right.property)))

theorem testAt_iff (p : Comparison Y) {k : R.graph.Index}
    (r : ∀ i ∈ R.objects.toFinset, i ⟶ k) :
    p.testAt r ↔ p.question.matchesAt k r := test.exact _ _

def together (questions : Fin count → Comparison Y) (rank : Nat) :=
  (R.index.visit R.objects R.nonempty R.edges rank).any fun ⟨_,r⟩ =>
    (List.finRange count).all fun i => (questions i).testAt r

theorem together_iff (questions : Fin count → Comparison Y) :
    (∃ rank, together questions rank) ↔
      ∀ i, (questions i).question.agrees R.graph.free (R.supported Y.cone) (Family.respects Y) := by
  refine Iff.trans ?_ (R.index.comparisons R.graph.free (R.supported Y.cone) R.inside
    Y.reading.functor (Family.respects Y) (fun i => (questions i).question)).symm
  constructor
  · rintro ⟨rank,found⟩
    unfold together at found
    cases seen : R.index.visit R.objects R.nonempty R.edges rank with
    | none => rw [seen] at found;contradiction
    | some c =>
      obtain ⟨k,r⟩ := c
      rw [seen] at found
      obtain ⟨_,certified⟩ := R.index.visit_sound seen
      exact ⟨k,_,r,certified,fun i =>
        ((questions i).testAt_iff r).mp (List.all_eq_true.mp found i (List.mem_finRange i))⟩
  · rintro ⟨k,word,r,certified,ok⟩
    obtain ⟨rank,read⟩ := R.index.visit_complete R.nonempty R.inside certified
    exact ⟨rank,by simp [together,read,testAt_iff,ok]⟩

end Comparison

namespace Family

variable (a b : Family X Y)

def square (i : Fin D.arrows.length) : Comparison Y :=
  let event := D.generator i
  Comparison.mk (a.comparison event) (test.combine (X.reading.named event.arrow)
    (a.action (D.graph.name event.target)).2) (a.action (D.graph.name event.source)).2

def ready := Comparison.together a.square

theorem ready_iff :
    (∃ rank, a.ready rank) ↔ ∃! f, a.represents f :=
  (Comparison.together_iff a.square).trans a.represents_iff.symm

def compare (i : Fin (n+1)) : Comparison Y :=
  let first := (a.action i)
  let second := (b.action i)
  Comparison.mk ⟨X.reading.object i,⟨R.graph.point (a.target i),R.member _⟩,
    ⟨R.graph.point (b.target i),R.member _⟩,first.1,second.1⟩ first.2 second.2

def same := Comparison.together (a.compare b)

theorem same_iff {f g : X.diagram.value ⟶ Y.diagram.value}
    (left : a.represents f) (right : b.represents g) :
    (∃ rank, a.same b rank) ↔ f = g := by
  rw [same,Comparison.together_iff]
  constructor
  · intro agrees
    apply IndDiagram.hom_ext
    rintro ⟨i⟩
    exact (left i).symm.trans ((agrees (D.graph.name i)).trans (right i))
  · rintro rfl i
    exact (left (D.graph.point i)).trans (right (D.graph.point i)).symm

#print axioms ready_iff
#print axioms same_iff

end Family
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme
