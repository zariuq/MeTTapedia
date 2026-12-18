module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramEquations

/-!
# Effective admission of finite presentations of filtered diagrams

Finite here refers to the written vertices, arrows and equations.
The paths can be infinite in number. A single certified cone over
the generating graph suffices for all finite supports. Conversely
a filtered presented category supplies such a certificate eventually.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

structure Scheme (n : Nat) (E : Type) where
  arrows : List (Generator (Fin (n+1)) E)
  equations : List (Equation (Fin (n+1))) := []

namespace Scheme

variable {n : Nat} {E : Type} (D : Scheme n E)

def graph : NamedGraph (Fin (n+1)) E := ⟨fun i => D.arrows[i]?,fun i => D.equations[i]?⟩

abbrev index := D.graph.presentation

def objects := List.ofFn D.graph.point
def edges := List.range D.arrows.length

theorem member (i : D.graph.Index) : i ∈ D.objects.toFinset := by
  rw [List.mem_toFinset,objects,List.mem_ofFn]
  exact ⟨D.graph.name i,rfl⟩

theorem nonempty : D.objects ≠ [] :=
  fun h => by simp [objects] at h

theorem inside : D.index.Inside D.objects.toFinset D.edges := by
  intro i hi
  have bound : i < D.arrows.length := List.mem_range.mp hi
  have h : D.graph.generators i = some D.arrows[i] := List.getElem?_eq_getElem bound
  exact ⟨_,D.graph.at_generator h,D.member _,D.member _⟩

def cone (rank : Nat) := (D.index.visit D.objects D.nonempty D.edges rank).isSome

theorem supported {rank} (ok : D.cone rank) : D.index.Supported := by
  obtain ⟨⟨k,u⟩,found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_,path,align⟩ := D.index.visit_sound found
  intro S L inScope
  refine ⟨k,_,fun i _ => ⟨u i (D.member i),path i _⟩,?_⟩
  intro i hi d seen
  have valid : i ∈ D.edges := by
    obtain ⟨e,he⟩ := D.graph.generator_exists seen
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp
      (show D.arrows[i]? = some e from he)).choose
  exact align i valid d seen

theorem cone_iff : (∃ n, D.cone n) ↔ IsFiltered (Quotient D.index.relation) := by
  rw [D.index.filtered_iff D.graph.free]
  constructor
  · rintro ⟨k,ok⟩
    exact D.supported ok
  · intro h
    obtain ⟨k,w,each,commutes⟩ := h _ _ D.inside
    choose arrows read using each
    obtain ⟨rank,found⟩ := D.index.visit_complete D.nonempty D.inside
      (k := k) (w := w) (r := arrows) ⟨read,commutes⟩
    exact ⟨rank,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩

universe u

variable {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  (R : D.graph.Reading test)

def agrees : Bool := D.equations.all (fun e => R.check (D.graph.equation e))

theorem agrees_iff : D.agrees R ↔ R.agrees := by
  rw [agrees,List.all_eq_true]
  constructor
  · exact fun legal _ e seen => legal e (List.mem_of_getElem? seen)
  · intro all e mem
    obtain ⟨i,l,h⟩ := List.mem_iff_getElem.mp mem
    exact all i e (List.getElem?_eq_some_iff.mpr ⟨l,h⟩)

/-- The evidence of admission is finite and addresses the actual
index equations. The colimit it presents is independent of the rank. -/
structure Checked where
  reading : D.graph.Reading test
  equations : D.agrees reading
  rank : Nat
  cone : D.cone rank

def admit (rank : Nat) : Option (Checked (test := test) D) :=
  if eq : D.agrees R then
    if ok : D.cone rank then some ⟨R,eq,rank,ok⟩ else none
  else none

theorem admits_iff :
    (∃ n, (D.admit R n).isSome) ↔
      R.agrees ∧ IsFiltered (Quotient D.index.relation) := by
  have atRank (k : Nat) : (D.admit R k).isSome ↔ D.agrees R ∧ D.cone k := by
    unfold admit
    split
    · split <;> simp_all
    · simp_all
  simp only [atRank,exists_and_left,D.agrees_iff,D.cone_iff]

namespace Checked

variable {D} (q : D.Checked (test := test))

noncomputable def diagram : IndDiagram C :=
  D.index.diagram D.graph.free (D.supported q.cone) q.reading.functor
    (q.reading.respects ((D.agrees_iff _).mp q.equations))

theorem generator {i j} (a : D.graph.Link i j) :
    q.diagram.F.map (D.index.project.map ((Paths.of _).map a)) = q.reading.arrow a :=
  D.graph.at_arrow _ _ a

end Checked

#print axioms cone_iff
#print axioms admits_iff
#print axioms Checked.generator

end Scheme
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
