module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramAdmission

/-!
# An unbounded presentation by parallel generators

At each height there are two declarations of a map to the next
height. A path equation identifies them. Every finite request admits
a receiving height. No height receives the entire diagram, even after
the path equations have been imposed.

When both copies use the same interpretation choice, it suffices to
admit the individual vertices and generators. Equation checking and
the existence of common stages are consequences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.ParallelTower

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Control.ListedStageRoutes

universe u

variable {E : Type} (labels : Nat → E)

def graph : NamedGraph Nat E where
  generators k := some ⟨k / 2,k / 2 + 1,labels (k / 2)⟩
  laws i := some ⟨i,i+1,[2*i],[2*i+1]⟩

local notation "G" => graph labels

def link (i k : Nat) (h : k / 2 = i) : (G).Link ⟨i⟩ ⟨i+1⟩ :=
  ⟨k,labels i,by simp [graph,h]⟩

def generator (i k : Nat) (h : k / 2 = i) : (G).point i ⟶ (G).point (i+1) :=
  (Paths.of _).map (link labels i k h)

theorem at_height (i k : Nat) (h : k / 2 = i) :
    (G).presentation.arrows k = some ⟨(G).point i,(G).point (i+1),generator labels i k h⟩ :=
  (G).at_generator (link labels i k h).declared

theorem single (i k : Nat) (h : k / 2 = i) :
    (G).presentation.read ((G).point i) [k] = some ⟨(G).point (i+1),generator labels i k h⟩ := by
  simp [Presentation.read,readRoute,at_height labels i k h]
  rfl

def climb : Nat → Nat → List Nat
  | _,0 => []
  | i,d+1 => 2*i :: climb (i+1) d

theorem reaches (i d : Nat) :
    ∃ f, (G).presentation.read ((G).point i) (climb i d) = some ⟨(G).point (i+d),f⟩ := by
  induction d generalizing i with
  | zero => exact ⟨𝟙 _,rfl⟩
  | succ d ih =>
    obtain ⟨g,hg⟩ := ih (i+1)
    rw [show i + d.succ = i + 1 + d by omega]
    exact ⟨_,readRoute_append (single labels i (2*i) (by omega)) hg⟩

theorem reaches_above (i m : Nat) (le : i ≤ m) :
    ∃ f, (G).presentation.read ((G).point i) (climb i (m-i)) = some ⟨(G).point m,f⟩ := by
  have seen := reaches labels i (m-i)
  rw [show i + (m-i) = m by omega] at seen
  exact seen

private theorem commutes (i k m : Nat) (level : k / 2 = i) (above : i + 1 ≤ m) :
    ∃ rank, (G).presentation.tryRank ((G).point i) (k :: climb (i+1) (m-(i+1))) rank =
      some (climb i (m-i)) := by
  rw [show m - i = (m - (i+1)) + 1 by omega,climb]
  rcases show k = 2*i ∨ k = 2*i+1 by omega with rfl | rfl
  · exact ⟨Encodable.encode ([] : List Edit),by simp [Presentation.tryRank,Presentation.applyEdits]⟩
  let tail := climb (i+1) (m-(i+1))
  let step : Edit := (i,[],tail)
  obtain ⟨g,hg⟩ := reaches_above labels (i+1) m above
  have law : (G).presentation.equations i =
      some ⟨(G).point i,(G).point (i+1),[2*i],[2*i+1]⟩ := rfl
  have hit : (G).presentation.pair ((G).point i) step = some (2*i::tail,(2*i+1)::tail) := by
    have empty : (G).presentation.read ((G).point i) [] = some ⟨(G).point i,𝟙 _⟩ := rfl
    simp only [Presentation.pair,step,law,empty,single labels i (2*i) (by omega),
      single labels i (2*i+1) (by omega),tail,hg]
    simp
  refine ⟨Encodable.encode [step],?_⟩
  rw [Presentation.tryRank,Encodable.encodek,Option.bind_some,Presentation.applyEdits]
  exact Option.bind_eq_some_iff.mpr ⟨_,((G).presentation.change_iff).mpr (.inr hit),rfl⟩

theorem supported : (G).presentation.Supported := by
  intro S L inside
  let m := S.sup (G).name
  refine ⟨(G).point m,fun i => climb ((G).name i) (m-(G).name i),?_,?_⟩
  · intro i hi
    exact reaches_above labels ((G).name i) m (Finset.le_sup (f := (G).name) hi)
  intro k hk d seen
  obtain ⟨e,he,_,t⟩ := inside k hk
  have eq := at_height labels (k/2) k rfl
  cases Option.some.inj (he.symm.trans eq)
  cases Option.some.inj (seen.symm.trans eq)
  exact commutes labels (k/2) k m rfl (Finset.le_sup (f := (G).name) t)

theorem filtered : IsFiltered (Quotient (G).presentation.relation) :=
  (G).presentation.filtered (G).free (supported labels)

theorem increasing {i j : (G).Vertex} (p : Quiver.Path i j) : i.name ≤ j.name := by
  induction p with
  | nil => exact le_rfl
  | cons _ e ih =>
    have h := e.declared
    simp only [graph,Option.some.injEq,Generator.mk.injEq] at h
    exact ih.trans (by omega)

theorem unbounded :
    ¬ ∃ k : Quotient (G).presentation.relation, ∀ i, Nonempty (i ⟶ k) := by
  rintro ⟨⟨k⟩,h⟩
  obtain ⟨f⟩ := h ((G).presentation.project.obj ((G).point ((G).name k + 1)))
  obtain ⟨a,_⟩ := (G).presentation.project.map_surjective
    (X := (G).point ((G).name k + 1)) (Y := k) f
  exact Nat.not_succ_le_self ((G).name k) (increasing labels a)

variable {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {T : Type} (read : DiagramReader T E test) (files : Nat → T)
  (atObject atArrow : Nat → Nat)

def selected : (G).Selection read := ⟨files,atObject,fun k => atArrow (k / 2)⟩

local notation "s" => selected labels read files atObject atArrow

theorem admission : (s).Accepted ↔ (s).Active := by
  refine ⟨fun h => h.active,fun h => ⟨h,?_,supported labels⟩⟩
  intro i
  let F := (s).reading h
  change (s).compare ((G).equation ⟨i,i+1,[2*i],[2*i+1]⟩) = true
  rw [NamedGraph.Selection.comparison h,F.check_iff]
  refine ⟨_,_,single labels i (2*i) (by omega),single labels i (2*i+1) (by omega),?_⟩
  let x := link labels i (2*i) (by omega)
  let y := link labels i (2*i+1) (by omega)
  change F.functor.map ((Paths.of _).map x) = F.functor.map ((Paths.of _).map y)
  rw [(G).at_arrow F.object F.arrow x,(G).at_arrow F.object F.arrow y]
  have hx : read.edge (F.object i) (F.object (i+1)) (labels i) (atArrow (2*i/2)) =
      some ⟨F.arrow x,F.support x⟩ := NamedGraph.Selection.issued_edge h x
  have hy : read.edge (F.object i) (F.object (i+1)) (labels i) (atArrow ((2*i+1)/2)) =
      some ⟨F.arrow y,F.support y⟩ := NamedGraph.Selection.issued_edge h y
  rw [show (2*i+1)/2 = 2*i/2 by omega] at hy
  exact congrArg Sigma.fst (Option.some.inj (hx.symm.trans hy))

#print axioms filtered
#print axioms unbounded
#print axioms admission

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.ParallelTower
