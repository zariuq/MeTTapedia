module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramReader

/-!
# Local reads of possibly infinite diagrams

An index lists named generators and path equations. Each vertex and
each edge has a fixed selection in its reader. To inspect one path it
is enough to read the declarations on that path. Nothing requires
an enumeration of all vertices before the first query.

Successful local readings along every vertex and edge determine
one interpretation of the path category. Each finite path then has
exactly its functorial interpretation, with the finite support needed
to compare actions. In particular solving unrelated finite fragments
with incompatible choices would not suffice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph

open _root_.CategoryTheory
open scoped _root_.CategoryTheory

universe u

variable {V E T : Type} {G : NamedGraph V E} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C} {read : DiagramReader T E test}

structure Selection (G : NamedGraph V E) (read : DiagramReader T E test) where
  files : V → T
  proposal : V → Nat
  interpretation : Nat → Nat

namespace Selection

variable (s : G.Selection read)

def object (i : V) := read.vertex (s.files i) (s.proposal i)

structure Action (i j : G.Vertex) where
  first : (s.object i.name).isSome
  last : (s.object j.name).isSome
  arrow : test.Arrow ((s.object i.name).get first) ((s.object j.name).get last)

namespace Action

variable {s} {i j k : G.Vertex}

def comp (a : s.Action i j) (b : s.Action j k) : s.Action i k where
  first := a.first
  last := b.last
  arrow := ⟨a.arrow.1 ≫ b.arrow.1,test.combine a.arrow.2 b.arrow.2⟩

def same (a b : s.Action i j) : Bool := test.compare a.arrow.2 b.arrow.2

theorem same_iff (a b : s.Action i j) :
    a.same b ↔ a.arrow.1 = b.arrow.1 := test.exact _ _

end Action

def edge {i j} (a : G.Link i j) : Option (s.Action i j) :=
  if x : (s.object i.name).isSome then
    if y : (s.object j.name).isSome then
      (read.edge ((s.object i.name).get x) ((s.object j.name).get y)
        a.payload (s.interpretation a.site)).map fun f => ⟨x,y,f⟩
    else none
  else none

def path {i : G.Vertex} : {j : G.Vertex} → Quiver.Path i j → Option (s.Action i j)
  | _,.nil => if x : (s.object i.name).isSome then some ⟨x,x,𝟙 _,test.ident _⟩ else none
  | _,.cons p e => do return (← path p).comp (← s.edge e)

def generator (k : Nat) : Bool :=
  match present : G.generators k with
  | none => true
  | some ⟨i,j,e⟩ =>
    (s.edge (show G.Link ⟨i⟩ ⟨j⟩ from ⟨k,e,present⟩)).isSome

structure Active : Prop where
  vertices : ∀ i, (s.object i).isSome
  edges : ∀ k, s.generator k

variable {s}

theorem Active.arrow (h : s.Active) {i j} (e : G.Link i j) : (s.edge e).isSome := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  obtain ⟨k,e,m⟩ := e
  have known := h.edges k
  unfold generator at known
  split at known
  · rename_i eq;rw [eq] at m;contradiction
  · rename_i eq
    rw [eq] at m
    cases m
    exact known

def reading (s : G.Selection read) (ok : s.Active) : G.Reading test where
  object i := (s.object i).get (ok.vertices i)
  arrow e := ((s.edge e).get (ok.arrow e)).arrow.1
  support e := ((s.edge e).get (ok.arrow e)).arrow.2

theorem issued_vertex (h : s.Active) (i : V) :
    read.vertex (s.files i) (s.proposal i) = some ((s.reading h).object i) :=
  (Option.some_get (h.vertices i)).symm

theorem issued_edge (h : s.Active) {i j} (e : G.Link i j) :
    let F := s.reading h
    read.edge (F.object i.name) (F.object j.name) e.payload (s.interpretation e.site) =
      some ⟨F.arrow e,F.support e⟩ := by
  have seen := (Option.some_get (h.arrow e)).symm
  generalize (s.edge e).get (h.arrow e) = p at seen
  have eq : (s.edge e).get (h.arrow e) = p :=
    Option.some.inj ((Option.some_get _).trans seen)
  intro F
  change _ = some ((s.edge e).get (h.arrow e)).arrow
  rw [eq]
  unfold edge at seen
  rw [dite_eq_left (h.vertices i.name),dite_eq_left (h.vertices j.name)] at seen
  obtain ⟨f,parsed,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact parsed

theorem path_iff (h : s.Active) {i j : G.Vertex} (p : Quiver.Path i j) :
    let F := s.reading h
    s.path p = some ⟨h.vertices _,h.vertices _,F.functor.map (X := i) (Y := j) p,F.supportAt p⟩ := by
  intro F
  induction p with
  | nil => rw [path,dite_eq_left (h.vertices i.name)];rfl
  | cons p e ih =>
    rw [path,ih,← Option.some_get (h.arrow e)]
    rfl

variable [DecidableEq V]

def compare (s : G.Selection read) (e : Equation G.Index) :=
  if l : (G.presentation.read e.source e.left).map Sigma.fst = some e.target then
    if r : (G.presentation.read e.source e.right).map Sigma.fst = some e.target then
      match s.path (G.presentation.leg _ _ _ l),s.path (G.presentation.leg _ _ _ r) with
      | some a,some b => a.same b
      | _,_ => false
    else false
  else false

theorem comparison (h : s.Active) (e : Equation G.Index) :
    s.compare e = (s.reading h).check e := by
  unfold compare Reading.check
  split
  · split
    · erw [path_iff h,path_iff h]
      rfl
    · rfl
  · rfl

#print axioms issued_vertex
#print axioms issued_edge
#print axioms comparison

end Selection
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph
