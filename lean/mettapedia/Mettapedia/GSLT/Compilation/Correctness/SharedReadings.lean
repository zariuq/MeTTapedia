module

public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramAdmission

/-!
# Sharing finite choices in an open listing

Select a finite set of vertices and a proposed reading at each one.
Read those pairs once. Repeating a query for one of them uses the
same result, including a failed reading. An unlisted vertex or another
proposal still uses the original reader.

Input files need not have decidable equality. They are addressed by
the vertices of this particular presentation. The resulting reader
is extensionally equal to the one reading each occurrence afresh.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes

open _root_.CategoryTheory

universe u

variable {V E T : Type} {G : NamedGraph V E} {C : Type u} [Category.{0} C]
  {test : ArrowEquality C}

namespace DiagramReader

def atVertices (r : DiagramReader T E test) (files : V → T) : DiagramReader V E test where
  vertex i := r.vertex (files i)
  edge := r.edge

variable [DecidableEq V] (r : DiagramReader V E test)

/-- First compute the chosen reading. Retain the answer in the
lookup function, rather than grouping proposals by a file name. -/
def retain (i : V) (proposal : Nat) : DiagramReader V E test :=
  let v := r.vertex i proposal
  { r with vertex := fun j k => if i = j ∧ proposal = k then v else r.vertex j k }

theorem retain_eq (i : V) (p : Nat) : r.retain i p = r := by
  have eq : (r.retain i p).vertex = r.vertex := by
    funext j k
    unfold retain
    dsimp only
    split
    · rename_i h
      rw [h.1,h.2]
    · rfl
  change DiagramReader.mk (r.retain i p).vertex r.edge = _
  rw [eq]

def share (sites : List V) (proposal : V → Nat) : DiagramReader V E test :=
  sites.foldl (fun reader i => reader.retain i (proposal i)) r

theorem share_eq (sites : List V) (proposal : V → Nat) : r.share sites proposal = r := by
  induction sites with
  | nil => rfl
  | cons i rest ih =>
    rw [share,List.foldl_cons,retain_eq]
    exact ih

end DiagramReader

namespace NamedGraph.Selection

variable {read : DiagramReader T E test} (s : G.Selection read)

/-- The selected applications and maps at the original names. -/
def byVertex (r : DiagramReader V E test) : G.Selection r :=
  ⟨id,s.proposal,s.interpretation⟩

theorem at_vertex (i : V) :
    (byVertex s (read.atVertices s.files)).object i = s.object i := rfl

theorem at_edge {i j} (a : G.Link i j) (h : s.Active) :
    let F := s.reading h
    let r := read.atVertices s.files
    let p := s.byVertex r
    r.edge (F.object i.name) (F.object j.name) a.payload (p.interpretation a.site) =
      some ⟨F.arrow a,F.support a⟩ :=
  issued_edge h a

variable [DecidableEq V]

abbrev recorded (sites : List V) := (read.atVertices s.files).share sites s.proposal

theorem lookup (sites : List V) (i : V) (rank : Nat) :
    (s.recorded sites).vertex i rank = read.vertex (s.files i) rank := by
  rw [recorded,DiagramReader.share_eq]
  rfl

theorem mapAt (sites : List V) {i j} (a : G.Link i j) (h : s.Active) :
    let F := s.reading h
    let r := s.recorded sites
    let p := s.byVertex r
    r.edge (F.object i.name) (F.object j.name) a.payload (p.interpretation a.site) =
      some ⟨F.arrow a,F.support a⟩ := by
  rw [recorded,DiagramReader.share_eq]
  exact s.at_edge a h

#print axioms DiagramReader.share_eq
#print axioms lookup
#print axioms mapAt

end NamedGraph.Selection
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes
