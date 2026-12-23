module

public import Mettapedia.GSLT.Compilation.Correctness.Families.TableOffers
public import Mettapedia.GSLT.Compilation.Correctness.Families.Diagrams

/-!
# The successor diagram of a growing table

The arrow at an index goes from the table of this index to the table of
its successor. Its label keeps the vocabulary fixed. The offers change
the available judgments. The common receiving stage for a finite
selection can be arbitrarily far along the chain.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable (ν : Names)

def point (file : String) (n : Nat) : Atom := .expression [.symbol "stage-at",number n,
  .expression [.symbol "stage",text file,text ν.theory,.expression [.symbol "relations",table ν n]]]

def entry (file : String) (n : Nat) : Vertex :=
  ⟨[n],⟨file,ν.theory,.expression [.symbol "relations",table ν n]⟩⟩

theorem point_read (file : String) (n : Nat) :
    vertex (point ν file n) = .ok (entry ν file n) := by
  rw [point,vertex]
  simp only [vertex,natural_number,text,entry,bind,Except.bind,pure,Except.pure]

/-- The arrow at an index. -/
def arrowRow (file : String) (n : Nat) : Atom :=
  .expression [.symbol "arrow",point ν file n,
    .expression [.symbol "to",point ν file (n+1),label n]]

/-- All indices may be used. The hypotheses here are the actual
admission of the offers and the finite support of the client's query. -/
theorem correspondence (base : Submission) (v : Nat → Offer base)
    (accepted : ∀ i, request ν base i = .ok (v i))
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (sites : List (Successors.graph label).Index) (ne : sites ≠ []) (links : List Nat)
    (inside : (Successors.index label).Inside sites.toFinset links)
    {V : Type} {m : Nat} (src : V → sites.toFinset)
    (claim : V → base.Claim) (hs : Fin m → List V) (goals : Fin m → V) :
    let P := Successors.index label
    let s := diagram ν base v accepted
    let F := s.diagram (Successors.graph label).free
    let D := (P.diagram (Successors.graph label).free (Successors.supported label) F
      (s.respects (Successors.graph label).free)).F ⋙ systems
    let atLimit := fun i => InferenceTheory.inject D (P.project.obj (src i).val) (claim i)
    let holds := ∀ i, (InferenceTheory.ambient D).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ n answer, issue P F sites ne links src claim hs goals n = some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
      (s.input k).Witnessed ∧
      Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs)) :=
  (diagram ν base v accepted).correspondence X a prior (Successors.graph label).free
    (Successors.supported label) sites ne links src claim hs goals inside

#print axioms correspondence

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.GrowingTable
