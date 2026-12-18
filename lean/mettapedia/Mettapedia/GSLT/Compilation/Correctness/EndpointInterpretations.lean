module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementCertificates
public import Mettapedia.GSLT.Compilation.Correctness.SymbolMapSupport
public import Mettapedia.GSLT.Control.OperationSupport

/-!
# Effective equality at the operational observation

Each arrow can carry a proof transformer. The observation here
compares its action on terms. Two routes may therefore commute
on endpoints and still select different proofs. A claim about the
proof itself requires comparing those selections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (OperationSupport)
open Structural (Event)
open Structural.Table (unrestricted)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)


abbrev view (A : Stage) := operational (unrestricted A)

abbrev Object := InducedCategory OperationalTheory view

abbrev here (A : Object) : Stage := unrestricted A

def forget : Object ⥤ Language where
  obj A := here A
  map f := InducedCategory.homMk f.hom
  map_id _ := InducedCategory.hom_ext rfl
  map_comp _ _ := InducedCategory.hom_ext rfl

abbrev original := forget ⋙ source
abbrev emitted := forget ⋙ program

def natural : original ≅ emitted :=
  NatIso.ofComponents (fun A => (here A).comparison) (fun _ => OperationalTranslation.ext rfl)

noncomputable def lifted : IndDiagram.lift original ≅ IndDiagram.lift emitted :=
  IndDiagram.liftFunctor.mapIso natural

variable {A B C : Object}

abbrev proofMap (A B : Object) :=
  Interpretations.Arrow (Interpretations.Object.mk (here A)) (Interpretations.Object.mk (here B))

def endpoints (f : proofMap A B) : A ⟶ B :=
  InducedCategory.homMk (Interpretations.source.map f)

structure Supported (f : A ⟶ B) where
  proof : proofMap A B
  same : f = endpoints proof
  finite : OperationSupport f.hom.mapTerm

namespace Supported

variable {f g : A ⟶ B} {h : B ⟶ C}

def identity (A : Object) : Supported (𝟙 A) :=
  ⟨⟨.identity,.identity _⟩,InducedCategory.hom_ext (OperationalTranslation.ext rfl),.identity⟩

def compose (a : Supported f) (b : Supported h) : Supported (f ≫ h) where
  proof := ⟨a.proof.val.thenDo b.proof.val,.compose a.proof.property b.proof.property⟩
  same := (congrArg₂ (fun x y => x ≫ y) a.same b.same).trans
    (InducedCategory.hom_ext (OperationalTranslation.ext rfl))
  finite := a.finite.comp b.finite

def compare (a : Supported f) (b : Supported g) := a.finite.equal b.finite

theorem compare_iff (a : Supported f) (b : Supported g) : a.compare b ↔ f = g := by
  unfold compare
  erw [OperationSupport.equal_iff]
  exact ⟨fun h => InducedCategory.hom_ext (OperationalTranslation.ext h),fun eq => eq ▸ rfl⟩

theorem carries (a : Supported f) {e : Event} (ok : Event.program (here A) e) :
    ∃ p, a.proof.val.event e = some p ∧ Event.program (here B) p ∧
      p.start = f.hom.mapTerm e.start ∧ p.finish = f.hom.mapTerm e.finish := by
  obtain ⟨w,seen,valid,start,finish⟩ := a.proof.property.program e ok
  refine ⟨w,seen,valid,?_⟩
  rw [a.same]
  exact ⟨start,finish⟩

end Supported

def equality : ArrowEquality Object where
  Support := Supported
  ident := Supported.identity
  combine a b := a.compose b
  compare := Supported.compare
  exact := Supported.compare_iff

abbrev Arrow (A B : Object) := equality.Arrow A B

def checked (f : proofMap A B) (ok : OperationSupport f.val.term) : Arrow A B :=
  ⟨endpoints f,f,rfl,ok⟩

def symbols (A B : Object) (d : Structural.Table) : Option (Arrow A B) :=
  match seen : d.interpret A B with
  | none => none
  | some f =>
    let p : proofMap A B := ⟨.structural f,.symbols f⟩
    let s := d.finite seen
    some (checked p (.symbolic f.presentation.symbols s.names
      (fun x hy => (Prod.mk.inj (Prod.mk.inj (s.fixes x hy)).2).1)))

def expression (A B : Object) (d : HeadRule.Specification) : Option (Arrow A B) := do
  let accepted ← d.inspect A B
  let p : proofMap A B := ⟨.interpreted (here B) accepted.val,.operation accepted.property⟩
  return checked p (.templates accepted.val.images)

def permutation (A B : Object) (old new : String) : Option (Arrow A B) := do
  let m ← ReplacementInterpretations.select A B old new
  if ok : m.rawFrames then some (checked (m.arrow ok) (.templates m.image.action)) else none

inductive Label where
  | symbols (table : Structural.Table)
  | expression (images : HeadRule.Specification)
  | permutation (old new : String)

def read (A B : Object) : Label → Option (Arrow A B)
  | .symbols d => symbols A B d
  | .expression d => expression A B d
  | .permutation old new => permutation A B old new

#print axioms lifted
#print axioms Supported.compare_iff
#print axioms Supported.carries

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint
