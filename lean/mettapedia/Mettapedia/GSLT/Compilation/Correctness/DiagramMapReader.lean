module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramMapSearch

/-!
# Reading maps between independently presented diagrams

Each source vertex specifies a receiving vertex and an interpretation
of its language there. The receiving search can move all these images
further before the squares commute. A successful answer determines
one map of the ind-objects. Composing the finite representatives
represents the categorical composite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.Computability.PrefixEnumeration (Enumeration)

universe u

variable {E T U W B : Type} {n m k : Nat}
  {D : Scheme n E} {R : Scheme m T} {L : Scheme k U}
  {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {X : D.Checked (test := test)} {Y : R.Checked (test := test)}
  {Z : L.Checked (test := test)}

namespace Family

def identity (X : D.Checked (test := test)) : Family X X where
  target := id
  action _ := ⟨𝟙 _,test.ident _⟩

def comp (a : Family X Y) (b : Family Y Z) : Family X Z where
  target := b.target ∘ a.target
  action i := ⟨(a.action i).1 ≫ (b.action (a.target i)).1,
    test.combine (a.action i).2 (b.action (a.target i)).2⟩

theorem identity_rep (X : D.Checked (test := test)) :
    (identity X).represents (𝟙 X.diagram.value) :=
  fun i => IndDiagram.represents_id X.diagram (D.index.project.obj i)

theorem comp_rep {a : Family X Y} {b : Family Y Z}
    {f : X.diagram.value ⟶ Y.diagram.value} {g : Y.diagram.value ⟶ Z.diagram.value}
    (l : a.represents f) (r : b.represents g) :
    (a.comp b).represents (f ≫ g) :=
  fun i => (l i).comp (r (a.destination i))

end Family

structure CertifiedMap (X : D.Checked (test := test)) (Y : R.Checked (test := test)) where
  family : Family X Y
  rank : Nat
  valid : family.ready rank

namespace CertifiedMap

variable (f : CertifiedMap X Y) (g : CertifiedMap Y Z)

noncomputable def hom : X.diagram.value ⟶ Y.diagram.value :=
  (f.family.ready_iff.mp ⟨_,f.valid⟩).choose

theorem represents : f.family.represents f.hom :=
  (f.family.ready_iff.mp ⟨_,f.valid⟩).choose_spec.1

theorem comp : (f.family.comp g.family).represents (f.hom ≫ g.hom) :=
  Family.comp_rep f.represents g.represents

theorem equal (h : CertifiedMap X Y) :
    (∃ i, f.family.same h.family i) ↔ f.hom = h.hom :=
  f.family.same_iff h.family f.represents h.represents

end CertifiedMap

structure Translation (n m : Nat) (W : Type) where
  target : Fin (n+1) → Fin (m+1)
  terms : Fin (n+1) → W

namespace Translation

variable (d : Translation n m W) (read : DiagramReader B W test)
  (X : D.Checked (test := test)) (Y : R.Checked (test := test))

def select (positions : Fin (n+1) → Nat) : Option (Family X Y) :=
  let candidates := fun i =>
    read.edge (X.reading.object i) (Y.reading.object (d.target i)) (d.terms i) (positions i)
  (assemble candidates).map (Family.mk d.target)

def present (positions : Fin (n+1) → Nat) (rank : Nat) : Option (CertifiedMap X Y) := do
  let f ← d.select read X Y positions
  if ready : f.ready rank then return ⟨f,rank,ready⟩ else none

def codes (n : Nat) : Enumeration ((Fin (n+1) → Nat) × Nat) :=
  (Enumeration.finite (B := fun _ : Fin (n+1) => Nat) (fun _ => .encodable Nat)).product
    (.encodable Nat)

def search (rank : Nat) : Option (CertifiedMap X Y) :=
  ((codes n).atRank rank).bind fun c => d.present read X Y c.1 c.2

abbrev Choice :=
  ∀ i, test.Arrow (X.reading.object i) (Y.reading.object (d.target i))

def written (action : d.Choice X Y) :=
  ∀ i, ∃ level, read.edge (X.reading.object i) (Y.reading.object (d.target i))
    (d.terms i) level = some (action i)

theorem search_iff (action : d.Choice X Y) :
    (∃ k p, d.search read X Y k = some p ∧ p.family = ⟨d.target,action⟩) ↔
      d.written read X Y action ∧
        ∃! f, (⟨d.target,action⟩ : Family X Y).represents f := by
  constructor
  · rintro ⟨k,p,h,eq⟩
    refine ⟨?_,eq ▸ (p.family.ready_iff.mp ⟨_,p.valid⟩)⟩
    obtain ⟨⟨positions,r⟩,_,issued⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,seen,good⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨choices,checked,rfl⟩ := Option.map_eq_some_iff.mp seen
    split at good
    · cases good
      cases eq
      exact fun i => ⟨_,(assemble_iff _ _).mp checked i⟩
    · contradiction
  · rintro ⟨each,unique⟩
    choose positions seen using each
    let a : Family X Y := ⟨d.target,action⟩
    have readAt : d.select read X Y positions = some a :=
      Option.map_eq_some_iff.mpr ⟨action,(assemble_iff _ _).mpr seen,rfl⟩
    obtain ⟨r,accepted⟩ := a.ready_iff.mpr unique
    obtain ⟨k,offered⟩ := (codes n).reaches (positions,r)
    refine ⟨k,⟨a,r,accepted⟩,?_,rfl⟩
    simp [search,present,offered,readAt,accepted]

#print axioms search_iff
#print axioms CertifiedMap.comp
#print axioms CertifiedMap.equal

end Translation
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme
