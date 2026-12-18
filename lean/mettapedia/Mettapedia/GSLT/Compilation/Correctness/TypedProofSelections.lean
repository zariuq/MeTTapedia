module

public import Mettapedia.CategoryTheory.FiniteStageSelections
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofCodes

/-!
# Finite proof tables over a changing language

Choose an authored stage and finitely many of its proof occurrences.
The Grothendieck construction combines movement between stages
with inclusion of extra proofs. Its projection remembers the original
occurrence at each selected slot. Equality of finite maps is eventual
agreement after transporting the original occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.FinitePowerset (Selection)
open Mettapedia.CategoryTheory.FinitePowerset.Selection (along lift_pair)
open Display (restrict)

noncomputable section

open scoped Classical

structure Fragments (X : IndDiagram Family) where
  display : ∀ i, Display (X.F.obj i)

namespace Fragments

abbrev Index (X : IndDiagram Family) := Selection (X.F ⋙ declared)

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)

abbrev members (s : Index X) : Finset (X.F.obj s.base).Original := s.fiber

abbrev table (s : Index X) := (D.display s.base).table (members s)

abbrev name (s : Index X) := (D.display s.base).name (members s)

def inclusion (s : Index X) : (D.table s).family ⟶ X.F.obj s.base :=
  ⟨D.name s,Interpretation.identity,fun p => Interpretation.ident p.property⟩

theorem injective (s : Index X) : Function.Injective (D.name s) :=
  (D.display s.base).injective _

def part {s : Index X} {t : Index Y} (f : X.F.obj s.base ⟶ Y.F.obj t.base)
    (inside : ∀ p ∈ members s, f.pick p ∈ members t) : D.table s ⟶ E.table t :=
  (D.display s.base).arrow (E.display t.base) _ _ (restrict f) inside

theorem included {s : Index X} {t : Index Y} (f : X.F.obj s.base ⟶ Y.F.obj t.base)
    (inside : ∀ p ∈ members s, f.pick p ∈ members t) :
    (D.part E f inside).hom ≫ E.inclusion t = D.inclusion s ≫ f := by
  apply Arrow.ext
  funext p
  exact (D.display s.base).arrows (E.display t.base) _ _ (restrict f) inside p

def system : Index X ⥤ Table.Object where
  obj := D.table
  map r := D.part D (X.F.map r.base) (along r)
  map_id s := by
    apply InducedCategory.hom_ext
    apply Arrow.ext
    have eq := D.included D (s := s) (t := s) (X.F.map (𝟙 s.base)) (along (𝟙 s))
    conv_rhs at eq => rw [X.F.map_id,Category.comp_id]
    exact funext fun p => D.injective s (congrArg (fun f => Arrow.pick f p) eq)
  map_comp {s t u} a b := by
    apply InducedCategory.hom_ext
    apply Arrow.ext
    have eq := D.included D (s := s) (t := u) (X.F.map (a.base ≫ b.base)) (along (a ≫ b))
    have same := D.included D (s := s) (t := t) (X.F.map a.base) (along a)
    have last := D.included D (s := t) (t := u) (X.F.map b.base) (along b)
    conv_rhs at eq => rw [X.F.map_comp,← Category.assoc,← same,Category.assoc,← last,← Category.assoc]
    exact funext fun p => D.injective u (congrArg (fun f => Arrow.pick f p) eq)

abbrev diagram : IndDiagram Table.Object where
  I := Index X
  F := D.system

theorem natural {s t : Index X} (r : s ⟶ t) :
    (D.system.map r).hom ≫ D.inclusion t = D.inclusion s ≫ X.F.map r.base :=
  D.included D (X.F.map r.base) (along r)

theorem sent {s t : Index X} (r : s ⟶ t) (p : (D.table s).family.Original) :
    D.name t ((D.system.map r).hom.pick p) = (X.F.map r.base).pick (D.name s p) :=
  congrArg (fun f => Arrow.pick f p) (D.natural r)

abbrev underlying := IndDiagram.mapDiagram Table.underlying D.diagram

def project : IndDiagram.Family D.underlying X where
  stage s := s.base
  leg s := D.inclusion s
  commutes {s t} r := by
    refine ⟨t.base,𝟙 _,r.base,?_⟩
    rw [X.F.map_id,Category.comp_id]
    exact D.natural r

theorem project_at (s : Index X) :
    IndDiagram.Represents D.project.hom s s.base (D.inclusion s) :=
  D.project.rep s

variable {B : Table.Object}

def receive (s : Index X) (a : B ⟶ D.table s) :
    Ind.yoneda.obj B.family ⟶ X.value :=
  Ind.yoneda.map (a.hom ≫ D.inclusion s) ≫ X.ι s.base

theorem receive_comp {A : Table.Object} (s : Index X) (a : A ⟶ B) (b : B ⟶ D.table s) :
    D.receive s (a ≫ b) = Ind.yoneda.map a.hom ≫ D.receive s b := by
  change Ind.yoneda.map ((a.hom ≫ b.hom) ≫ _) ≫ _ = _
  rw [Category.assoc,Functor.map_comp,Category.assoc]
  rfl

theorem receive_iff {s t : Index X} (a : B ⟶ D.table s) (b : B ⟶ D.table t) :
    D.receive s a = D.receive t b ↔ D.diagram.EventuallyEqual a b := by
  rw [receive,receive,X.eq_iff]
  constructor
  · rintro ⟨k,u,v,eq⟩
    obtain ⟨zs,first,last,rfl,rfl⟩ := lift_pair (P := X.F ⋙ declared) (s := s) (t := t) u v
    let stage : Index X := ⟨k,zs⟩
    refine ⟨stage,first,last,InducedCategory.hom_ext ?_⟩
    apply Arrow.ext
    have same : (a.hom ≫ (D.system.map first).hom) ≫ D.inclusion stage =
        (b.hom ≫ (D.system.map last).hom) ≫ D.inclusion stage := by
      erw [Category.assoc,D.natural,Category.assoc (f := b.hom),D.natural,
        ← Category.assoc,← Category.assoc (f := b.hom)]
      exact eq
    exact funext fun p => D.injective stage (congrArg (fun f => Arrow.pick f p) same)
  · rintro ⟨k,u,v,eq⟩
    refine ⟨k.base,u.base,v.base,?_⟩
    erw [Category.assoc,D.natural u |>.symm,Category.assoc (f := b.hom),D.natural v |>.symm,
      ← Category.assoc,← Category.assoc (f := b.hom)]
    exact congrArg (fun r => InducedCategory.Hom.hom r ≫ D.inclusion k) eq

#print axioms diagram
#print axioms project
#print axioms receive_iff

end Fragments
end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
