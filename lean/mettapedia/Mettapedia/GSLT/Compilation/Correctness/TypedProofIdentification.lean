module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofCoreflection

/-!
# Detecting all formal maps by their action on proof occurrences

Over each stage take two copies of every proof occurrence and
identify the copies on a chosen finite selection. This construction
is functorial even when the underlying map identifies occurrences.

There are two maps from the original diagram. They have the same
action on every realized event, since a singleton selection can always
identify its copies. The maps are equal as ind-morphisms precisely
when each source stage has finite image after some further transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.FinitePowerset.Selection (along route)

noncomputable section

open scoped Classical

variable {X : IndDiagram Family}

namespace Copies

abbrev Name (s : Index X) :=
  {z : (X.F.obj s.base).Original × Bool // z.1 ∈ members s → z.2 = false}

def pair (s : Index X) : Family :=
  ⟨(X.F.obj s.base).stage,Name s,fun z => (X.F.obj s.base).entry z.val.1.val⟩

abbrev base {s : Index X} (x : (pair s).Original) : (X.F.obj s.base).Original :=
  x.val.val.1

abbrev side {s : Index X} (x : (pair s).Original) : Bool := x.val.val.2

theorem same {s : Index X} {x y : (pair s).Original}
    (first : base x = base y) (second : side x = side y) : x = y :=
  Subtype.ext (Subtype.ext (Prod.ext first second))

def tag (s : Index X) (p : (X.F.obj s.base).Original) (b : Bool) : (pair s).Original :=
  ⟨⟨(p,if p ∈ members s then false else b),fun h => ite_eq_left h⟩,p.property⟩

theorem marked {s : Index X} (x : (pair s).Original) (inside : base x ∈ members s) :
    side x = false := x.val.property inside

theorem tagged (s : Index X) (p : (X.F.obj s.base).Original) (b : Bool) :
    side (tag s p b) = if p ∈ members s then false else b := rfl

def images {s t : Index X} (r : s ⟶ t) : pair s ⟶ pair t where
  pick x := tag t ((X.F.map r.base).pick (base x)) (side x)
  valid := by
    obtain ⟨m,acts⟩ := (X.F.map r.base).valid
    exact ⟨m,fun x => acts (base x)⟩

theorem identity (s : Index X) : images (𝟙 s) = 𝟙 (pair s) := by
  apply Arrow.ext
  funext x
  change tag s ((X.F.map (𝟙 s.base)).pick (base x)) (side x) = x
  rw [X.F.map_id]
  refine same rfl ?_
  change side (tag s (base x) (side x)) = side x
  rw [tagged]
  split
  · exact (marked x (by assumption)).symm
  · rfl

theorem compose {s t u : Index X} (a : s ⟶ t) (b : t ⟶ u) :
    images (a ≫ b) = images a ≫ images b := by
  apply Arrow.ext
  funext x
  let y := (X.F.map a.base).pick (base x)
  let z := (X.F.map b.base).pick y
  change tag u ((X.F.map (a.base ≫ b.base)).pick (base x)) (side x) =
    tag u z (side (tag t y (side x)))
  rw [X.F.map_comp]
  refine same rfl ?_
  change side (tag u z (side x)) = side (tag u z (side (tag t y (side x))))
  rw [tagged,tagged,tagged]
  by_cases seen : y ∈ members t
  · have also : z ∈ members u := along b y seen
    simp only [ite_eq_left also]
  · rw [ite_eq_right seen]

abbrev target (X : IndDiagram Family) : IndDiagram Family where
  I := Index X
  F := {obj := pair,map := images,map_id := identity,map_comp := compose}

def display (D : Fragments X) : Fragments (target X) where
  display s := ⟨fun x => (D.display s.base).context (base x),
    fun x => (D.display s.base).checked (base x)⟩

abbrev empty (i : X.I) : Index X := ⟨i,(∅ : Finset (X.F.obj i).Original)⟩

def initial (b : Bool) (i : X.I) : X.F.obj i ⟶ pair (empty i) where
  pick p := tag (empty i) p b
  valid := ⟨Interpretation.identity,fun p => Interpretation.ident p.property⟩

theorem side_initial (b : Bool) (i : X.I) (p : (X.F.obj i).Original) :
    side ((initial b i).pick p) = b :=
  (tagged (empty i) p b).trans (ite_eq_right (Finset.notMem_empty _))

def lift (b : Bool) (X : IndDiagram Family) : IndDiagram.Family X (target X) where
  stage := empty
  leg := initial b
  commutes {i j} r := by
    let u : empty i ⟶ empty j := route r (fun x mem => (Finset.notMem_empty x mem).elim)
    refine ⟨empty j,𝟙 _,u,?_⟩
    rw [(target X).F.map_id,Category.comp_id]
    apply Arrow.ext
    funext p
    change tag (empty j) ((X.F.map r).pick p) b =
      tag (empty j) ((X.F.map r).pick p) (side ((initial b i).pick p))
    rw [side_initial]

theorem identifies (X : IndDiagram Family) :
    replay.carry (lift true X).hom = replay.carry (lift false X).hom := by
  funext e
  obtain ⟨i,p,rfl⟩ := replay.representative X e
  rw [replay.carry_at ((lift true X).rep i),replay.carry_at ((lift false X).rep i)]
  let x := (X.F.obj i).issued.symm p
  let s : Index X := ⟨i,({x} : Finset (X.F.obj i).Original)⟩
  let r : empty i ⟶ s := route (𝟙 i) (fun y h => (Finset.notMem_empty y h).elim)
  apply (replay.equal_iff _ _ _).mpr
  refine ⟨s,r,r,congrArg (pair s).issued ?_⟩
  change tag s ((X.F.map (𝟙 i)).pick x) (side ((initial true i).pick x)) =
    tag s ((X.F.map (𝟙 i)).pick x) (side ((initial false i).pick x))
  rw [X.F.map_id]
  refine same rfl ?_
  have mem : x ∈ members s := Finset.mem_singleton_self _
  exact ((tagged s x _).trans (ite_eq_left mem)).trans ((tagged s x _).trans (ite_eq_left mem)).symm

theorem finite (same : (lift true X).hom = (lift false X).hom) :
    FiniteImages X := by
  intro i
  obtain ⟨s,a,b,eq⟩ := (IndDiagram.Family.hom_eq (lift true X) (lift false X)).mp same i
  let u : i ⟶ s.base := a.base
  let v : i ⟶ s.base := b.base
  refine ⟨s.base,u,(members s).finite_toSet.subset ?_⟩
  rintro _ ⟨p,rfl⟩
  change (X.F.map u).pick p ∈ members s
  have merged := congrArg (fun f : X.F.obj i ⟶ pair s => side (f.pick p)) eq
  change side (tag s ((X.F.map u).pick p) (side ((initial true i).pick p))) =
    side (tag s ((X.F.map v).pick p) (side ((initial false i).pick p))) at merged
  rw [tagged,tagged,side_initial,side_initial] at merged
  by_contra absent
  rw [ite_eq_right absent] at merged
  split at merged <;> contradiction

#print axioms compose
#print axioms identifies
#print axioms finite

end Copies

variable (D : Fragments X)

theorem faithful_iff :
    (∀ {Y : IndDiagram Family} (E : Fragments Y), Function.Injective (D.compile E)) ↔
      FiniteImages X := by
  constructor
  · intro detect
    exact Copies.finite (detect (Copies.display D)
      ((D.maps_iff _ _ _).mpr (Copies.identifies X)))
  · intro finite _ E
    exact (D.compile_bijective E finite).injective

theorem bijective_iff :
    (∀ {Y : IndDiagram Family} (E : Fragments Y), Function.Bijective (D.compile E)) ↔
      FiniteImages X :=
  ⟨fun h => D.faithful_iff.mp (fun E => (h E).injective),
    fun finite _ E => D.compile_bijective E finite⟩

theorem epi_iff : Epi D.project.hom ↔ FiniteImages X := by
  constructor
  · intro epi
    apply D.faithful_iff.mp
    intro Y E f g same
    exact (cancel_epi D.project.hom).mp
      ((D.square E f).symm.trans ((congrArg (E.toFamily D.diagram) same).trans (D.square E g)))
  · intro small
    let _ := D.iso_iff.mpr small
    infer_instance

/-- An intrinsic description of the objects on which restriction to
finite proof tables preserves every formal distinction. -/
def RepresentableByTables (X : IndDiagram Family) :=
  ∃ P : IndDiagram Table.Object, Nonempty ((IndDiagram.mapDiagram Table.underlying P).value ≅ X.value)

include D in
theorem finite_iff_representable : FiniteImages X ↔ RepresentableByTables X := by
  constructor
  · intro small
    let _ := D.iso_iff.mpr small
    exact ⟨D.diagram,⟨asIso D.project.hom⟩⟩
  · rintro ⟨P,⟨e⟩⟩
    obtain ⟨g,factors,_⟩ := D.universal P e.hom
    apply D.epi_iff.mp
    constructor
    intro B f h same
    apply (cancel_epi e.hom).mp
    rw [← factors,Category.assoc,Category.assoc,same]

include D in
theorem invariant {Y : IndDiagram Family} (E : Fragments Y) (e : X.value ≅ Y.value) :
    FiniteImages X ↔ FiniteImages Y := by
  rw [D.finite_iff_representable,E.finite_iff_representable]
  exact ⟨fun ⟨P,⟨f⟩⟩ => ⟨P,⟨f ≪≫ e⟩⟩,fun ⟨P,⟨g⟩⟩ => ⟨P,⟨g ≪≫ e.symm⟩⟩⟩

include D in
theorem cofinal_iff {J : Type} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I) [p.Final] :
    FiniteImages (X.reindex p) ↔ FiniteImages X :=
  (D.reindex p).invariant D (X.reindexIso p)

#print axioms epi_iff
#print axioms finite_iff_representable
#print axioms invariant
#print axioms cofinal_iff
#print axioms faithful_iff
#print axioms bijective_iff

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
