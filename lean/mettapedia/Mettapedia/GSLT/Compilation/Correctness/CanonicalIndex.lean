module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedSearch

/-!
# The canonical listed presentation of a category

Take every arrow as a generator. Offer pairs of finite words precisely
when their composites agree. Thus every small category with effectively
numbered arrows has a presentation by ordinary read-back words and
explicit path equations. Its quotient is equivalent to the original
category. A smaller generating graph with its own equation listing can
be used directly, even when equality in the quotient is undecidable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Control.ListedStageRoutes (readRoute generated_reads)
open Mettapedia.CategoryTheory (IndDiagram)

universe u v

variable (J : Type u) [SmallCategory J] [Encodable (Edge J)]

/-- Identity arrows already enumerate the objects. -/
@[instance_reducible] def vertices : Encodable (Paths J) :=
  Encodable.ofLeftInverse (fun i => (⟨i,i,𝟙 (show J from i)⟩ : Edge J))
    (fun p => p.1) (fun _ => rfl)

scoped instance : DecidableEq (Paths J) :=
  @Encodable.decidableEqOfEncodable _ (vertices J)

def endAt (i : Paths J) (word : List Nat) : Option (Edge J) :=
  (readRoute (Edge.listing J) i word).map fun x =>
    ⟨i,x.1,(pathComposition J).map x.2⟩

abbrev Code (J : Type u) := Paths J × List Nat × List Nat

def proposed (c : Code J) : Option (Equation (Paths J)) := by
  letI : DecidableEq (Edge J) := Encodable.decidableEqOfEncodable _
  exact match endAt J c.1 c.2.1, endAt J c.1 c.2.2 with
    | some f,some g => if f = g then some ⟨c.1,f.2.1,c.2.1,c.2.2⟩ else none
    | _,_ => none

def equations (n : Nat) : Option (Equation (Paths J)) :=
  letI := vertices J
  (Encodable.decode n : Option (Code J)).bind (proposed J)

def presentation : Presentation (Paths J) := ⟨Edge.listing J,equations J⟩

theorem free : (presentation J).Free := Edge.free (equations J)

theorem offered (c : Code J) : ∃ n, equations J n = proposed J c := by
  let _ := vertices J
  exact ⟨Encodable.encode c,by simp [equations]⟩

theorem relation : (presentation J).relation = pathsHomRel J := by
  funext i j f g
  apply propext
  change _ ↔ (pathComposition J).map f = (pathComposition J).map g
  constructor
  · rintro ⟨n,l,r,law,left,right⟩
    change equations J n = some _ at law
    obtain ⟨⟨k,a,b⟩,_,eq⟩ := Option.bind_eq_some_iff.mp law
    unfold proposed at eq
    split at eq
    · split at eq
      · rename_i first second firstRead secondRead same
        have both : endAt J k a = endAt J k b := firstRead.trans
          ((congrArg some same).trans secondRead.symm)
        obtain ⟨eqStart,_,eqL,eqR⟩ := Equation.mk.inj (Option.some.inj eq)
        change k = i at eqStart
        change a = l at eqL
        change b = r at eqR
        subst k a b
        unfold endAt at both
        change readRoute (Edge.listing J) i l = some ⟨j,f⟩ at left
        change readRoute (Edge.listing J) i r = some ⟨j,g⟩ at right
        rw [left,right] at both
        exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj both)).2)).2
      · contradiction
    · contradiction
  · intro same
    obtain ⟨l,left⟩ := generated_reads ((free J).generated f)
    obtain ⟨r,right⟩ := generated_reads ((free J).generated g)
    obtain ⟨n,eq⟩ := offered J (i,l,r)
    refine ⟨n,l,r,?_,left,right⟩
    change equations J n = some _
    change readRoute (Edge.listing J) i l = some ⟨j,f⟩ at left
    change readRoute (Edge.listing J) i r = some ⟨j,g⟩ at right
    rw [eq]
    change composePath f = composePath g at same
    simp [proposed,endAt,left,right,same]

theorem respects : (presentation J).Respects (pathComposition J) := by
  intro i j f g eq
  rw [relation] at eq
  exact eq

def back : Quotient (presentation J).relation ⥤ J :=
  _root_.CategoryTheory.Quotient.lift _ (pathComposition J) (respects J)

instance back_equivalence : (back J).IsEquivalence := by
  have lift (R : HomRel (Paths J)) (r : ∀ i j (p q : i ⟶ j),
      R p q → (pathComposition J).map p = (pathComposition J).map q)
      (same : R = pathsHomRel J) :
      (_root_.CategoryTheory.Quotient.lift R (pathComposition J) r).IsEquivalence := by
    subst R
    exact inferInstanceAs (quotientPathsEquiv J).functor.IsEquivalence
  exact lift _ (respects J) (relation J)

theorem supported_iff : (presentation J).Supported ↔ IsFiltered J :=
  ((presentation J).filtered_iff (free J)).symm.trans
    (IsFiltered.iff_of_equivalence (back J).asEquivalence)

#print axioms relation
#print axioms back_equivalence
#print axioms supported_iff

section Maps

variable {C : Type v} [Category.{u} C]

theorem respects_map (F : J ⥤ C) :
    (presentation J).Respects (pathComposition J ⋙ F) :=
  fun i j f g eq => congrArg F.map (respects J i j f g eq)

variable [IsFiltered J]

theorem supported : (presentation J).Supported :=
  (supported_iff J).mpr inferInstance

/-- This equivalence has a section on objects given by literal
one-letter paths on the generators. -/
instance quotientFiltered : IsFiltered (Quotient (presentation J).relation) :=
  (presentation J).filtered (free J) (supported J)

variable (X : IndDiagram C) [Encodable (Edge X.I)]

noncomputable section

def named : IndDiagram C :=
  (presentation X.I).diagram (free X.I) (supported X.I) (pathComposition X.I ⋙ X.F)
    (respects_map X.I X.F)

def display :
    (named X).F ≅ (X.reindex (back X.I)).F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain ⟨e,rfl⟩ := (presentation X.I).project.map_surjective (X := i) (Y := j) f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Presenting the index by generators and equations preserves the
ind-object, with no change of the represented language at any stage. -/
def diagramIso : (named X).value ≅ X.value :=
  Limits.HasColimit.isoOfNatIso (Functor.isoWhiskerRight (display X) Ind.yoneda) ≪≫
    X.reindexIso (back X.I)

theorem at_origin (i : X.I) :
    IndDiagram.Represents (diagramIso X).hom ((presentation X.I).project.obj i) i (𝟙 _) := by
  let k := (presentation X.I).project.obj i
  have first : IndDiagram.Represents (X := named X) (Y := X.reindex (back X.I))
      (Limits.HasColimit.isoOfNatIso (Functor.isoWhiskerRight (display X) Ind.yoneda)).hom
      k k (𝟙 _) := by
    unfold IndDiagram.Represents
    exact (Limits.HasColimit.ι_isoOfNatIso_hom
      (Functor.isoWhiskerRight (display X) Ind.yoneda) k).symm
  have eq := first.comp (X.reindex_rep (back X.I) k)
  erw [Category.id_comp] at eq
  exact eq

/-- The inverse equivalence sends each original stage to the very
same object viewed as a vertex of the presentation. -/
theorem inverse_origin (i : X.I) :
    IndDiagram.Represents (diagramIso X).inv i ((presentation X.I).project.obj i) (𝟙 _) := by
  let k := (presentation X.I).project.obj i
  have move : (named X).ι k ≫ (diagramIso X).hom = X.ι i := by
    have e := (at_origin X i).symm
    erw [Ind.yoneda.map_id,Category.id_comp] at e
    exact e
  unfold IndDiagram.Represents
  erw [Ind.yoneda.map_id,Category.id_comp,← move,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

end
end Maps

#print axioms diagramIso
#print axioms at_origin
#print axioms inverse_origin

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical
