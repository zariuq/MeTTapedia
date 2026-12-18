module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredInterpretations

/-!
# Filtered occurrence fibres for changing interpretations

A stage comparison can now use a defined operation or a direct template
in either leg. Two occurrences agree precisely when the two actual
proof transformations return the same event at a subsequent stage.
In particular, coincident term images alone cannot identify two
witnesses. The fibre comparison holds for every filtered diagram.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Interpretations

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational (EventSpan)
open ProofRelevant (ExactTranslation)
open Structural (Event)

variable {A B C : Object}

abbrev Evidence (H : Stage → Event → Prop) (A : Object) := {e : Event // H A.stage e}

def Available (H : Stage → Event → Prop) :=
  ∀ {A B : Object} (f : A ⟶ B) (e : Event), H A.stage e →
    ∃ p, f.val.event e = some p ∧ H B.stage p ∧
      p.start = f.val.term e.start ∧ p.finish = f.val.term e.finish

section

variable {H : Stage → Event → Prop} (h : Available H)

/-- The selected image comes from the executable action. Its
definedness follows by induction on the interpretation. -/
def send (f : A ⟶ B) (e : Evidence H A) : Evidence H B := by
  have someValue : (f.val.event e.val).isSome := by
    obtain ⟨p,hp,_⟩ := h f e.val e.property
    exact Option.isSome_iff_exists.mpr ⟨p,hp⟩
  refine ⟨(f.val.event e.val).get someValue,?_⟩
  obtain ⟨p,hp,valid,_⟩ := h f e.val e.property
  have eq := Option.some.inj ((Option.some_get someValue).trans hp)
  exact eq.symm ▸ valid

theorem sent (f : A ⟶ B) (e : Evidence H A) :
    f.val.event e.val = some (send h f e).val :=
  (Option.some_get _).symm

theorem boundaries (f : A ⟶ B) (e : Evidence H A) :
    ((send h f e).val.start,(send h f e).val.finish) =
      (f.val.term e.val.start,f.val.term e.val.finish) := by
  obtain ⟨p,hp,_,left,right⟩ := h f e.val e.property
  have eq := Option.some.inj ((sent h f e).symm.trans hp)
  rw [eq,left,right]

def events : Object ⥤ Type where
  obj := Evidence H
  map f := TypeCat.ofHom (send h f)
  map_id A := ConcreteCategory.hom_ext _ _ fun e =>
    Subtype.ext (Option.some.inj (sent h (𝟙 A) e).symm)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e => by
    apply Subtype.ext
    apply Option.some.inj
    refine (sent h (f ≫ g) e).symm.trans ?_
    change (f.val.event e.val).bind g.val.event = some (send h g (send h f e)).val
    rw [sent h f e]
    exact sent h g (send h f e)

end

theorem declared : Available Event.source :=
  fun f e => f.property.carries e

theorem replayed : Available Event.program :=
  fun f e => f.property.program e

def written : EventSpan source where
  events := events declared
  endpoints _ p := (p.val.start,p.val.finish)
  natural f p := boundaries declared f p
  covers A x y := by
    refine Iff.trans ?_ (Event.source_iff A.stage x y)
    exact ⟨fun ⟨p,eq⟩ => ⟨_,p.property,eq⟩,fun ⟨e,h,eq⟩ => ⟨⟨e,h⟩,eq⟩⟩

def executed : EventSpan emitted where
  events := events replayed
  endpoints _ p := (p.val.start,p.val.finish)
  natural f p := boundaries replayed f p
  covers A x y := by
    refine Iff.trans ?_ ((Event.source_iff A.stage x y).trans (A.stage.fires_iff x y).symm)
    exact ⟨fun ⟨p,eq⟩ => ⟨_,(Event.check_iff _ _).mp p.property,eq⟩,
      fun ⟨e,h,eq⟩ => ⟨⟨e,(Event.check_iff _ _).mpr h⟩,eq⟩⟩

def correspondence : written.events ≅ executed.events :=
  NatIso.ofComponents (fun A =>
    { hom := TypeCat.ofHom fun p => ⟨p.val,(Event.check_iff A.stage _).mpr p.property⟩
      inv := TypeCat.ofHom fun p => ⟨p.val,(Event.check_iff A.stage _).mp p.property⟩
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

noncomputable def realized (X : IndDiagram Object) :
    ExactTranslation (written.realized X) (executed.realized X) :=
  written.comparison executed comparison correspondence (fun _ _ => rfl) X

theorem agree (X : IndDiagram Object) {i j : X.I}
    (a : Evidence Event.program (X.F.obj i)) (b : Evidence Event.program (X.F.obj j)) :
    executed.atStage X i a = executed.atStage X j b ↔
      ∃ (k : X.I) (p : i ⟶ k) (q : j ⟶ k),
        (X.F.map p).val.event a.val = (X.F.map q).val.event b.val := by
  rw [executed.equal_iff X a b]
  refine exists_congr fun k => exists_congr fun p => exists_congr fun q => ?_
  rw [sent replayed (X.F.map p) a,sent replayed (X.F.map q) b]
  exact ⟨fun eq => congrArg (fun x : Evidence Event.program (X.F.obj k) => some x.val) eq,
    fun eq => Subtype.ext (Option.some.inj eq)⟩

/-- Receiver equality at one stage can destroy an earlier distinction.
A proof of distinctness in the growing system has to exclude *all*
later identifications. -/
theorem separate (X : IndDiagram Object) {i : X.I}
    (a b : Evidence Event.program (X.F.obj i)) :
    executed.atStage X i a ≠ executed.atStage X i b ↔
      ∀ (k : X.I) (p : i ⟶ k), (X.F.map p).val.event a.val ≠ (X.F.map p).val.event b.val := by
  constructor
  · intro no k p eq
    exact no ((agree X a b).mpr ⟨k,p,p,eq⟩)
  · intro later eq
    obtain ⟨k,p,q,same⟩ := (agree X a b).mp eq
    obtain ⟨l,r,paths⟩ := IsFilteredOrEmpty.cocone_maps p q
    apply later l (p ≫ r)
    calc
      _ = (X.F.map (q ≫ r)).val.event b.val := by
        rw [X.F.map_comp,X.F.map_comp]
        exact congrArg (fun x => x.bind (X.F.map r).val.event) same
      _ = _ := by rw [paths]

#print axioms realized
#print axioms agree
#print axioms separate

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Interpretations
