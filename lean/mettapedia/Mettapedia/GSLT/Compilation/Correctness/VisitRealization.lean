module

public import Mettapedia.CategoryTheory.IndRealization
public import Mettapedia.GSLT.Compilation.Correctness.VisitEvents

/-!
# Realization of typed observations over filtered presentations

One may first compile and realize the observations, or realize the
observations of the declared language first. The comparison is a
bijection natural in ind-morphisms. The record of terms and positions
left after erasure is also natural. It is an executable untyped event
only when the declaration needed at the selected frame survives.
The retained formation choices matter for event equality, even when
both endpoint terms have already merged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realize realizeIso descend descendIso ι_descend
  Represents extend extendNat extendNatIso realize_natural mapDiagram mapHom)
open Structural.Event (executed)

namespace Event

variable (valid : ∀ {A}, Event A → Prop)
  (carried : ∀ {A B : System} (f : A ⟶ B) (e : Event A), valid e → valid (e.act f))

include carried in
def family : System ⥤ Type where
  obj A := {e : Event A // valid e}
  map f := TypeCat.ofHom fun p => ⟨p.val.act f,carried f p.val p.property⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (act_id p.val)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (act_comp f g p.val)

def declared := family source carry
def emitted := family program run

def compilation : declared ≅ emitted :=
  NatIso.ofComponents (fun _ =>
    { hom := TypeCat.ofHom fun p => ⟨p.val,p.val.program_iff.mpr p.property⟩
      inv := TypeCat.ofHom fun p => ⟨p.val,p.val.program_iff.mp p.property⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ => rfl)

/-- Records remember the terms, address and proof tree. They do not
on their own authorize a step through that address. -/
def records : Stage ⥤ Type where
  obj _ := Structural.Event
  map f := TypeCat.ofHom (Structural.Event.act f)
  map_id A := ConcreteCategory.hom_ext _ _ (Structural.Event.act_id A)
  map_comp f g := ConcreteCategory.hom_ext _ _ (Structural.Event.act_comp f g)

def forget : emitted ⟶ underlying ⋙ records where
  app _ := TypeCat.ofHom fun p => p.val.raw
  naturality _ _ _ := rfl

noncomputable section

def compiled :
    extend declared (canonical declared) ≅ extend emitted (canonical emitted) :=
  extendNatIso (canonical _) (canonical _) compilation

def erased :
    extend emitted (canonical emitted) ⟶
      extend (underlying ⋙ records) (canonical (underlying ⋙ records)) :=
  extendNat (canonical _) (canonical _) forget

variable (X : IndDiagram System)

abbrev Stated := colimit (X.F ⋙ declared)
abbrev Checked := colimit (X.F ⋙ emitted)
abbrev Raw := colimit (X.F ⋙ underlying ⋙ records)

def compare : Stated X ≃ Checked X :=
  (realizeIso (canonical _) (canonical _) compilation X).toEquiv

def projectRaw : Checked X → Raw X :=
  realize (canonical _) (canonical _) forget X

def input (i : X.I) (p : declared.obj (X.F.obj i)) : Stated X :=
  colimit.ι (X.F ⋙ declared) i p

def submitted (i : X.I) (p : emitted.obj (X.F.obj i)) : Checked X :=
  colimit.ι (X.F ⋙ emitted) i p

theorem compare_at (i : X.I) (p : declared.obj (X.F.obj i)) :
    compare X (input X i p) = submitted X i (compilation.hom.app _ p) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_realize (canonical _) (canonical _) compilation.hom X i) p

theorem raw_at (i : X.I) (p : emitted.obj (X.F.obj i)) :
    projectRaw X (submitted X i p) =
      colimit.ι (X.F ⋙ underlying ⋙ records) i (forget.app _ p) :=
  ConcreteCategory.congr_hom (IndDiagram.ι_realize (canonical _) (canonical _) forget X i) p

theorem equal_iff {i j : X.I} (p : emitted.obj (X.F.obj i)) (q : emitted.obj (X.F.obj j)) :
    submitted X i p = submitted X j q ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        p.val.act (X.F.map a) = q.val.act (X.F.map b) := by
  unfold submitted
  rw [Types.FilteredColimit.colimit_eq_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => Subtype.ext_iff

/-- An arbitrary cofinal reindexing retains the same certificates. -/
def cofinal {J : Type} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I) [p.Final] :
    Checked (X.reindex p) ≃ Checked X :=
  (descendIso emitted (canonical _ _) (canonical _ _) (X.reindexIso p)).toEquiv

theorem cofinal_at {J : Type} [SmallCategory J] [IsFiltered J] (p : J ⥤ X.I) [p.Final]
    (j : J) (e : emitted.obj (X.F.obj (p.obj j))) :
    cofinal X p (submitted (X.reindex p) j e) = submitted X (p.obj j) e := by
  have equation := ι_descend emitted (canonical _ (X.reindex p)) (canonical _ X)
    (X.reindex_rep p j)
  rw [emitted.map_id,Category.id_comp] at equation
  exact ConcreteCategory.congr_hom equation e

variable {X} {Y : IndDiagram System}

def move (f : X.value ⟶ Y.value) : Checked X → Checked Y :=
  descend emitted (canonical _ X) (canonical _ Y) f

def send (f : X.value ⟶ Y.value) : Stated X → Stated Y :=
  descend declared (canonical _ X) (canonical _ Y) f

theorem move_at {f : X.value ⟶ Y.value} {i j} {a : X.F.obj i ⟶ Y.F.obj j}
    (h : Represents f i j a) (p : emitted.obj (X.F.obj i)) :
    move f (submitted X i p) = submitted Y j (emitted.map a p) :=
  ConcreteCategory.congr_hom (ι_descend emitted (canonical _ X) (canonical _ Y) h) p

theorem natural (f : X.value ⟶ Y.value) (e : Stated X) :
    compare Y (send f e) = move f (compare X e) :=
  ConcreteCategory.congr_hom (realize_natural (canonical _) (canonical _) compilation.hom f) e

theorem raw_natural (f : X.value ⟶ Y.value) (e : Checked X) :
    projectRaw Y (move f e) =
      descend (underlying ⋙ records) (canonical _ X) (canonical _ Y) f (projectRaw X e) :=
  ConcreteCategory.congr_hom (realize_natural (canonical _) (canonical _) forget f) e

#print axioms compiled
#print axioms equal_iff
#print axioms cofinal_at
#print axioms natural
#print axioms raw_natural

end
end Event
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
