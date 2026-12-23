module

public import Mettapedia.CategoryTheory.IndRelationComponents

/-!
# Transport between components with branching growth

A witness for an ind-morphism is a proof on a representative leg.
Splitting a witness for a composite only uses the ability to extend
the final proof to a comparison stage. Joining two witnesses requires
more. The proof at which the first leg arrived may differ from the
one at which the second leg departed. Absorption in the middle diagram
makes either representative usable.

The two directions require neither a choice of one image along each
transition nor functionality of those transitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v

variable {C : Type u} [Category.{v} C]
variable (R : LaxRelFunctor.{v} C) {X Y Z : IndDiagram C}

open Presentation (Components)

/-- A finite witness before passage to components. -/
def Tracks (f : X.value ⟶ Y.value) (p : Components R X) (q : Components R Y) : Prop :=
  ∃ (i : X.I) (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j) (x : R.obj (X.F.obj i))
    (y : R.obj (Y.F.obj j)),
    Represents f i j a ∧ R.component X i x = p ∧ R.component Y j y = q ∧ R.rel a x y

/-- Two representatives at one source stage yield the same set of
destination components. Only a final proof must be able to advance. -/
theorem leg_iff (sy : R.Serial Y) {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k}
    (ha : Represents f i j a) (hb : Represents f i k b) (x : R.obj (X.F.obj i))
    (q : Components R Y) (fa : ∀ {l : Y.I} (u : j ⟶ l), R.Exact a (Y.F.map u))
    (fb : ∀ {l : Y.I} (u : k ⟶ l), R.Exact b (Y.F.map u)) :
    (∃ y, R.rel a x y ∧ R.component Y j y = q) ↔
      ∃ z, R.rel b x z ∧ R.component Y k z = q := by
  obtain ⟨l,u,v,e⟩ := (hb.iff a).mp ha
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨t,r⟩ := sy u y
    have m := R.rel_comp _ _ h r
    rw [e] at m
    obtain ⟨z,s,w⟩ := fb v _ _ m
    exact ⟨z,s,(R.component_step v w).trans (R.component_step u r).symm⟩
  · rintro ⟨z,s,rfl⟩
    obtain ⟨t,w⟩ := sy v z
    have m := R.rel_comp _ _ s w
    rw [← e] at m
    obtain ⟨y,h,r⟩ := fa u _ _ m
    exact ⟨y,h,(R.component_step u r).trans (R.component_step v w).symm⟩

namespace Strict

variable {R : LaxRelFunctor.{v} C} (H : R.Strict)

theorem via_leg (ax : R.Absorbs X) (sy : R.Serial Y)
    {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (x : R.obj (X.F.obj i))
    (q : Components R Y) :
    q ∈ H.members sy (H.send f (H.single ax (R.component X i x))) ↔
      ∃ y, R.rel a x y ∧ R.component Y j y = q := by
  rw [H.single_component, H.send_pack ha, H.members_pack]
  exact ⟨fun ⟨y,e,w⟩ => ⟨y,(R.mem_direct_singleton _ _ _).mp e,w⟩,
    fun ⟨y,e,w⟩ => ⟨y,(R.mem_direct_singleton _ _ _).mpr e,w⟩⟩

theorem tracks_iff (ax : R.Absorbs X) (sy : R.Serial Y)
    (f : X.value ⟶ Y.value) (p : Components R X) (q : Components R Y) :
    R.Tracks f p q ↔ q ∈ H.members sy (H.send f (H.single ax p)) := by
  constructor
  · rintro ⟨i,j,a,x,y,ha,rfl,rfl,r⟩
    exact (H.via_leg ax sy ha _ _).mpr ⟨y,r,rfl⟩
  · obtain ⟨i,x,rfl⟩ := R.exists_component p
    obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f i
    intro mem
    obtain ⟨y,r,eq⟩ := (H.via_leg ax sy ha _ _).mp mem
    exact ⟨i,j,a,x,y,ha,rfl,eq,r⟩

include H

theorem tracks_at (ax : R.Absorbs X) (sy : R.Serial Y)
    {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a)
    (x : R.obj (X.F.obj i)) (q : Components R Y) :
    R.Tracks f (R.component X i x) q ↔ ∃ y, R.rel a x y ∧ R.component Y j y = q :=
  (H.tracks_iff ax sy f _ _).trans (H.via_leg ax sy ha x q)

/-- In an identity witness the source can be read at its original stage.
No absorption condition is needed for this particular arrow. -/
theorem tracks_id (sx : R.Serial X) (p q : Components R X) :
    R.Tracks (𝟙 X.value) p q ↔ p = q := by
  constructor
  · rintro ⟨i,j,a,x,y,ha,rfl,rfl,r⟩
    obtain ⟨z,s,t⟩ := (R.leg_iff sx ha (IndDiagram.represents_id X i) x _
      (fun _ => H.factor _ _) (fun _ => H.factor _ _)).mp ⟨y,r,rfl⟩
    rw [H.normal _ _ _ s]
    exact t
  · rintro rfl
    obtain ⟨i,x,rfl⟩ := R.exists_component p
    exact ⟨i,i,𝟙 _,x,x,IndDiagram.represents_id _ _,rfl,rfl,R.rel_id _ x⟩

theorem split (sz : R.Serial Z) {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {p : Components R X} {r : Components R Z} (hit : R.Tracks (f ≫ g) p r) :
    ∃ q, R.Tracks f p q ∧ R.Tracks g q r := by
  obtain ⟨i,l,c,x,w,hc,rfl,rfl,hit⟩ := hit
  obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f i
  obtain ⟨k,b,hb⟩ := IndDiagram.exists_rep g j
  obtain ⟨z,h,t⟩ := (R.leg_iff sz hc (ha.comp hb) x _
    (fun _ => H.factor _ _) (fun _ => H.factor _ _)).mp ⟨w,hit,rfl⟩
  obtain ⟨y,s,u⟩ := H.factor _ _ _ _ h
  exact ⟨_,⟨i,j,a,x,y,ha,rfl,rfl,s⟩,⟨j,k,b,y,z,hb,rfl,t,u⟩⟩

theorem join (ay : R.Absorbs Y) (sz : R.Serial Z)
    {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {p : Components R X} {q : Components R Y} {r : Components R Z}
    (first : R.Tracks f p q) (next : R.Tracks g q r) : R.Tracks (f ≫ g) p r := by
  obtain ⟨i,j,a,x,y,ha,rfl,rfl,hit⟩ := first
  obtain ⟨k,b,hb⟩ := IndDiagram.exists_rep g j
  obtain ⟨z,h,t⟩ := (H.tracks_at ay sz hb y r).mp next
  exact ⟨i,k,a ≫ b,x,z,ha.comp hb,rfl,t,R.rel_comp _ _ hit h⟩

theorem tracks_comp (ay : R.Absorbs Y) (sz : R.Serial Z)
    (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value)
    (p : Components R X) (r : Components R Z) :
    R.Tracks (f ≫ g) p r ↔ ∃ q, R.Tracks f p q ∧ R.Tracks g q r :=
  ⟨H.split sz, fun ⟨_,s,t⟩ => H.join ay sz s t⟩

end Strict
end Mettapedia.CategoryTheory.LaxRelFunctor
