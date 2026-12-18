module

public import Mettapedia.CategoryTheory.IndFunctoriality
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# A cocone with vertex in the diagram

A commuting family of routes to one object of a diagram gives a particularly
simple colimit calculation. The map from that object into the colimit has a
section, and the composite in the opposite order is the image of the route
from the chosen object to itself. This endomorphism can be a nontrivial
idempotent.

Commutativity in the interpretation proves filteredness of the quotient
of the indexing category by equality of the interpreted arrows. The original
indexing category may still have parallel arrows that cannot be equalized.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v w z

/-- Routes in the indexing category whose images form a cocone. -/
structure CoconeInDiagram {J : Type u} [Category.{w} J]
    {C : Type z} [Category.{v} C] (D : J ⥤ C) where
  tip : J
  route : ∀ i, i ⟶ tip
  commutes : ∀ {i j : J} (f : i ⟶ j), D.map f ≫ D.map (route j) = D.map (route i)

namespace CoconeInDiagram

variable {J : Type u} [Category.{w} J] {C : Type z} [Category.{v} C] {D : J ⥤ C}

/-- Commutativity only has to be checked on the declared generators. -/
def ofGenerators {P : MorphismProperty J}
    (generated : ∀ {i j : J} (f : i ⟶ j), P.multiplicativeClosure f)
    (tip : J) (r : ∀ i, i ⟶ tip)
    (commutes : ∀ {i j : J} (f : i ⟶ j), P f → D.map f ≫ D.map (r j) = D.map (r i)) :
    CoconeInDiagram D where
  tip := tip
  route := r
  commutes := by
    intro i j f
    induction generated f with
    | of g h => exact commutes g h
    | id => simp
    | comp_of g h _ hg ih => rw [D.map_comp, Category.assoc, commutes h hg, ih]

variable (p : CoconeInDiagram D)

theorem idempotent : D.map (p.route p.tip) ≫ D.map (p.route p.tip) = D.map (p.route p.tip) :=
  p.commutes (p.route p.tip)

def cocone : Cocone D where
  pt := D.obj p.tip
  ι :=
    { app := fun i => D.map (p.route i)
      naturality := by
        intro i j f
        simpa using p.commutes f }

def map {E : Type*} [Category* E] (F : C ⥤ E) : CoconeInDiagram (D ⋙ F) where
  tip := p.tip
  route := p.route
  commutes := by
    intro i j f
    simpa using congrArg F.map (p.commutes f)

include p in
/-- Equalizing the images is sufficient for the quotient shape. -/
theorem filteredQuotient : IsFiltered (_root_.CategoryTheory.Quotient D.homRel) where
  nonempty := ⟨⟨p.tip⟩⟩
  cocone_objs i j :=
    ⟨⟨p.tip⟩, (Quotient.functor D.homRel).map (p.route i.as),
      (Quotient.functor D.homRel).map (p.route j.as), trivial⟩
  cocone_maps := by
    rintro ⟨i⟩ ⟨j⟩ f g
    let Q := Quotient.functor D.homRel
    obtain ⟨a, rfl⟩ := Q.map_surjective (X := i) (Y := j) f
    obtain ⟨b, rfl⟩ := Q.map_surjective (X := i) (Y := j) g
    refine ⟨Q.obj p.tip, Q.map (p.route j), ?_⟩
    rw [← Q.map_comp, ← Q.map_comp]
    apply _root_.CategoryTheory.Quotient.sound
    change D.map _ = D.map _
    rw [D.map_comp, D.map_comp, p.commutes a, p.commutes b]

include p in
/-- Reflection of equality on arrows permits the stronger conclusion. -/
theorem filtered [D.Faithful] : IsFiltered J where
  nonempty := ⟨p.tip⟩
  cocone_objs i j := ⟨p.tip, p.route i, p.route j, trivial⟩
  cocone_maps := by
    intro i j f g
    refine ⟨p.tip, p.route j, D.map_injective ?_⟩
    rw [D.map_comp, D.map_comp, p.commutes f, p.commutes g]

/-- Every realization of this diagram is a retract of the chosen stage. -/
def retract {t : Cocone D} (h : IsColimit t) : Retract t.pt (D.obj p.tip) where
  i := h.desc p.cocone
  r := t.ι.app p.tip
  retract := by
    apply h.hom_ext
    intro j
    erw [h.fac_assoc, Category.comp_id]
    exact t.w (p.route j)

@[reassoc]
lemma route_eq {t : Cocone D} (h : IsColimit t) (j : J) :
    t.ι.app j ≫ (p.retract h).i = D.map (p.route j) :=
  h.fac p.cocone j

/-- A finite family of generating arrows. -/
def generatedBy (edges : List (Σ i j : J, i ⟶ j)) : MorphismProperty J :=
  fun i j f => ⟨i, j, f⟩ ∈ edges

/-- For finitely many objects and generators the certificate is also
necessary. The indexing category can have infinitely many composites. -/
theorem finite_generators_iff [Fintype J] (edges : List (Σ i j : J, i ⟶ j))
    (generates : ∀ {i j : J} (f : i ⟶ j), (generatedBy edges).multiplicativeClosure f) :
    IsFiltered (_root_.CategoryTheory.Quotient D.homRel) ↔ Nonempty (CoconeInDiagram D) := by
  classical
  refine ⟨fun h => ?_, fun ⟨a⟩ => a.filteredQuotient⟩
  let Q := Quotient.functor D.homRel
  let objects := Finset.univ.image Q.obj
  have inside (i : J) : Q.obj i ∈ objects := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let links := edges.map fun e =>
    (⟨Q.obj e.1, Q.obj e.2.1, inside e.1, inside e.2.1, Q.map e.2.2⟩ :
      Σ' (i j : _root_.CategoryTheory.Quotient D.homRel) (_ : i ∈ objects) (_ : j ∈ objects), i ⟶ j)
  obtain ⟨⟨k⟩, r, hr⟩ := IsFiltered.sup_exists objects links.toFinset
  let lift (i : J) : i ⟶ k := Q.preimage (r (inside i))
  refine ⟨ofGenerators generates k lift ?_⟩
  intro i j f gen
  have comm : Q.map f ≫ r (inside j) = r (inside i) := by
    refine hr (inside i) (inside j) ?_
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨i, j, f⟩, gen, rfl⟩)
  have he : Q.map (f ≫ lift j) = Q.map (lift i) := by
    simp only [lift, Q.map_comp, Q.map_preimage]
    exact comm
  rw [← D.map_comp]
  exact (Quotient.functor_map_eq_iff D.homRel _ _).mp he

section Parallel

open WalkingParallelPair

/-- The two generators can have equal actions while remaining distinct
arrows in the original shape. -/
def parallelCone {A B : C} (f : A ⟶ B) : CoconeInDiagram (parallelPair f f) where
  tip := one
  route
    | .zero => WalkingParallelPairHom.left
    | .one => 𝟙 one
  commutes := by
    intro i j g
    cases g with
    | id => simp
    | left | right => exact Category.comp_id _

theorem filtered_only_after_quotient {A B : C} (f : A ⟶ B) :
    IsFiltered (_root_.CategoryTheory.Quotient (parallelPair f f).homRel) ∧
      ¬ IsFiltered WalkingParallelPair := by
  refine ⟨(parallelCone f).filteredQuotient, ?_⟩
  intro h
  obtain ⟨k, a, bad⟩ := h.cocone_maps
    (WalkingParallelPairHom.left : zero ⟶ one) WalkingParallelPairHom.right
  cases a
  change WalkingParallelPairHom.left = WalkingParallelPairHom.right at bad
  cases bad

end Parallel

end CoconeInDiagram

namespace IndDiagram

noncomputable section

variable {C : Type z} [Category.{v} C] {X Y : IndDiagram C}
  (p : CoconeInDiagram X.F) (q : CoconeInDiagram Y.F)

/-- A finite presentation with a commuting cone splits its idempotent
already in the ind-category. -/
def split : Retract X.value (Ind.yoneda.obj (X.F.obj p.tip)) :=
  (p.map Ind.yoneda).retract (colimit.isColimit (X.F ⋙ Ind.yoneda))

/-- A commuting cocone to a member object makes the ind-object
compact, even if the category has infinitely many composite arrows. -/
lemma compact (p : CoconeInDiagram X.F) : IsFinitelyPresentable.{v} X.value :=
  (compact_iff_retract X).mpr ⟨p.tip, ⟨split p⟩⟩

lemma ι_split (i : X.I) :
    X.ι i ≫ (split p).i = Ind.yoneda.map (X.F.map (p.route i)) :=
  (p.map Ind.yoneda).route_eq _ _

/-- The arrow at the two chosen stages, normalized by both idempotents. -/
def atTips (f : X.value ⟶ Y.value) : X.F.obj p.tip ⟶ Y.F.obj q.tip :=
  Ind.yoneda.preimage (X.ι p.tip ≫ f ≫ (split q).i)

lemma atTips_rep (f : X.value ⟶ Y.value) (i : X.I) :
    Represents f i q.tip (X.F.map (p.route i) ≫ atTips p q f) := by
  unfold Represents atTips
  have split_id : (split q).i ≫ Y.ι q.tip = 𝟙 Y.value := (split q).retract
  simp only [Functor.map_comp, Functor.map_preimage, Category.assoc,
    ι_naturality_assoc, split_id, Category.comp_id]

@[reassoc (attr := simp)]
lemma split_ι : (split p).i ≫ X.ι p.tip = 𝟙 X.value :=
  (split p).retract

/-- An arrow at the two tips may always be interpreted by first
projecting the source and finally including the target. -/
def fromTips (a : X.F.obj p.tip ⟶ Y.F.obj q.tip) : X.value ⟶ Y.value :=
  (split p).i ≫ Ind.yoneda.map a ≫ Y.ι q.tip

@[simp]
lemma fromTips_atTips (f : X.value ⟶ Y.value) : fromTips p q (atTips p q f) = f := by
  simp [fromTips, atTips]

lemma atTips_fromTips (a : X.F.obj p.tip ⟶ Y.F.obj q.tip) :
    atTips p q (fromTips p q a) = X.F.map (p.route p.tip) ≫ a ≫ Y.F.map (q.route q.tip) := by
  apply Ind.yoneda.map_injective
  simp only [atTips, fromTips, Functor.map_preimage, Functor.map_comp, Category.assoc]
  rw [← Category.assoc, ι_split, ι_split]

lemma atTips_left (f : X.value ⟶ Y.value) :
    X.F.map (p.route p.tip) ≫ atTips p q f = atTips p q f := by
  apply Ind.yoneda.map_injective
  simp [atTips]

lemma atTips_right (f : X.value ⟶ Y.value) :
    atTips p q f ≫ Y.F.map (q.route q.tip) = atTips p q f := by
  apply Ind.yoneda.map_injective
  simp only [atTips, Functor.map_comp, Functor.map_preimage, ← ι_split q q.tip,
    Category.assoc, split_ι_assoc]

/-- Every morphism is uniquely represented by a tip arrow fixed by
both idempotents. This is the hom formula in the idempotent completion. -/
def tipsEquiv : (X.value ⟶ Y.value) ≃
    {a : X.F.obj p.tip ⟶ Y.F.obj q.tip //
      X.F.map (p.route p.tip) ≫ a = a ∧ a ≫ Y.F.map (q.route q.tip) = a} where
  toFun f := ⟨atTips p q f, atTips_left p q f, atTips_right p q f⟩
  invFun a := fromTips p q a.val
  left_inv := fromTips_atTips p q
  right_inv a := Subtype.ext (by
    change atTips p q (fromTips p q a.val) = a.val
    rw [atTips_fromTips, a.property.2, a.property.1])

@[simp]
lemma atTips_id : atTips p p (𝟙 X.value) = X.F.map (p.route p.tip) := by
  apply Ind.yoneda.map_injective
  rw [atTips, Functor.map_preimage, Category.id_comp, ι_split]

lemma atTips_comp {Z : IndDiagram C} (r : CoconeInDiagram Z.F)
    (f : X.value ⟶ Y.value) (g : Y.value ⟶ Z.value) :
    atTips p r (f ≫ g) = atTips p q f ≫ atTips q r g := by
  apply Ind.yoneda.map_injective
  simp [atTips]

/-- A cocone to one target stage gives a family of representatives
without requiring a function between the indexing categories. -/
def atStage (X Y : IndDiagram C) (k : Y.I)
    (a : ∀ i, X.F.obj i ⟶ Y.F.obj k)
    (commutes : ∀ {i j : X.I} (u : i ⟶ j), X.F.map u ≫ a j = a i) :
    Family X Y where
  stage _ := k
  leg := a
  commutes := fun u => ⟨k, 𝟙 k, 𝟙 k, by rw [commutes u]⟩

/-- Equality can be tested after postcomposing every chosen leg with
the target cocone. The choice of representatives may differ. -/
lemma hom_eq_at_tip (a b : Family X Y) :
    a.hom = b.hom ↔ ∀ i, a.leg i ≫ Y.F.map (q.route (a.stage i)) =
        b.leg i ≫ Y.F.map (q.route (b.stage i)) := by
  rw [Family.hom_eq]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨j, f, g, h⟩
    have same := congrArg (· ≫ Y.F.map (q.route j)) h
    simpa only [Category.assoc, q.commutes] using same
  · intro h
    exact ⟨q.tip, _, _, h⟩

lemma Represents.post {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (h : Represents f i j a) (u : j ⟶ k) :
    Represents f i k (a ≫ Y.F.map u) := by
  simpa [Represents] using h

lemma Represents.pre {f : X.value ⟶ Y.value} {i j : X.I} {k : Y.I}
    {a : X.F.obj j ⟶ Y.F.obj k} (h : Represents f j k a) (u : i ⟶ j) :
    Represents f i k (X.F.map u ≫ a) := by
  unfold Represents at *
  rw [Functor.map_comp, Category.assoc, h, ι_naturality_assoc]

/-- At the same object, two representatives become equal after one
common arrow. Filteredness coequalizes the two initial transports. -/
lemma Represents.equalize {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a b : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (hb : Represents f i j b) :
    ∃ k, ∃ u : j ⟶ k, a ≫ Y.F.map u = b ≫ Y.F.map u := by
  obtain ⟨k, u, v, h⟩ := (hb.iff a).mp ha
  obtain ⟨l, w, eq⟩ := IsFilteredOrEmpty.cocone_maps u v
  refine ⟨l, u ≫ w, ?_⟩
  calc
    _ = b ≫ Y.F.map (v ≫ w) := by
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, h, Category.assoc]
    _ = _ := by rw [eq]

/-- A common target object and compatible routes for a finite fragment.
The chosen object can lie strictly beyond the supplied fragment. -/
lemma routes_for_fragment {J : Type v} [SmallCategory J] [IsFiltered J]
    {B : Type*} [Fintype B] (t : B → J) (links : List (Σ i j : B, t i ⟶ t j)) :
    ∃ k, ∃ u : ∀ i, t i ⟶ k, ∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1 := by
  classical
  let objects := Finset.univ.image t
  have inside (i : B) : t i ∈ objects := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let edges := links.map fun e =>
    (⟨t e.1, t e.2.1, inside e.1, inside e.2.1, e.2.2⟩ :
      Σ' (i j : J) (_ : i ∈ objects) (_ : j ∈ objects), i ⟶ j)
  obtain ⟨k, r, hr⟩ := IsFiltered.sup_exists objects edges.toFinset
  refine ⟨k, fun i => r (inside i), ?_⟩
  intro e mem
  apply hr (inside e.1) (inside e.2.1)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, mem, rfl⟩)

/-- Any finite part of an ind-morphism has simultaneous representatives
at one target stage, commuting with all the edges of that part. Every
source leg landing at a given target stage uses the same continuation.
Those continuations can also be chosen to commute with any prescribed
finite list of transitions between the target stages. -/
lemma common_stage {A B : Type*} [Fintype B] (s : A → X.I) (t : B → Y.I)
    (edges : List (Σ i j : A, s i ⟶ s j)) (links : List (Σ i j : B, t i ⟶ t j))
    (target : A → B) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
    {f : X.value ⟶ Y.value} (rep : ∀ i, Represents f (s i) (t (target i)) (a i)) :
    ∃ k, ∃ u : ∀ i, t i ⟶ k, (∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1) ∧
      ∀ e ∈ edges, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (u (target e.2.1)) =
        a e.1 ≫ Y.F.map (u (target e.1)) := by
  induction edges with
  | nil =>
    obtain ⟨k, u, agree⟩ := routes_for_fragment t links
    exact ⟨k, u, agree, by simp⟩
  | cons e es ih =>
    obtain ⟨k, u, agree, h⟩ := ih
    obtain ⟨l, w, he⟩ :=
      (((rep e.2.1).post (u (target e.2.1))).pre e.2.2).equalize
        ((rep e.1).post (u (target e.1)))
    refine ⟨l, fun i => u i ≫ w, ?_, ?_⟩
    · intro g m
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) (agree g m))
    · rw [List.forall_mem_cons]
      refine ⟨by simpa using he, ?_⟩
      intro g m
      simpa using congrArg (· ≫ Y.F.map w) (h g m)

end

end IndDiagram

end Mettapedia.CategoryTheory
