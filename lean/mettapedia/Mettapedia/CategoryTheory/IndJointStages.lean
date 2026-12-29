module

public import Mettapedia.CategoryTheory.FilteredDetection
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Simultaneous representatives of cocones in an ind-object

Finitely many equations between arrows into a filtered presentation can be tested
at one stage. Each original stage has a single route there, compatible with any
prescribed finite list of transitions. Each equation retains its own domain.

For a diagram `D` with finitely many objects and finitely many generating arrows,
the cocones on `D ⋙ Ind.yoneda` with vertex `Y.value` form the filtered colimit of
the sets of cocones on `D` with vertices `Y.F.obj j`. This calculation requires
no colimit of `D` in the base category. A choice of representatives of the legs
can be retained throughout, including when several legs use the same stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.IndDiagram

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe u v w z s t

noncomputable section

variable {C : Type u} [Category.{v} C] (Y : IndDiagram C)

/-- Every equation, true or false in the ind-object, has the same truth value at
the chosen stage and at every further stage. Parallel prescribed transitions are
allowed. All uses of a vertex share its route. -/
theorem joint_eq_iff {V : Type s} [Finite V] {E : Type t} [Finite E]
    (j : V → Y.I) (links : List (Σ i k : V, j i ⟶ j k))
    (l r : E → V) (T : E → C)
    (a : ∀ e, T e ⟶ Y.F.obj (j (l e))) (b : ∀ e, T e ⟶ Y.F.obj (j (r e))) :
    ∃ k, ∃ p : ∀ i, j i ⟶ k, (∀ d ∈ links, d.2.2 ≫ p d.2.1 = p d.1) ∧
      ∀ e, ∀ m, ∀ g : k ⟶ m,
        Ind.yoneda.map (a e) ≫ Y.ι (j (l e)) = Ind.yoneda.map (b e) ≫ Y.ι (j (r e)) ↔
          a e ≫ Y.F.map (p (l e) ≫ g) = b e ≫ Y.F.map (p (r e) ≫ g) := by
  let := Fintype.ofFinite V
  let H (e : E) := Y.F ⋙ coyoneda.obj (op (T e))
  obtain ⟨k, p, aligned, detect⟩ := detects H j links l r a b
  refine ⟨k, p, aligned, fun e m g => ?_⟩
  rw [Y.eq_iff]
  exact (Types.FilteredColimit.colimit_eq_iff (H e)
    (i := j (l e)) (j := j (r e)) (xi := a e) (xj := b e)).symm.trans (detect e m g)

variable {K : Type w} [Category.{z} K] (D : K ⥤ C)

/-- A strict cocone obtained by extending the specified legs. The routes are
part of the witness. The indexing of target stages can be shared by several
source objects, and can include extra stages used only in the links. -/
structure JointStage {V : Type s} (j : V → Y.I)
    (links : List (Σ i k : V, j i ⟶ j k)) (atVertex : K → V)
    (a : ∀ i, D.obj i ⟶ Y.F.obj (j (atVertex i))) where
  stage : Y.I
  route : ∀ v, j v ⟶ stage
  aligned : ∀ d ∈ links, d.2.2 ≫ route d.2.1 = route d.1
  commutes : ∀ {i k : K} (f : i ⟶ k),
    D.map f ≫ a k ≫ Y.F.map (route (atVertex k)) = a i ≫ Y.F.map (route (atVertex i))

variable {Y D} {V : Type s} {j : V → Y.I} {links : List (Σ i k : V, j i ⟶ j k)}
  {atVertex : K → V} {a : ∀ i, D.obj i ⟶ Y.F.obj (j (atVertex i))}

/-- The strict cocone at the receiving stage. -/
def JointStage.legs (b : Y.JointStage D j links atVertex a) :
    D ⟶ (Functor.const K).obj (Y.F.obj b.stage) where
  app i := a i ≫ Y.F.map (b.route (atVertex i))
  naturality := by
    intro i k f
    simpa using b.commutes f

/-- A cocone at a stage induces a cocone with vertex the ind-object. -/
def stageLegs (Y : IndDiagram C) (D : K ⥤ C) (k : Y.I)
    (b : D ⟶ (Functor.const K).obj (Y.F.obj k)) :
    D ⋙ Ind.yoneda ⟶ (Functor.const K).obj Y.value where
  app i := Ind.yoneda.map (b.app i) ≫ Y.ι k
  naturality := by
    intro i i' f
    have h : D.map f ≫ b.app i' = b.app i := by simp
    change Ind.yoneda.map (D.map f) ≫ Ind.yoneda.map (b.app i') ≫ Y.ι k =
      (Ind.yoneda.map (b.app i) ≫ Y.ι k) ≫ 𝟙 Y.value
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, h]

/-- Passing to the joint stage preserves each original representative. -/
theorem JointStage.rep (b : Y.JointStage D j links atVertex a) (i : K) :
    (Y.stageLegs D b.stage b.legs).app i =
      Ind.yoneda.map (a i) ≫ Y.ι (j (atVertex i)) := by
  change Ind.yoneda.map (a i ≫ Y.F.map (b.route (atVertex i))) ≫ Y.ι b.stage = _
  rw [Functor.map_comp, Category.assoc, ι_naturality]

/-- Commutation up to eventual equality on the generators suffices, even if
the generators have infinitely many composites. -/
theorem jointStage_of_generators [Finite V] (links : List (Σ i k : V, j i ⟶ j k))
    (edges : List (Σ i k : K, i ⟶ k))
    (generates : ∀ {i k : K} (f : i ⟶ k),
      (CoconeInDiagram.generatedBy edges).multiplicativeClosure f)
    (ok : ∀ {i k : K} (f : i ⟶ k), CoconeInDiagram.generatedBy edges f →
      Y.EventuallyEqual (D.map f ≫ a k) (a i)) :
    Nonempty (Y.JointStage D j links atVertex a) := by
  let Edge := {e : Σ i k : K, i ⟶ k // e ∈ edges}
  have : Finite Edge := (List.finite_toSet edges).to_subtype
  obtain ⟨k, p, aligned, detect⟩ := Y.joint_eq_iff j links
    (fun e : Edge => atVertex e.val.2.1) (fun e => atVertex e.val.1)
    (fun e => D.obj e.val.1) (fun e => D.map e.val.2.2 ≫ a e.val.2.1)
    (fun e => a e.val.1)
  have holds {i i' : K} (f : i ⟶ i') (h : CoconeInDiagram.generatedBy edges f) :
      D.map f ≫ a i' ≫ Y.F.map (p (atVertex i')) = a i ≫ Y.F.map (p (atVertex i)) := by
    have hit := (detect ⟨⟨_, _, f⟩, h⟩ k (𝟙 k)).mp ((Y.eq_iff _ _).mpr (ok f h))
    simpa only [Category.comp_id, Category.assoc] using hit
  refine ⟨⟨k, p, aligned, ?_⟩⟩
  intro i i' f
  induction generates f with
  | of g h => exact holds g h
  | id => simp
  | comp_of g h _ hg ih => rw [D.map_comp, Category.assoc, holds h hg, ih]

section Finite

variable {J : Type w} [SmallCategory J] [FinCategory J]

/-- A finite generating list for a finite category. -/
def allArrows (J : Type w) [SmallCategory J] [FinCategory J] :
    List (Σ i k : J, i ⟶ k) := Finset.univ.toList

theorem allArrows_generate {i k : J} (f : i ⟶ k) :
    (CoconeInDiagram.generatedBy (allArrows J)).multiplicativeClosure f :=
  .of f (by simp [CoconeInDiagram.generatedBy, allArrows])

/-- A finite source category can use all of its arrows as generators. -/
theorem jointStage [Finite V] (D : J ⥤ C) (j : V → Y.I)
    (links : List (Σ i k : V, j i ⟶ j k)) (atVertex : J → V)
    (a : ∀ i, D.obj i ⟶ Y.F.obj (j (atVertex i)))
    (ok : ∀ {i k : J} (f : i ⟶ k), Y.EventuallyEqual (D.map f ≫ a k) (a i)) :
    Nonempty (Y.JointStage D j links atVertex a) :=
  jointStage_of_generators links (allArrows J) allArrows_generate (fun f _ => ok f)

/-- Every finite diagram of source stages of an ind-morphism has a strict
representative, using exactly the legs selected by the family. -/
theorem Family.jointStage {X : IndDiagram C} (b : Family X Y) (q : J ⥤ X.I)
    (links : List (Σ i k : J, b.stage (q.obj i) ⟶ b.stage (q.obj k))) :
    ∃ s : Y.JointStage (q ⋙ X.F) (fun i => b.stage (q.obj i)) links (fun i => i)
        (fun i => b.leg (q.obj i)),
      ∀ i, Represents b.hom (q.obj i) s.stage (s.legs.app i) := by
  obtain ⟨s⟩ := IndDiagram.jointStage (Y := Y) (q ⋙ X.F)
    (fun i => b.stage (q.obj i)) links (fun i => i) (fun i => b.leg (q.obj i))
    (fun f => b.commutes (q.map f))
  exact ⟨s, fun i => (b.rep (q.obj i)).post (s.route i)⟩

end Finite

variable (Y D)

/-- The comparison cocone for the filtered diagram of sets of cocones on `D`. -/
def stagedCocones : Cocone (Y.F ⋙ D.cocones) where
  pt := (D ⋙ Ind.yoneda).cocones.obj Y.value
  ι :=
    { app := fun k => ↾fun b => Y.stageLegs D k b
      naturality := by
        intro i k f
        apply ConcreteCategory.hom_ext
        intro b
        apply NatTrans.ext
        funext x
        change Ind.yoneda.map (b.app x ≫ Y.F.map f) ≫ Y.ι k =
          Ind.yoneda.map (b.app x) ≫ Y.ι i
        rw [Functor.map_comp, Category.assoc, ι_naturality] }

/-- Two strict cocones at the same stage becoming equal at the limit can
already be made equal by a single transition. Only the objects need be finite. -/
theorem equalize_stageLegs [Finite K] (k : Y.I)
    (a b : D ⟶ (Functor.const K).obj (Y.F.obj k))
    (h : Y.stageLegs D k a = Y.stageLegs D k b) :
    ∃ m, ∃ p : k ⟶ m, ∀ i, a.app i ≫ Y.F.map p = b.app i ≫ Y.F.map p := by
  obtain ⟨m, p, _, detect⟩ := Y.joint_eq_iff (fun _ : Unit => k) []
    (fun _ : K => ()) (fun _ => ()) D.obj a.app b.app
  refine ⟨m, p (), fun i => ?_⟩
  simpa only [Category.comp_id] using (detect i m (𝟙 m)).mp (NatTrans.congr_app h i)

/-- Cocones with a finitely generated shape factor through one stage of the
presentation. -/
theorem factor_cocone [Finite K] (edges : List (Σ i k : K, i ⟶ k))
    (generates : ∀ {i k : K} (f : i ⟶ k),
      (CoconeInDiagram.generatedBy edges).multiplicativeClosure f)
    (c : D ⋙ Ind.yoneda ⟶ (Functor.const K).obj Y.value) :
    ∃ k, ∃ b : D ⟶ (Functor.const K).obj (Y.F.obj k), Y.stageLegs D k b = c := by
  choose j a rep using fun i => Y.factor (x := D.obj i) (c.app i)
  have ok {i k : K} (f : i ⟶ k) (_ : CoconeInDiagram.generatedBy edges f) :
      Y.EventuallyEqual (D.map f ≫ a k) (a i) := by
    rw [← Y.eq_iff, Functor.map_comp, Category.assoc, rep, rep]
    simpa using c.naturality f
  obtain ⟨s⟩ := jointStage_of_generators (Y := Y) (D := D) (j := j)
    (atVertex := id) (a := a) [] edges generates ok
  exact ⟨s.stage, s.legs, NatTrans.ext (funext fun i => (s.rep i).trans (rep i))⟩

/-- Mapping a finitely generated diagram into an ind-object gives the
filtered colimit of its stagewise cocone sets. -/
def stagedCoconesIsColimitOfGenerators [Finite K] (edges : List (Σ i k : K, i ⟶ k))
    (generates : ∀ {i k : K} (f : i ⟶ k),
      (CoconeInDiagram.generatedBy edges).multiplicativeClosure f) :
    IsColimit (Y.stagedCocones D) :=
  Types.FilteredColimit.isColimitOf' _ _ (by
    intro c
    obtain ⟨k, b, rep⟩ := Y.factor_cocone D edges generates c
    exact ⟨k, b, rep.symm⟩) (by
    intro k a b h
    obtain ⟨m, p, same⟩ := Y.equalize_stageLegs D k a b h
    exact ⟨m, p, NatTrans.ext (funext same)⟩)

/-- In particular, the calculation holds for all finite categories,
including those with parallel arrows. -/
def stagedCoconesIsColimit {J : Type w} [SmallCategory J] [FinCategory J] (D : J ⥤ C) :
    IsColimit (Y.stagedCocones D) :=
  Y.stagedCoconesIsColimitOfGenerators D (allArrows J) allArrows_generate

/-- Cocones at different stages have equal images precisely when a single pair
of transition maps makes every component agree. -/
theorem stageLegs_eq_iff {J : Type w} [SmallCategory J] [FinCategory J] (D : J ⥤ C)
    {i j : Y.I} (a : D ⟶ (Functor.const J).obj (Y.F.obj i))
    (b : D ⟶ (Functor.const J).obj (Y.F.obj j)) :
    Y.stageLegs D i a = Y.stageLegs D j b ↔
      ∃ k, ∃ p : i ⟶ k, ∃ q : j ⟶ k, ∀ x, a.app x ≫ Y.F.map p = b.app x ≫ Y.F.map q := by
  refine (Types.FilteredColimit.isColimit_eq_iff _ (Y.stagedCoconesIsColimit D)
    (i := i) (j := j) (xi := a) (xj := b)).trans ?_
  refine exists_congr fun k => exists_congr fun p => exists_congr fun q => ?_
  exact ⟨fun h x => NatTrans.congr_app h x, fun h => NatTrans.ext (funext h)⟩

#print axioms joint_eq_iff
#print axioms jointStage_of_generators
#print axioms Family.jointStage
#print axioms stagedCoconesIsColimit
#print axioms stageLegs_eq_iff

/-! ## Why finite observations matter

At stage `k` a counter starting at `n` reads `n - k`. Each counter eventually
reads zero. All counters in a finite family reach zero together, whereas no
stage handles all natural starting values.
-/

namespace Countdown

/-- Every step of the chain decrements each counter down to zero. -/
def counters : ℕ ⥤ Type where
  obj _ := ℕ
  map {i j} _ := ↾fun n => n - (j - i)
  map_id i := ConcreteCategory.hom_ext _ _ fun n => by
    change n - (i - i) = n
    simp
  map_comp {i j k} p q := ConcreteCategory.hom_ext _ _ fun n => by
    change n - (k - i) = n - (j - i) - (k - j)
    have := leOfHom p
    have := leOfHom q
    omega

abbrev target : IndDiagram (Type) where
  I := ℕ
  F := counters

/-- A family of observations, each asking for one counter. -/
abbrev questions (A : Type) : Discrete A ⥤ Type := (Functor.const _).obj Unit

def reading (n : ℕ) : Unit ⟶ counters.obj 0 := ↾fun _ => n

def readings {A : Type} (f : A → ℕ) :
    questions A ⟶ (Functor.const _).obj (counters.obj 0) :=
  Discrete.natTrans fun i => reading (f i.as)

/-- Pointwise equality in the ind-object holds for every family. -/
theorem same {A : Type} (f : A → ℕ) :
    target.stageLegs (questions A) 0 (readings f) =
      target.stageLegs (questions A) 0 (readings (fun _ => 0)) := by
  apply NatTrans.ext
  funext i
  let n := f i.as
  change Ind.yoneda.map (reading n) ≫ target.ι 0 =
    Ind.yoneda.map (reading 0) ≫ target.ι 0
  rw [target.eq_iff]
  refine ⟨n, homOfLE (Nat.zero_le n), homOfLE (Nat.zero_le n),
    ConcreteCategory.hom_ext _ _ fun _ => ?_⟩
  change n - (n - 0) = 0 - (n - 0)
  simp

/-- One arrow suffices for any finite family, with its original representatives. -/
theorem finite_joint {A : Type} [Finite A] (f : A → ℕ) :
    ∃ k : ℕ, ∃ p : (0 : ℕ) ⟶ k,
      ∀ i, reading (f i) ≫ counters.map p = reading 0 ≫ counters.map p := by
  obtain ⟨k, p, eq⟩ := target.equalize_stageLegs (questions A) 0 _ _ (same f)
  exact ⟨k, p, fun i => eq (Discrete.mk i)⟩

/-- The colimit assertion fails for the infinite discrete shape. At whatever
stage is proposed, the counter starting one higher still reads one. -/
theorem infinite_not_colimit : ¬ Nonempty (IsColimit (target.stagedCocones (questions ℕ))) := by
  rintro ⟨h⟩
  obtain ⟨k, p, q, eq⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h
    (i := 0) (j := 0) (xi := readings (fun n => n)) (xj := readings (fun _ => 0))).mp
      (same (fun n => n))
  have hit := ConcreteCategory.congr_hom (NatTrans.congr_app eq (Discrete.mk (k + 1))) ()
  have apart (m : ℕ) : m + 1 - (m - 0) ≠ 0 - (m - 0) := by omega
  exact apart k hit

#print axioms finite_joint
#print axioms infinite_not_colimit

end Countdown

end

end Mettapedia.CategoryTheory.IndDiagram
