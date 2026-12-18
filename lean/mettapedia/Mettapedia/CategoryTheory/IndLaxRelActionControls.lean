module

public import Mettapedia.CategoryTheory.IndLaxRelActions
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Controls for the action of ind-morphisms on related evidence

Each example separates a hypothesis of `IndLaxRelActions` from its conclusion.

* `presentation_dependence`: without cocartesian transitions two stage elements of one
  class have different eventual images along their legs.
* `identity_relates_distinct`: an identity ind-morphism relates two different classes.
* `strictly_lax`: a composite relates a pair that no intermediate class connects.
* `lax_needs_cocartesian_middle`: without a cocartesian middle presentation, two related
  pairs need not compose.
* `transition_without_lift`: a transition witnessed before and after an arrow, one of whose
  proofs has no image along it.
* `setComparison_not_injective` and `setComparison_not_surjective`: direct images of stage
  sets do not identify the filtered colimit of sets with the sets of the colimit.
* `growth`: an ind-morphism between diagrams with different indexing categories relates
  one class to every class. This set of images is the direct image of no stage set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor.Controls

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

/-! ## Evidence over three stages -/

/-- Along `0 ⟶ 2` every element is admissible. Every other arrow admits only the element
itself. -/
def jump : LaxRelFunctor.{0} (Fin 3) where
  obj _ := Bool
  rel {c d} _ x y := (c = 0 ∧ d = 2) ∨ x = y
  rel_id _ _ := Or.inr rfl
  rel_comp := by
    intro c d e a b x y z l r
    have top : ∀ e : Fin 3, (2 : Fin 3) ≤ e → e = 2 := by decide
    have bottom : ∀ c : Fin 3, c ≤ 0 → c = 0 := by decide
    rcases l with ⟨rfl, rfl⟩ | rfl
    · exact Or.inl ⟨rfl, top e (leOfHom b)⟩
    · rcases r with ⟨rfl, rfl⟩ | rfl
      · exact Or.inl ⟨bottom c (leOfHom a), rfl⟩
      · exact Or.inr rfl

/-- The given element is carried unchanged along every transition. -/
def stay (X : IndDiagram (Fin 3)) : jump.Presentation X where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ _ := Or.inr rfl

theorem castSucc_mono : Monotone (Fin.castSucc : Fin 2 → Fin 3) :=
  fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr h

/-- The two stages `0 ⟶ 1`. -/
abbrev twoStages : IndDiagram (Fin 3) where
  I := Fin 2
  F := castSucc_mono.functor

/-- A single stage. -/
abbrev point (c : Fin 3) : IndDiagram (Fin 3) where
  I := Fin 1
  F := (show Monotone (fun _ : Fin 1 => c) from fun _ _ _ => le_rfl).functor

/-- Every stage of `0 ⟶ 1` maps to the stage `2`. -/
def toTop : IndDiagram.Family twoStages (point 2) where
  stage _ := 0
  leg i := homOfLE (by revert i; decide)
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, Subsingleton.elim _ _⟩

/-- The constant ind-morphism between two single stages. -/
def between {c d : Fin 3} (h : c ≤ d) : IndDiagram.Family (point c) (point d) where
  stage _ := 0
  leg _ := homOfLE h
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, Subsingleton.elim _ _⟩

theorem stay_point_cocartesian (c : Fin 3) : (stay (point c)).Cocartesian := by
  intro i j u x e b z h
  have same : (point c).F.map u ≫ b = b := Subsingleton.elim _ _
  rw [same] at h
  exact h

theorem point_ι_ne (c : Fin 3) : (stay (point c)).ι 0 false ≠ (stay (point c)).ι 0 true := by
  intro h
  obtain ⟨_, _, _, e⟩ := ((stay (point c)).ι_eq_iff false true).mp h
  exact Bool.false_ne_true e

theorem twoStages_not_cocartesian : ¬ (stay twoStages).Cocartesian := by
  intro h
  have r := h (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) false
    (homOfLE (show Fin.castSucc (1 : Fin 2) ≤ 2 by decide)) true (Or.inl ⟨rfl, rfl⟩)
  rcases r with ⟨h1, -⟩ | h2
  · exact absurd h1 (by decide)
  · exact Bool.false_ne_true h2

/-- **Presentation dependence.** The two stage elements of one class compute different
eventual images along legs representing the same ind-morphism: the conclusion of `act_iff`
fails without its hypothesis. -/
theorem presentation_dependence :
    (stay twoStages).ι 0 false = (stay twoStages).ι 1 false ∧
    Presentation.Act (stay twoStages) (stay (point 2)) toTop.hom ((stay twoStages).ι 1 false)
      ((stay (point 2)).ι 0 true) ∧
    (stay (point 2)).Along (toTop.leg 0) false ((stay (point 2)).ι 0 true) ∧
    ¬ (stay (point 2)).Along (toTop.leg 1) false ((stay (point 2)).ι 0 true) := by
  have same : (stay twoStages).ι 0 false = (stay twoStages).ι 1 false :=
    ((stay twoStages).ι_step (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) false).symm
  have rel0 : jump.rel (toTop.leg 0) false true := Or.inl ⟨rfl, rfl⟩
  refine ⟨same, ⟨0, 0, toTop.leg 0, false, true, toTop.rep 0, same, rfl, rel0⟩,
    Presentation.along_of_rel rel0, ?_⟩
  rintro ⟨l, u, z, hz, hq⟩
  rcases hz with ⟨h1, -⟩ | rfl
  · change Fin.castSucc (1 : Fin 2) = 0 at h1
    exact absurd h1 (by decide)
  · have : l = 0 := Subsingleton.elim _ _
    subst this
    exact point_ι_ne 2 hq

/-! ## An identity ind-morphism relating distinct classes -/

/-- Every element is admissible along every arrow. -/
def everything : LaxRelFunctor.{0} (Fin 3) where
  obj _ := Bool
  rel _ _ _ := True
  rel_id _ _ := trivial
  rel_comp := by
    intros
    trivial

def stayAll (X : IndDiagram (Fin 3)) : everything.Presentation X where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ _ := trivial

/-- **The identity need not act as the identity.** -/
theorem identity_relates_distinct :
    Presentation.Act (stayAll (point 0)) (stayAll (point 0)) (𝟙 (point 0).value)
      ((stayAll (point 0)).ι 0 false) ((stayAll (point 0)).ι 0 true) ∧
    (stayAll (point 0)).ι 0 false ≠ (stayAll (point 0)).ι 0 true := by
  refine ⟨⟨0, 0, 𝟙 _, false, true, IndDiagram.represents_id (point 0) 0, rfl, rfl, trivial⟩, ?_⟩
  intro h
  obtain ⟨_, _, _, e⟩ := ((stayAll (point 0)).ι_eq_iff false true).mp h
  exact Bool.false_ne_true e

/-! ## A strictly lax composite -/

/-- **Strictly lax composition.** The composite of `0 ⟶ 1` and `1 ⟶ 2` relates `false` to
`true`, while each leg admits only the element itself. -/
theorem strictly_lax :
    Presentation.Act (stay (point 0)) (stay (point 2))
      ((between (show (0 : Fin 3) ≤ 1 by decide)).hom ≫
        (between (show (1 : Fin 3) ≤ 2 by decide)).hom)
      ((stay (point 0)).ι 0 false) ((stay (point 2)).ι 0 true) ∧
    ¬ ∃ q, Presentation.Act (stay (point 0)) (stay (point 1))
        (between (show (0 : Fin 3) ≤ 1 by decide)).hom ((stay (point 0)).ι 0 false) q ∧
      Presentation.Act (stay (point 1)) (stay (point 2))
        (between (show (1 : Fin 3) ≤ 2 by decide)).hom q ((stay (point 2)).ι 0 true) := by
  refine ⟨⟨0, 0, _, false, true, ((between _).rep 0).comp ((between _).rep 0), rfl, rfl,
    Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨q, hf, hg⟩
  obtain ⟨l, u, z, hz, rfl⟩ :=
    (Presentation.act_iff _ _ (stay_point_cocartesian 0) ((between _).rep 0) false q).mp hf
  rcases hz with ⟨-, h⟩ | rfl
  · change (1 : Fin 3) = 2 at h
    exact absurd h (by decide)
  · have : l = 0 := Subsingleton.elim _ _
    subst this
    obtain ⟨l', u', z', hz', hq⟩ :=
      (Presentation.act_iff _ _ (stay_point_cocartesian 1) ((between _).rep 0) false _).mp hg
    rcases hz' with ⟨h, -⟩ | rfl
    · change (1 : Fin 3) = 0 at h
      exact absurd h (by decide)
    · have : l' = 0 := Subsingleton.elim _ _
      subst this
      exact point_ι_ne 2 hq

/-! ## Lax composition needs a cocartesian middle presentation -/

/-- The single stage at `1` maps to the stage `1` of `0 ⟶ 1`. -/
def intoSecond : IndDiagram.Family (point 1) twoStages where
  stage _ := 1
  leg i := homOfLE (by revert i; decide)
  commutes _ := ⟨1, 𝟙 _, 𝟙 _, Subsingleton.elim _ _⟩

/-- **Ind-level composition is not lax without a cocartesian middle presentation.** Both
factors relate, through one middle class, but the composite does not relate the outer pair. The
middle presentation is `stay twoStages`, which is not cocartesian (`twoStages_not_cocartesian`). -/
theorem lax_needs_cocartesian_middle :
    Presentation.Act (stay (point 1)) (stay twoStages) intoSecond.hom
      ((stay (point 1)).ι 0 false) ((stay twoStages).ι 1 false) ∧
    Presentation.Act (stay twoStages) (stay (point 2)) toTop.hom
      ((stay twoStages).ι 1 false) ((stay (point 2)).ι 0 true) ∧
    ¬ Presentation.Act (stay (point 1)) (stay (point 2)) (intoSecond.hom ≫ toTop.hom)
      ((stay (point 1)).ι 0 false) ((stay (point 2)).ι 0 true) := by
  have same : (stay twoStages).ι 0 false = (stay twoStages).ι 1 false :=
    ((stay twoStages).ι_step (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) false).symm
  refine ⟨⟨0, _, intoSecond.leg 0, false, false, intoSecond.rep 0, rfl, rfl, Or.inr rfl⟩,
    ⟨0, _, toTop.leg 0, false, true, toTop.rep 0, same, rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨i, j, a, x, z, -, hx, hz, hr⟩
  have hx' : x = false := by
    obtain ⟨_, _, _, e⟩ := ((stay (point 1)).ι_eq_iff x false).mp hx
    exact e
  have hz' : z = true := by
    obtain ⟨_, _, _, e⟩ := ((stay (point 2)).ι_eq_iff z true).mp hz
    exact e
  subst hx' hz'
  rcases hr with ⟨h1, -⟩ | h2
  · change (1 : Fin 3) = 0 at h1
    exact absurd h1 (by decide)
  · exact Bool.false_ne_true h2

/-! ## A preserved transition without a lift of one of its proofs -/

/-- Two proofs of one transition. Along `0 ⟶ 1` only `false` has an image. -/
def onlyFalse : LaxRelFunctor.{0} (Fin 2) where
  obj _ := Bool
  rel {c d} _ x y := (c = d ∧ x = y) ∨ (c ≠ d ∧ x = false ∧ y = false)
  rel_id _ _ := Or.inl ⟨rfl, rfl⟩
  rel_comp := by
    intro c d e a b x y z l r
    have ce : c ≤ d := leOfHom a
    have de : d ≤ e := leOfHom b
    rcases l with ⟨rfl, rfl⟩ | ⟨cd, rfl, rfl⟩ <;> rcases r with ⟨rfl, rfl⟩ | ⟨dne, hy, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨dne, hy, rfl⟩
    · exact Or.inr ⟨cd, rfl, rfl⟩
    · exact Or.inr ⟨fun h => by subst h; exact cd (le_antisymm ce de), rfl, rfl⟩

/-- Every proof has the same endpoints. -/
def onePoint : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Unit

/-- **Preserved transitions do not lift every particular proof.** The transition is witnessed
before and after `0 ⟶ 1`, and every image moves the endpoints, but the proof `true` has no
image. -/
theorem transition_without_lift :
    let a : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    onlyFalse.Natural (B := onePoint) (fun _ _ => ()) ∧
    onlyFalse.Witnessed (B := onePoint) (fun _ _ => ()) 0 () ∧
    onlyFalse.Witnessed (B := onePoint) (fun _ _ => ()) 1 () ∧
    ¬ ∃ y, onlyFalse.rel a true y := by
  refine ⟨fun _ _ _ _ => rfl, ⟨false, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨y, ⟨h, -⟩ | ⟨-, h, -⟩⟩
  · exact absurd h (by decide)
  · exact Bool.noConfusion h

/-! ## Sets of stage elements against sets of classes -/

/-- The covariant powerset functor. -/
def powerset : Type ⥤ Type where
  obj α := Set α
  map f := TypeCat.ofHom (fun s => f '' s)
  map_id α := by
    ext s x
    simp
  map_comp f g := by
    ext s x
    simp

/-- Direct images of stage sets in the colimit. -/
noncomputable def setCocone {J : Type} [SmallCategory J] (F : J ⥤ Type) : Cocone (F ⋙ powerset) where
  pt := Set (colimit F)
  ι :=
    { app := fun j => TypeCat.ofHom (fun s => colimit.ι F j '' s)
      naturality := by
        intro j j' u
        have key : ∀ t : Set (F.obj j),
            colimit.ι F j' '' (F.map u '' t) = colimit.ι F j '' t := by
          intro t
          rw [Set.image_image]
          congr 1
          funext x
          exact ConcreteCategory.congr_hom (colimit.w F u) x
        apply ConcreteCategory.hom_ext
        intro s
        exact key s }

/-- The direct image of a stage set in the colimit. -/
noncomputable def setComparison {J : Type} [SmallCategory J] (F : J ⥤ Type) :
    colimit (F ⋙ powerset) ⟶ Set (colimit F) :=
  colimit.desc (F ⋙ powerset) (setCocone F)

theorem setComparison_ι {J : Type} [SmallCategory J] (F : J ⥤ Type) (j : J) (s : Set (F.obj j)) :
    setComparison F (colimit.ι (F ⋙ powerset) j s) = colimit.ι F j '' s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (setCocone F) j) s

/-- Carry a numbered copy to stage `m`: the second copy of `k` becomes the first copy once
`m` exceeds `k`. -/
def mergeAt (m : ℕ) (p : ℕ × Bool) : ℕ × Bool := (p.1, p.2 && decide (m ≤ p.1))

theorem mergeAt_self {n : ℕ} {p : ℕ × Bool} (hp : p.2 = true → n ≤ p.1) : mergeAt n p = p := by
  obtain ⟨k, b⟩ := p
  cases b
  · rfl
  · simp [mergeAt, hp rfl]

theorem mergeAt_mergeAt {m m' : ℕ} (h : m ≤ m') (p : ℕ × Bool) :
    mergeAt m' (mergeAt m p) = mergeAt m' p := by
  obtain ⟨k, b⟩ := p
  unfold mergeAt
  by_cases e : m' ≤ k
  · simp [e, h.trans e]
  · simp [e]

/-- Two copies of each number. The second copy of `k` exists only before stage `k + 1`, where
it merges with the first copy. -/
def merging : ℕ ⥤ Type where
  obj n := {p : ℕ × Bool // p.2 = true → n ≤ p.1}
  map {n m} _ := TypeCat.ofHom fun p => ⟨mergeAt m p.1, by
    intro h
    simp only [mergeAt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (mergeAt_self p.2)
  map_comp u w := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (mergeAt_mergeAt (leOfHom w) p.1).symm

/-- The first copy of `k` at stage `0`. -/
def firstCopy (k : ℕ) : merging.obj 0 := ⟨(k, false), fun h => absurd h (by simp)⟩

/-- The second copy of `k` at stage `0`. -/
def secondCopy (k : ℕ) : merging.obj 0 := ⟨(k, true), fun _ => Nat.zero_le k⟩

theorem merging_ι_eq (k : ℕ) :
    colimit.ι merging 0 (firstCopy k) = colimit.ι merging 0 (secondCopy k) := by
  apply (Types.FilteredColimit.colimit_eq_iff merging).mpr
  refine ⟨k + 1, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _), Subtype.ext ?_⟩
  change mergeAt (k + 1) (k, false) = mergeAt (k + 1) (k, true)
  simp [mergeAt]

/-- **Not injective.** Two stage sets with equal images in the colimit are never equal at a
common stage. -/
theorem setComparison_not_injective : ¬ Function.Injective (setComparison merging) := by
  intro inj
  let S : Set (merging.obj 0) := Set.range firstCopy
  let T : Set (merging.obj 0) := Set.range secondCopy
  have images : setComparison merging (colimit.ι (merging ⋙ powerset) 0 S) =
      setComparison merging (colimit.ι (merging ⋙ powerset) 0 T) := by
    rw [setComparison_ι, setComparison_ι]
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨secondCopy k, ⟨k, rfl⟩, (merging_ι_eq k).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨firstCopy k, ⟨k, rfl⟩, merging_ι_eq k⟩
  obtain ⟨m, u, w, h⟩ := (Types.FilteredColimit.colimit_eq_iff (merging ⋙ powerset)).mp
    (inj images)
  change (fun p => merging.map u p) '' S = (fun p => merging.map w p) '' T at h
  have mem : merging.map w (secondCopy m) ∈ (fun p => merging.map u p) '' S := by
    rw [h]
    exact ⟨secondCopy m, ⟨m, rfl⟩, rfl⟩
  obtain ⟨_, ⟨k, rfl⟩, e⟩ := mem
  have := congrArg (fun p : merging.obj m => p.1.2) e
  change (false && decide (m ≤ k)) = (true && decide (m ≤ m)) at this
  simp at this

/-- The numbers below each stage. -/
def growing : ℕ ⥤ Type where
  obj n := Fin n
  map u := TypeCat.ofHom (Fin.castLE (leOfHom u))
  map_id _ := by
    ext x
    rfl
  map_comp _ _ := by
    ext x
    rfl

/-- **Not surjective.** The set of all classes is the direct image of no stage set. -/
theorem setComparison_not_surjective : ¬ Function.Surjective (setComparison growing) := by
  intro onto
  obtain ⟨c, hc⟩ := onto Set.univ
  obtain ⟨n, s, rfl⟩ := Types.jointly_surjective' c
  have whole : colimit.ι growing n '' s = Set.univ := (setComparison_ι growing n s).symm.trans hc
  have mem : colimit.ι growing (n + 1) (Fin.last n) ∈ colimit.ι growing n '' s := by
    rw [whole]
    trivial
  obtain ⟨t, -, e⟩ := mem
  obtain ⟨m, u, w, h⟩ := (Types.FilteredColimit.colimit_eq_iff growing).mp e
  have := congrArg Fin.val h
  change t.val = n at this
  exact absurd this t.isLt.ne

/-! ## Growth between different indexing categories -/

/-- Stage `n` has the elements below `n + 1`, and every element is admissible along every
arrow. -/
abbrev widening : LaxRelFunctor.{0} ℕ where
  obj n := Fin (n + 1)
  rel _ _ _ := True
  rel_id _ _ := trivial
  rel_comp := by
    intros
    trivial

/-- One stage at `0`, indexed by a point. -/
abbrev origin : IndDiagram ℕ where
  I := Fin 1
  F := (show Monotone (fun _ : Fin 1 => (0 : ℕ)) from fun _ _ _ => le_rfl).functor

/-- Every stage, indexed by the natural numbers. -/
abbrev chain : IndDiagram ℕ where
  I := ℕ
  F := 𝟭 ℕ

def originStay : widening.Presentation origin where
  step _ x := x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ _ := trivial

def chainInclude : widening.Presentation chain where
  step u x := Fin.castLE (Nat.succ_le_succ (leOfHom u)) x
  step_id _ _ := rfl
  step_comp _ _ _ := rfl
  rel_step _ _ := trivial

def originToChain : IndDiagram.Family origin chain where
  stage _ := 0
  leg _ := 𝟙 _
  commutes _ := ⟨0, 𝟙 _, 𝟙 _, Subsingleton.elim _ _⟩

theorem originStay_cocartesian : originStay.Cocartesian := fun _ _ _ _ _ _ => trivial

/-- **Growth.** The ind-morphism relates the class at the origin to every class, and this set of
images is the direct image of no stage set. Its finite parts are supported at single stages by
`finite_support`. -/
theorem growth :
    {q | Presentation.Act originStay chainInclude originToChain.hom (originStay.ι 0 0) q} =
      Set.univ ∧
    ∀ (n : ℕ) (s : Set (widening.obj (chain.F.obj n))), chainInclude.ι n '' s ≠ Set.univ := by
  constructor
  · ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, z, rfl⟩ := chainInclude.exists_ι q
    exact (Presentation.act_iff _ _ originStay_cocartesian (originToChain.rep 0) 0 _).mpr
      ⟨n, homOfLE (Nat.zero_le n), z, trivial, rfl⟩
  · intro n s hs
    have mem : chainInclude.ι (n + 1) (Fin.last (n + 1)) ∈ chainInclude.ι n '' s := by
      rw [hs]
      trivial
    obtain ⟨t, -, e⟩ := mem
    obtain ⟨m, u, w, h⟩ := (chainInclude.ι_eq_iff t (Fin.last (n + 1))).mp e
    have := congrArg Fin.val h
    change t.val = n + 1 at this
    exact absurd this t.isLt.ne

end Mettapedia.CategoryTheory.LaxRelFunctor.Controls
