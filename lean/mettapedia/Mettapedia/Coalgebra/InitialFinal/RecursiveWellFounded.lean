import Mettapedia.Coalgebra.InitialFinal.Controls
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.EpiMono

/-!
# Recursive coalgebras are well-founded

For an endofunctor preserving inverse images, on a category with pullbacks and
a subobject classifier, every recursive coalgebra is well-founded. It gives the
reverse implication to `wellFounded_solution_unique` and
`uniform_wellFounded_recursive`, under inverse-image preservation instead of
their hypotheses. It is Theorem 8.6 of Adámek, Milius, and Moss, *On
well-founded and recursive coalgebras* (arXiv:1910.09401v2), credited there to
Taylor. Taylor, *Well-founded coalgebras and recursion*, Proposition 111,
states the related result in a topos that a coalgebra obeying the recursion
scheme for every algebra structure on the subobject classifier is
well-founded. The proof below is the one given by Adámek, Milius, and Moss.

Next-time is stated on subobjects: push a subobject through `F`, then pull it
back along the structure map. Well-founded means the only fixed point is the
top subobject. Recursion is used at a single algebra, the classifier `Ω` with
structure map the characteristic map of `F` applied to `truth`. When `F`
preserves inverse images, the characteristic map of next-time of `s` is the
recursion equation applied to the characteristic map of `s`. A fixed point and
the top subobject therefore have characteristic maps solving the same equation,
so they agree.

For types, the classifier is `ULift Prop`, and the subobject notion implies the
inductive-subset notion of `IsWellFounded`: the least inductive subset is a
next-time fixed point, and its inclusion is a cartesian subcoalgebra. The result
`recursive_wellFounded` is stated with `IsRecursive` and `IsWellFounded`.

Two controls. The identity functor preserves inverse images, and the identity loop
on a point is not well-founded, so it is not recursive. The two-point coalgebra
of `Controls` is recursive and not well-founded, so `OffDiagonal` does not
preserve inverse images, although it preserves monomorphisms.
-/

set_option autoImplicit false

namespace Mettapedia.Coalgebra.InitialFinal

open CategoryTheory
open CategoryTheory.Endofunctor
open CategoryTheory.Limits

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- `F` sends every pullback square whose bottom edge is a monomorphism to a
pullback square. -/
def PreservesInverseImages (F : C ⥤ C) : Prop :=
  ∀ {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g],
    IsPullback fst snd f g → IsPullback (F.map fst) (F.map snd) (F.map f) (F.map g)

/-- Preserving inverse images preserves monomorphisms: the kernel pair of a
monomorphism is the identity square. -/
theorem PreservesInverseImages.preservesMonomorphisms {F : C ⥤ C}
    (hF : PreservesInverseImages F) : F.PreservesMonomorphisms where
  preserves {X Y} m _ := by
    have h := hF ((mono_iff_isPullback m).1 inferInstance)
    rw [F.map_id] at h
    exact (mono_iff_isPullback _).2 h

variable (F : C ⥤ C)

/-- Every algebra receives exactly one solution of the recursion equation. On
types this is `IsRecursive`. -/
def IsRecursiveCat (V : Coalgebra F) : Prop :=
  ∀ A : Algebra F, ∃ h : V.V ⟶ A.a, V.str ≫ F.map h ≫ A.str = h ∧
    ∀ h' : V.V ⟶ A.a, V.str ≫ F.map h' ≫ A.str = h' → h' = h

variable [F.PreservesMonomorphisms]

/-- The algebra on the classifier whose structure map is the characteristic
map of `F.map truth`. -/
noncomputable def classifierAlgebra (c : Subobject.Classifier C) : Algebra F :=
  ⟨c.Ω, c.χ (F.map c.truth)⟩

/-- The action of a mono-preserving functor on subobjects. -/
def subobjectPost (X : C) : Subobject X ⥤ Subobject (F.obj X) :=
  Subobject.lower (MonoOver.lift (Over.post F) (fun f => by
    have : Mono f.arrow := f.mono
    exact F.map_mono f.arrow))

theorem subobjectPost_mk {X A : C} (i : A ⟶ X) [Mono i] :
    (subobjectPost F X).obj (Subobject.mk i) = Subobject.mk (F.map i) := rfl

theorem subobjectPost_eq_mk_arrow {X : C} (s : Subobject X) :
    (subobjectPost F X).obj s = Subobject.mk (F.map s.arrow) := by
  conv_lhs => rw [← Subobject.mk_arrow s]
  rfl

variable [HasPullbacks C]

/-- Next-time on subobjects: image under `F`, then inverse image along the
structure map. -/
noncomputable def subobjectNext (V : Coalgebra F) : Subobject V.V ⥤ Subobject V.V :=
  subobjectPost F V.V ⋙ Subobject.pullback V.str

/-- The only next-time fixed point is the top subobject. -/
def IsSubobjectWellFounded (V : Coalgebra F) : Prop :=
  ∀ s : Subobject V.V, (subobjectNext F V).obj s = s → s = ⊤

theorem subobjectNext_top (V : Coalgebra F) : (subobjectNext F V).obj ⊤ = ⊤ := by
  show (Subobject.pullback V.str).obj ((subobjectPost F V.V).obj ⊤) = ⊤
  rw [subobjectPost_eq_mk_arrow, Subobject.mk_eq_top_of_isIso, Subobject.pullback_top]

/-- With inverse images preserved, the characteristic map of next-time of `s`
is the recursion equation applied to the characteristic map of `s`. -/
theorem χ_subobjectNext_arrow (hF : PreservesInverseImages F) (c : Subobject.Classifier C)
    (V : Coalgebra F) (s : Subobject V.V) :
    c.χ ((subobjectNext F V).obj s).arrow
      = V.str ≫ F.map (c.χ s.arrow) ≫ (classifierAlgebra F c).str := by
  have key : (Subobject.pullback (V.str ≫ F.map (c.χ s.arrow) ≫ c.χ (F.map c.truth))).obj
      c.truth_as_subobject = (subobjectNext F V).obj s := by
    rw [Subobject.pullback_comp, Subobject.pullback_comp, c.pullback_χ_obj_mk_truth,
      Subobject.pullback_obj_mk (hF (c.isPullback s.arrow)).flip, ← subobjectPost_eq_mk_arrow]
    rfl
  rw [← key, c.χ_pullback_obj_mk_truth_arrow]
  rfl

/-- **Recursive coalgebras are well-founded** (Adámek–Milius–Moss, Theorem 8.6,
after Taylor). Recursion is used only at `classifierAlgebra F c`. -/
theorem isSubobjectWellFounded_of_isRecursiveCat (hF : PreservesInverseImages F)
    (c : Subobject.Classifier C) (V : Coalgebra F) (hrec : IsRecursiveCat F V) :
    IsSubobjectWellFounded F V := by
  intro s hs
  obtain ⟨h, -, hu⟩ := hrec (classifierAlgebra F c)
  have e1 : c.χ s.arrow = h := hu _ (by
    have := χ_subobjectNext_arrow F hF c V s
    rw [hs] at this
    exact this.symm)
  have e2 : c.χ (⊤ : Subobject V.V).arrow = h := hu _ (by
    have := χ_subobjectNext_arrow F hF c V ⊤
    rw [subobjectNext_top] at this
    exact this.symm)
  have hs' : s = (Subobject.pullback (c.χ s.arrow)).obj c.truth_as_subobject := by
    rw [c.pullback_χ_obj_mk_truth, Subobject.mk_arrow]
  have ht' : (⊤ : Subobject V.V)
      = (Subobject.pullback (c.χ (⊤ : Subobject V.V).arrow)).obj c.truth_as_subobject := by
    rw [c.pullback_χ_obj_mk_truth, Subobject.mk_arrow]
  rw [hs', ht', e1, e2]

end General

section Types

/-- A subobject classifier for types: `Ω = ULift Prop`, and the characteristic
map of `m` sends `x` to whether `x` is in the range of `m`. -/
noncomputable def typesClassifier : Subobject.Classifier (Type u) :=
  Subobject.Classifier.mkOfTerminalΩ₀ PUnit.{u+1} Types.isTerminalPUnit (ULift.{u} Prop)
    (TypeCat.ofHom fun _ => ⟨True⟩)
    (fun {_ X} m _ => TypeCat.ofHom fun x : X => ⟨∃ u, m u = x⟩)
    (fun {U X} m _ => by
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext u; show (∃ v, m v = m u) ↔ True; exact ⟨fun _ => trivial, fun _ => ⟨u, rfl⟩⟩
      · rintro a b ⟨hab, -⟩; exact (mono_iff_injective m).1 inferInstance hab
      · intro x _ hx
        have : ∃ u, m u = x := by
          have := congrArg ULift.down hx
          change (∃ u, m u = x) = True at this
          exact this ▸ trivial
        obtain ⟨u, hu⟩ := this
        exact ⟨u, hu, rfl⟩)
    (fun {U X} m _ χ' hχ' => by
      ext x
      change (ConcreteCategory.hom χ' x).down ↔ ∃ u, m u = x
      constructor
      · intro hx
        obtain ⟨u, hu, -⟩ := Types.exists_of_isPullback hχ' x PUnit.unit
          (ULift.ext _ _ (propext ⟨fun _ => trivial, fun _ => hx⟩))
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        have := congrArg ULift.down (ConcreteCategory.congr_hom hχ'.w u)
        change (ConcreteCategory.hom χ' (m u)).down = True at this
        exact this ▸ trivial)

variable {F : Type u ⥤ Type u}

/-- On types, `IsRecursiveCat` is `IsRecursive`. -/
theorem isRecursiveCat_iff (V : Coalgebra F) :
    IsRecursiveCat F V ↔ IsRecursive V :=
  Iff.rfl

/-- On types, the subobject notion of well-foundedness gives the
inductive-subset notion. The least inductive subset is a next-time fixed point;
its inclusion is a cartesian subcoalgebra, so the subobject it defines is a
fixed point of `subobjectNext`, hence the top subobject. -/
theorem isWellFounded_of_isSubobjectWellFounded [F.PreservesMonomorphisms]
    (hF : PreservesMonomorphisms F) {V : Coalgebra F}
    (hV : IsSubobjectWellFounded F V) : IsWellFounded V := by
  rw [isWellFounded_iff_leastInductive_eq_univ]
  have hfix := next_leastInductive V
  have hcart := fixedPoint_isCartesian V (leastInductive V) hfix hF
  have : Mono (inclusion (leastInductive V)) := mono_inclusion _
  have hnext : (subobjectNext F V).obj (Subobject.mk (inclusion (leastInductive V)))
      = Subobject.mk (inclusion (leastInductive V)) := by
    show (Subobject.pullback V.str).obj
      ((subobjectPost F V.V).obj (Subobject.mk (inclusion (leastInductive V)))) = _
    rw [subobjectPost_mk]
    exact Subobject.pullback_obj_mk hcart.2
  have htop := hV _ hnext
  have hiso : IsIso (inclusion (leastInductive V)) :=
    (Subobject.isIso_iff_mk_eq_top _).2 htop
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective (inclusion (leastInductive V))).1 hiso).2 a
  rw [← hx]
  exact x.2

/-- **Recursive coalgebras are well-founded**, for every endofunctor of types
preserving inverse images (Adámek–Milius–Moss, Corollary 8.7, the recursive to
well-founded half). -/
theorem recursive_wellFounded (hF : PreservesInverseImages F) {V : Coalgebra F}
    (hV : IsRecursive V) : IsWellFounded V := by
  have := hF.preservesMonomorphisms
  have hmono : PreservesMonomorphisms F := fun f _ => F.map_mono f
  exact isWellFounded_of_isSubobjectWellFounded hmono
    (isSubobjectWellFounded_of_isRecursiveCat F hF typesClassifier V
      ((isRecursiveCat_iff V).2 hV))

/-- Polynomial functors preserve inverse images (Adámek–Milius–Moss,
Example 2.3(1)). The monomorphism hypothesis is not used. -/
theorem preservesInverseImages_pfunctor (P : PFunctor.{u, u}) :
    PreservesInverseImages (ofTypeFunctor P.Obj) := by
  intro W X Y Z t l r b _ h
  rw [Types.isPullback_iff] at h ⊢
  obtain ⟨hw, hinj, hex⟩ := h
  refine ⟨by rw [← Functor.map_comp, hw, Functor.map_comp], ?_, ?_⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ ⟨h₁, h₂⟩
    change (⟨a₁, _⟩ : P.Obj X) = ⟨a₂, _⟩ at h₁
    change (⟨a₁, _⟩ : P.Obj Y) = ⟨a₂, _⟩ at h₂
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
    have e₁ := eq_of_heq h₁
    have e₂ := eq_of_heq h₂
    congr 1
    funext i
    exact hinj _ _ ⟨congrFun e₁ i, congrFun e₂ i⟩
  · rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ he
    change (⟨a₁, _⟩ : P.Obj Z) = ⟨a₂, _⟩ at he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    have e := eq_of_heq he
    have hc : ∀ i, ∃ w, t w = g₁ i ∧ l w = g₂ i := fun i => hex _ _ (congrFun e i)
    refine ⟨⟨a₁, fun i => (hc i).choose⟩, ?_, ?_⟩
    · show (⟨a₁, _⟩ : P.Obj X) = ⟨a₁, g₁⟩
      congr 1; funext i; exact (hc i).choose_spec.1
    · show (⟨a₁, _⟩ : P.Obj Y) = ⟨a₁, g₂⟩
      congr 1; funext i; exact (hc i).choose_spec.2

/-- The identity functor preserves inverse images. -/
theorem preservesInverseImages_id : PreservesInverseImages (𝟭 (Type u)) := fun h => h

/-- The one-point loop, for the identity functor. -/
def identityLoop : Coalgebra (𝟭 (Type u)) where
  V := PUnit
  str := 𝟙 _

/-- Control: the identity loop is not well-founded; the empty subset is inductive. -/
theorem identityLoop_not_wellFounded : ¬ IsWellFounded identityLoop.{u} := by
  intro hwf
  have hempty : Inductive identityLoop.{u} ∅ := by
    rintro a ⟨t, -⟩
    exact t.2
  exact hwf ∅ hempty PUnit.unit

/-- Control: hence the identity loop is not recursive. -/
theorem identityLoop_not_recursive : ¬ IsRecursive identityLoop.{u} := fun h =>
  identityLoop_not_wellFounded (recursive_wellFounded preservesInverseImages_id h)

/-- Control: preserving monomorphisms does not suffice. `OffDiagonal`
preserves monomorphisms (`offDiagonal_preserves_monomorphisms`), and its
two-point coalgebra is recursive and not well-founded, so `OffDiagonal` does not
preserve inverse images. -/
theorem offDiagonal_not_preservesInverseImages :
    ¬ PreservesInverseImages offDiagonalFunctor.{u} := fun hF =>
  twoPoint_not_wellFounded (recursive_wellFounded hF twoPoint_recursive)

end Types

end Mettapedia.Coalgebra.InitialFinal
