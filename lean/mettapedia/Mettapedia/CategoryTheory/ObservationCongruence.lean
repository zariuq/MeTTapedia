module

public import Mettapedia.CategoryTheory.ObservationPresheaf
public import Mathlib.CategoryTheory.Quotient

/-!
# The coarsest refinement of a substitution congruence that supports an observation

An arrow is tested on all source terms and then under all further
substitutions. Taking just the identity as the further substitution
suffices for a congruence test, but not for testing one fixed pair of
arrows. The quotient supports a natural representation with an actual
readout, and any competing representation must separate at least the
same arrows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CategoryTheory.ObservationPresheaf

open _root_.CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C]
    {X : Cᵒᵖ ⥤ Type (max u v w)} {A : C → Type (max u v w)}
    (read : (forget C).obj X ⟶ A)

def observed : HomRel C := (records read).toFunctor.rightOp.homRel

instance : Congruence (observed read) := Functor.congruence_homRel _

theorem observed_iff {c d : C} (f g : c ⟶ d) :
    observed read f g ↔
      ∀ x : X.obj (op d), ∀ (e : C) (k : e ⟶ c),
      read e (X.map (k ≫ f).op x) = read e (X.map (k ≫ g).op x) := by
  have eq : observed read f g ↔
      (records read).toFunctor.map f.op = (records read).toFunctor.map g.op :=
    ⟨fun h => congrArg Quiver.Hom.unop h, fun h => Quiver.Hom.unop_inj h⟩
  rw [eq]
  constructor
  · intro same x
    have result : (represent read).app (op c) (X.map f.op x) =
        (represent read).app (op c) (X.map g.op x) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, same]
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      (same_iff read c _ _).mp result
  · intro all
    apply ConcreteCategory.hom_ext
    intro r
    obtain ⟨x, rfl⟩ := onto read (op d) r
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    apply (same_iff read c _ _).mpr
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using all x

variable (r : HomRel C)

def refineBy : HomRel C := fun _ _ f g => r f g ∧ observed read f g

instance [Congruence r] : Congruence (refineBy read r) where
  comp_left := by intro _ _ _ k _ _ h; exact ⟨HomRel.comp_left k h.1, HomRel.comp_left k h.2⟩
  comp_right := by intro _ _ _ _ _ k h; exact ⟨HomRel.comp_right k h.1, HomRel.comp_right k h.2⟩
  equivalence := by
    intro c d
    have eq1 := @Congruence.equivalence _ _ r _
    have eq2 := @Congruence.equivalence _ _ (observed read) _
    exact ⟨fun f => ⟨(eq1 ..).refl f, (eq2 ..).refl f⟩,
      fun h => ⟨(eq1 ..).symm h.1, (eq2 ..).symm h.2⟩,
      fun h k => ⟨(eq1 ..).trans h.1 k.1, (eq2 ..).trans h.2 k.2⟩⟩

abbrev Base := _root_.CategoryTheory.Quotient (refineBy read r)

def project : C ⥤ Base read r := _root_.CategoryTheory.Quotient.functor _

def semantics : (Base read r)ᵒᵖ ⥤ Type (max u v w) :=
  (_root_.CategoryTheory.Quotient.lift (refineBy read r) (records read).toFunctor.rightOp
    (fun _ _ _ _ h => h.2)).leftOp

def realize : X ⟶ (project read r).op ⋙ semantics read r where
  app c := (represent read).app c
  naturality _ _ f := (represent read).naturality f

theorem read_back (c : C) (x : X.obj (op c)) :
    ((realize read r).app (op c) x).val c (𝟙 c) = read c x :=
  at_identity read c x

/-- An unrelated target language is allowed. Only its interpretation
of the context maps, natural program interpretation and readout matter. -/
theorem necessary {D : Type*} [Category* D] (F : C ⥤ D)
    (Q : Dᵒᵖ ⥤ Type (max u v w)) (sem : X ⟶ F.op ⋙ Q)
    (decode : ∀ c, Q.obj (op (F.obj c)) → A c)
    (correct : ∀ c (x : X.obj (op c)), decode c (sem.app (op c) x) = read c x)
    {c d : C} {f g : c ⟶ d} (same : F.map f = F.map g) :
    observed read f g := by
  apply (observed_iff read f g).mpr
  intro x e k
  rw [← correct, ← correct]
  have natural (h : e ⟶ d) :
      sem.app (op e) (X.map h.op x) =
        Q.map (F.map h).op (sem.app (op d) x) :=
    NatTrans.naturality_apply sem h.op x
  rw [natural, natural, F.map_comp, F.map_comp, same]

theorem projected_iff [Congruence r] {c d : C} (f g : c ⟶ d) :
    (project read r).map f = (project read r).map g ↔ r f g ∧ observed read f g :=
  _root_.CategoryTheory.Quotient.functor_map_eq_iff (refineBy read r) f g

def forgetObservation : Base read r ⥤ _root_.CategoryTheory.Quotient r :=
  _root_.CategoryTheory.Quotient.lift (refineBy read r)
    (_root_.CategoryTheory.Quotient.functor r)
    (fun _ _ _ _ h => _root_.CategoryTheory.Quotient.sound _ h.1)

/-- Terminal among quotients refining r with a natural realization
and pointwise decoding. No laws for unattained observations are needed. -/
theorem coarsest (s : HomRel C)
    (finer : ∀ {c d} {f g : c ⟶ d}, s f g → r f g)
    (Q : (_root_.CategoryTheory.Quotient s)ᵒᵖ ⥤ Type (max u v w))
    (sem : X ⟶ (_root_.CategoryTheory.Quotient.functor s).op ⋙ Q)
    (decode : ∀ c, Q.obj (op ((_root_.CategoryTheory.Quotient.functor s).obj c)) → A c)
    (correct : ∀ c (x : X.obj (op c)), decode c (sem.app (op c) x) = read c x) :
    ∃! k : _root_.CategoryTheory.Quotient s ⥤ Base read r,
      _root_.CategoryTheory.Quotient.functor s ⋙ k = project read r := by
  let compatible : ∀ (c d : C) (f g : c ⟶ d), s f g →
      (project read r).map f = (project read r).map g := fun _ _ _ _ h =>
    _root_.CategoryTheory.Quotient.sound _ ⟨finer h, necessary read _ Q sem decode correct
      (_root_.CategoryTheory.Quotient.sound s h)⟩
  exact ⟨_root_.CategoryTheory.Quotient.lift s _ compatible,
    _root_.CategoryTheory.Quotient.lift_spec s _ compatible,
    _root_.CategoryTheory.Quotient.lift_unique s _ compatible⟩

end Mettapedia.CategoryTheory.ObservationPresheaf
