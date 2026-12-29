module

public import Mettapedia.OSLF.Syntax.SupportedContextCoordinates

/-!
# Term algebras on supported substitutions

A product model determines an algebra on typed carriers. Variables read
their slots and substitution is evaluation in the reindexed assignment.
Conversely these two laws suffice for a product-preserving functor, and the
round trip from a product model is naturally isomorphic to that model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic.Pointwise

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]
  {D : Pointwise P} {F G : WideSubcategory P ⥤ Type} {A B : S.Srt → Type}
  {Γ : Ctx S} {s : S.Srt}

namespace Coordinates

variable (C : Coordinates D F A) {t : Term S Γ s}

def eval (ht : D.allowed t) (v : Values (S := S) A Γ) : A s :=
  C.read _ (F.map (D.operation ht) ((C.read _).symm v)) s .zero

theorem eval_var (i : Var Γ s) (v : Values (S := S) A Γ) :
    C.eval (D.variable_mem i) v = v s i := by
  change C.read _ (F.map (D.projection (Obj P Γ) i) _) s .zero = _
  rw [C.project, Equiv.apply_symm_apply]

theorem component {X Y : WideSubcategory P} (f : X ⟶ Y)
    (x : F.obj X) (s : S.Srt) (i : Var Y.obj.vars s) :
    C.read Y (F.map f x) s i =
      C.eval ((D.maps _).mp f.property s i) (C.read X x) := by
  have act : f ≫ D.projection Y i = D.operation ((D.maps _).mp f.property s i) := by
    apply WideSubcategory.hom_ext
    apply (termsRepresented _ _).injective
    rfl
  rw [← C.project, ← ConcreteCategory.comp_apply, ← F.map_comp, act, eval,
    Equiv.symm_apply_apply]

theorem eval_bind {X : WideSubcategory P} (σ : X ⟶ Obj P Γ)
    (ht : D.allowed t) (v : Values (S := S) A X.obj.vars) :
    C.eval (D.bind_allowed ht σ) v =
      C.eval ht (fun r i => C.eval ((D.maps _).mp σ.property r i) v) := by
  have act : D.operation (D.bind_allowed ht σ) = σ ≫ D.operation ht := by
    apply WideSubcategory.hom_ext
    apply (termsRepresented _ _).injective
    rfl
  have env : (fun r i => C.eval ((D.maps _).mp σ.property r i) v) =
      C.read _ (F.map σ ((C.read X).symm v)) := by
    funext r i
    rw [C.component, Equiv.apply_symm_apply]
  rw [env, eval, act, F.map_comp, ConcreteCategory.comp_apply, eval, Equiv.symm_apply_apply]

end Coordinates

/-- An operation for each supported term, with variable and clone laws.
Substitutions may have empty or repeated argument lists. -/
structure Algebra (D : Pointwise P) (A : S.Srt → Type) where
  eval : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s},
    D.allowed t → Values (S := S) A Γ → A s
  eval_var : ∀ {Γ : Ctx S} {s : S.Srt} (i : Var Γ s) (v),
    eval (D.variable_mem i) v = v s i
  eval_bind : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    {X : WideSubcategory P} (σ : X ⟶ Obj P Γ) (ht : D.allowed t) (v),
    eval (D.bind_allowed ht σ) v =
      eval ht (fun r i => eval ((D.maps _).mp σ.property r i) v)

def Coordinates.algebra (C : Coordinates D F A) : Algebra D A where
  eval := C.eval
  eval_var := C.eval_var
  eval_bind := C.eval_bind

namespace Algebra

variable (L : Algebra D A)

def model : WideSubcategory P ⥤ Type where
  obj X := Values (S := S) A X.obj.vars
  map f := TypeCat.ofHom fun v s i => L.eval ((D.maps _).mp f.property s i) v
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro v
    funext r i
    exact L.eval_var i v
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    funext r i
    exact L.eval_bind f ((D.maps _).mp g.property r i) v

def coordinates : Coordinates D L.model A where
  read _ := Equiv.refl _
  project _ _ i v := L.eval_var i v

theorem preserves (L : Algebra D A) : PreservesFiniteProducts L.model :=
  L.coordinates.preserves

theorem recovers {t : Term S Γ s} (ht : D.allowed t) (v : Values (S := S) A Γ) :
    L.coordinates.eval ht v = L.eval ht v := rfl

end Algebra

/-- Every realization by coordinates agrees with its term algebra on all
context maps, including simultaneous substitutions of non-variable inputs. -/
def Coordinates.modelIso (C : Coordinates D F A) : F ≅ C.algebra.model :=
  NatIso.ofComponents (fun X => (C.read X).toIso) (by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    funext s i
    exact C.component f x s i)

/-- The finite-product criterion gives a realization by typed operations. -/
theorem algebra_iff (D : Pointwise P) (F : WideSubcategory P ⥤ Type) :
    PreservesFiniteProducts F ↔
      ∃ L : Algebra D (carrier F), Nonempty (F ≅ L.model) := by
  constructor
  · intro h
    exact ⟨(D.canonical F).algebra, ⟨(D.canonical F).modelIso⟩⟩
  · rintro ⟨L, ⟨iso⟩⟩
    let keeps := L.preserves
    exact ⟨fun _ => preservesLimitsOfShape_of_natIso iso.symm⟩

end Mettapedia.OSLF.Binding.Syntactic.Pointwise

